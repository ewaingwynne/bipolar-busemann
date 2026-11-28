#!/usr/bin/env python3
"""Replace named manifest entries by versioned successors (author ruling R5, brief R5c).

Usage: python3 -I tools/manifest_supersede.py SPEC.json [--dry-run]

SPEC.json is an object with
  approved_at, approval_ref, approval_version (default "2"), contract_version (default "2"),
  supersede: [{old, new, source_range (optional), closure_changed (optional bool, definitions only),
               approval_version / contract_version (optional per-item overrides, R6)}],
  add:       [{id, kind: "definition", export, path, source_range, contract_id, ruling_ref, split_group (opt)}].

For each `supersede` item the entry with id `old` is REPLACED (the old entry disappears) by a successor with id `new`,
`supersedes: old`, the new approval fields, contract.version, optional new `source.range`, and every hash recomputed
from the files as they are now (whole-file hash for definitions; prefix/suffix hashes for theorems; elaborated ABI
hash via a Lean probe).  Nothing else of the entry (path, export, contract id, split policy, implementation, state)
changes.  `add` items create new definition entries (as `manifest_add.py`, with the supplied approval fields).

Definition closures.  An item flagged `closure_changed` (and every `add` item) had its body replaced / is new: its
direct definition dependencies (constants of its elaborated type and value, plus names occurring in its source text,
as `freeze_from_probe.py`) are computed with a Lean probe, and every manifest entry whose closure contains such a
definition receives the new closure members (the closure is only ever enlarged: a stale superset member is harmless).
Finally the closure hashes of EVERY entry are recomputed.  An entry that is not superseded but whose closure hashes
changed is "rehashed" (id unchanged) and listed.  An entry that is neither superseded nor added but whose own file
hash/prefix/suffix no longer matches is a fatal error: this tool never rebaselines a file silently.
Run only by the orchestrator's re-freeze worker after a recorded author ruling.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "frozen-anchor-manifest.json"
sys.path.insert(0, str(ROOT / "tools"))
import leanprobe  # noqa: E402
import manifest_add as ma  # noqa: E402

NS = "BipolarBusemann."
PROBE = r"""
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [{names}] do
    let some ci := env.find? n | throwError "unknown constant {{n}}"
    let mut used : Array Name := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo i =>
      for c in i.ctors do
        if let some cc := env.find? c then used := used ++ cc.type.getUsedConstants
    | _ => pure ()
    IO.println s!"DEP {{n}} :: {{used.toList.eraseDups}}"
"""


def mod(path: str) -> str:
    return ".".join(Path(path).with_suffix("").parts)


def textual(path: str, own: str, known: dict[str, str]) -> set[str]:
    text = (ROOT / path).read_text(encoding="utf-8")
    text = re.sub(r"(?m)^\s*(?:public\s+)?import .*$", "", text)
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    out: set[str] = set()
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_.?'!]*", text):
        parts = tok.split(".")
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k])
            if cand in known and known[cand] != own:
                out.add(known[cand])
                break
    return out


def direct_deps(targets: dict[str, str], universe: dict[str, str]) -> dict[str, set[str]]:
    """targets/universe: definition path -> export.  Direct definition dependencies (as paths) of each target."""
    by_export = {e: p for p, e in universe.items()}
    exports = sorted(by_export)
    src = "\n".join(f"import {m}" for m in sorted({mod(p) for p in targets})) + "\n" + \
        PROBE.format(names=", ".join(f"`{targets[p]}" for p in targets))
    out = leanprobe.run_probe(src)

    def owner(const: str) -> str | None:
        best = None
        for e in exports:
            if (const == e or const.startswith(e + ".")) and (best is None or len(e) > len(best)):
                best = e
        return best

    result: dict[str, set[str]] = {p: set() for p in targets}
    for line in out.splitlines():
        m = re.match(r"^DEP (\S+) :: \[(.*)\]$", line)
        if not m:
            continue
        own = by_export[m.group(1)]
        for u in (x.strip() for x in m.group(2).split(",") if x.strip()):
            o = owner(u)
            if o and by_export[o] != own:
                result[own].add(by_export[o])
    known = {e[len(NS):]: e for e in exports}
    for p in targets:
        for e in textual(p, targets[p][len(NS):], known):
            if by_export[e] != p:
                result[p].add(by_export[e])
    return result


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    dry = "--dry-run" in sys.argv
    spec = json.loads(Path(args[0]).read_text(encoding="utf-8"))
    data = json.loads(MANIFEST.read_text(encoding="utf-8"))
    entries = {a["id"]: a for a in data["anchors"]}
    sup = {s["old"]: s for s in spec["supersede"]}
    for old, s in sup.items():
        if old not in entries:
            raise SystemExit(f"unknown anchor id {old}")
        if s["new"] in entries:
            raise SystemExit(f"refusing to overwrite existing anchor {s['new']}")
    taken = {(k, a[k]) for a in data["anchors"] for k in ("id", "path", "export")}
    for item in spec.get("add", []):
        for k in ("id", "path", "export"):
            if (k, item[k]) in taken:
                raise SystemExit(f"refusing to overwrite existing anchor {k}={item[k]}")
        if item["kind"] != "definition":
            raise SystemExit("only definition additions are supported")
    approved_at, ref = spec["approved_at"], spec["approval_ref"]
    # --- refuse silent rebaselining
    for a in data["anchors"]:
        if a["id"] in sup:
            continue
        own = (ROOT / a["path"]).read_bytes()
        if a["kind"] == "definition":
            if hashlib.sha256(own).hexdigest() != a["full_file_sha256"]:
                raise SystemExit(f"{a['id']}: file changed but the entry is not superseded")
        else:
            prefix, suffix = ma.regions(a["path"])
            if (prefix, suffix) != (a["prefix_sha256"], a["suffix_sha256"]):
                raise SystemExit(f"{a['id']}: file changed but the entry is not superseded")
    # --- closures
    defs = {a["path"]: a["export"] for a in data["anchors"] if a["kind"] == "definition"}
    for item in spec.get("add", []):
        defs[item["path"]] = item["export"]
    changed = {entries[o]["path"] for o, s in sup.items() if s.get("closure_changed")} | \
        {i["path"] for i in spec.get("add", [])}
    direct = direct_deps({p: defs[p] for p in changed}, defs)
    closure: dict[str, set[str]] = {a["path"]: {c["path"] for c in a["definition_closure"]} for a in data["anchors"]}
    for item in spec.get("add", []):
        closure[item["path"]] = set()
    again = True
    while again:
        again = False
        for p in list(closure):
            new = set(closure[p])
            for d in direct.get(p, ()):
                new |= {d} | closure[d]
            for n in closure[p] & changed:
                new |= {n} | closure[n]
            if new != closure[p]:
                closure[p], again = new, True
    for p in closure:
        if p in closure[p]:
            raise SystemExit(f"cyclic definition closure at {p}")
    # --- ABI hashes for everything new
    new_pairs = [(mod(entries[o]["path"]), entries[o]["export"]) for o in sup] + \
        [(mod(i["path"]), i["export"]) for i in spec.get("add", [])]
    abis = leanprobe.abi_many(new_pairs)
    sha = lambda p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
    report: dict[str, list] = {"replaced": [], "added": [], "rehashed": [], "abi_unchanged": [], "abi_changed": []}
    out: list[dict] = []
    for a in data["anchors"]:
        e = json.loads(json.dumps(a))
        if a["id"] in sup:
            s = sup[a["id"]]
            e = {"id": s["new"], "kind": a["kind"], "supersedes": a["id"],
                 **{k: v for k, v in a.items() if k not in ("id", "kind", "supersedes")}}
            e["author_approval"] = {"approved_by": a["author_approval"]["approved_by"], "approved_at": approved_at,
                                    "approval_ref": ref, "approval_version": s.get("approval_version", spec.get("approval_version", "2"))}
            if "source_range" in s:
                e["source"] = {"revision": a["source"]["revision"], "range": s["source_range"]}
            e["contract"] = {"id": a["contract"]["id"], "version": s.get("contract_version", spec.get("contract_version", "2"))}
            e["abi_sha256"] = abis[a["export"]]
            (report["abi_unchanged"] if abis[a["export"]] == a["abi_sha256"] else report["abi_changed"]).append(
                [a["id"], s["new"]])
            if a["kind"] == "definition":
                e["full_file_sha256"] = sha(a["path"])
            else:
                e["prefix_sha256"], e["suffix_sha256"] = ma.regions(a["path"])
            report["replaced"].append([a["id"], s["new"]])
        old_order = [c["path"] for c in a["definition_closure"]]
        order = old_order + sorted(closure[a["path"]] - set(old_order))
        e["definition_closure"] = [{"path": p, "sha256": sha(p)} for p in order]
        if a["id"] not in sup and e["definition_closure"] != a["definition_closure"]:
            report["rehashed"].append(a["id"])
        out.append(e)
    for item in spec.get("add", []):
        e = {
            "id": item["id"], "kind": "definition",
            "author_approval": {"approved_by": "Ewain Gwynne", "approved_at": approved_at, "approval_ref": ref,
                                "approval_version": "1"},
            "source": {"revision": ma.REVISION, "range": item["source_range"]},
            "contract": {"id": item["contract_id"], "version": "1"},
            "path": item["path"], "export": item["export"],
            "split_policy": {"source_group": item.get("split_group", item["contract_id"]), "mode": "NOT_SPLIT",
                             "ruling_ref": item["ruling_ref"]},
            "abi_sha256": abis[item["export"]],
            "definition_closure": [{"path": p, "sha256": sha(p)} for p in sorted(closure[item["path"]])],
            "state": "SEALED", "full_file_sha256": sha(item["path"]),
        }
        out.append(e)
        report["added"].append(item["id"])
    data["anchors"] = out
    if not dry:
        MANIFEST.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=1, ensure_ascii=False))
    print(f"{'DRY RUN: ' if dry else ''}replaced {len(report['replaced'])}, added {len(report['added'])}, "
          f"rehashed {len(report['rehashed'])}; manifest has {len(out)} anchors")


if __name__ == "__main__":
    main()
