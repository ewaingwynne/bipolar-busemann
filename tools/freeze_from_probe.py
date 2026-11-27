#!/usr/bin/env python3
"""Split a reviewed, author-approved statement-surface probe into one-declaration frozen module files.

Usage: python3 -I tools/freeze_from_probe.py PROBE.lean DEPS.txt SPEC.json [--dry-run]

PROBE.lean: the exact approved probe (a module with one `namespace BipolarBusemann`, top-level
  declarations each preceded by its docstring and optional `open Classical in` / attribute lines).
DEPS.txt: lines `DEP <const> :: [<const>, …]` printed by the dependency probe (used constants of each
  declaration's type and value; theorem values are `sorry`, so only their types count).
SPEC.json: {"header": [public Mathlib import lines], "opens": [lines after `noncomputable section`],
  "decls": [{"name", "kind": "definition"|"theorem", "file" (module path under BipolarBusemann.Frozen),
  "title", optional "opens" (per-declaration override of the global "opens")}]} in dependency order.

Definitions: `@[expose] public section`, whole file frozen. Theorems: FROZEN_ANCHOR prefix/proof/suffix
markers, body `by sorry`, and a private `import` of an empty provider module under
BipolarBusemann.Internal (quarantined while the anchor is DRAFT_SORRY). Imports between frozen files
are the owners of the used project constants (`public import`). Refuses to overwrite files unless `--overwrite` is given.
Run only by the orchestrator, after recorded author approval of the exact probe bytes.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NS = "BipolarBusemann"
BANNER = "/-\nBusemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.\n-/\n"
DECL = re.compile(r"^(def|theorem|structure|abbrev|instance|inductive) (\S+)")


def blocks(text: str) -> dict[str, str]:
    """Map each top-level declaration name to its verbatim paragraph (docstring, prelude lines, body).

    Declarations in the probe are separated by blank lines and contain none themselves."""
    out: dict[str, str] = {}
    for para in re.split(r"\n\s*\n", text):
        decl = [l for l in para.split("\n") if DECL.match(l)]
        if not decl:
            continue
        if len(decl) != 1:
            raise SystemExit(f"paragraph with {len(decl)} declarations: {decl}")
        name = DECL.match(decl[0]).group(2)
        if name in out:
            raise SystemExit(f"duplicate declaration {name}")
        out[name] = para.strip("\n") + "\n"
    return out


def owners(deps_path: Path, names: list[str]) -> dict[str, set[str]]:
    full = [f"{NS}.{n}" for n in names]
    result: dict[str, set[str]] = {n: set() for n in names}
    for line in deps_path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^DEP (\S+) :: \[(.*)\]$", line)
        if not m:
            continue
        const, used = m.group(1), [u.strip() for u in m.group(2).split(",") if u.strip()]
        own = _owner(const, full)
        if own is None:
            continue
        for u in used:
            o = _owner(u, full)
            if o is not None and o != own:
                result[own[len(NS) + 1:]].add(o[len(NS) + 1:])
    return result


def _owner(const: str, full: list[str]) -> str | None:
    best = None
    for f in full:
        if const == f or const.startswith(f + "."):
            if best is None or len(f) > len(best):
                best = f
    return best


def textual_deps(body: str, names: list[str], own: str, order: dict[str, int]) -> set[str]:
    """Earlier declarations whose name occurs as an identifier (or dotted prefix of one) in the source text of
    `body` (docstring and comments stripped). Needed because the kernel term forgets definitions that the
    elaborator unfolds (e.g. type ascriptions `(u : HalfPlane ζ)`); a superset of imports is harmless."""
    code = re.sub(r"/-.*?-/", " ", body, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    known = set(names)
    found: set[str] = set()
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_.?'!]*", code):
        parts = tok.split(".")
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k])
            if cand in known and cand != own and order[cand] < order[own]:
                found.add(cand)
    return found


def main() -> None:
    probe = Path(sys.argv[1]).read_text(encoding="utf-8")
    deps_path = Path(sys.argv[2])
    spec = json.loads(Path(sys.argv[3]).read_text(encoding="utf-8"))
    dry = "--dry-run" in sys.argv
    force = "--overwrite" in sys.argv  # regenerate files this tool wrote earlier (same SPEC), before any seal
    found = blocks(probe)
    names = [d["name"] for d in spec["decls"]]
    missing = [n for n in names if n not in found]
    if missing:
        raise SystemExit(f"declarations not found in probe: {missing}")
    extra = sorted(set(found) - set(names))
    if extra:
        raise SystemExit(f"probe declarations missing from spec: {extra}")
    dep = owners(deps_path, names)
    file_of = {d["name"]: d["file"] for d in spec["decls"]}
    order = {n: k for k, n in enumerate(names)}
    for d in spec["decls"]:
        name, body = d["name"], found[d["name"]]
        dep[name] |= textual_deps(body, names, name, order)
        for u in dep[name]:
            if order[u] > order[name]:
                raise SystemExit(f"{name} depends on later declaration {u}")
        if d["kind"] == "theorem":
            body, k = re.subn(r":= by\n  sorry\n$", ":=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n"
                              "-- FROZEN_ANCHOR_PROOF_END\n", body)
            if k != 1:
                raise SystemExit(f"{name}: expected a `:= by\\n  sorry` body")
        path = ROOT / (d["file"].replace(".", "/") + ".lean")
        if path.exists() and not force:
            raise SystemExit(f"refusing to overwrite {path}")
        imports = list(spec["header"]) + [f"public import {file_of[u]}" for u in sorted(dep[name], key=order.get)]
        impl = d["file"].replace(".Frozen.", ".Internal.") if d["kind"] == "theorem" else None
        text = BANNER
        if impl:
            text += "-- FROZEN_ANCHOR_PREFIX_BEGIN\n"
        text += "module\n\n" + "\n".join(imports) + "\n"
        if impl:
            text += f"import {impl}\n"
        text += f"\n/-!\n# {d['title']}\n-/\n\n"
        text += ("@[expose] public section\n\n" if not impl else "public section\n\n")
        text += "noncomputable section\n\n" + "\n".join(d.get("opens", spec["opens"])) + f"\n\nnamespace {NS}\n\n" + body
        if impl:
            text += f"-- FROZEN_ANCHOR_SUFFIX_BEGIN\n\nend {NS}\n\nend\n\nend\n-- FROZEN_ANCHOR_SUFFIX_END\n"
        else:
            text += f"\nend {NS}\n\nend\n\nend\n"
        if dry:
            print(f"== {path.relative_to(ROOT)}  deps={sorted(dep[name], key=order.get)}")
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        if impl:
            ipath = ROOT / (impl.replace(".", "/") + ".lean")
            if ipath.exists() and not force:
                raise SystemExit(f"refusing to overwrite {ipath}")
            ipath.parent.mkdir(parents=True, exist_ok=True)
            anchor = d["file"].replace(".", "/") + ".lean"
            ipath.write_text(BANNER + "module\n\n/-!\n# Provider for `" + f"{NS}.{name}" + "`\n\n"
                             f"Implementation module for the frozen anchor `{anchor}`.\n"
                             "Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may "
                             "import it.\n-/\n", encoding="utf-8")
        print("wrote", path.relative_to(ROOT))


if __name__ == "__main__":
    main()
