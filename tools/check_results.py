#!/usr/bin/env python3
"""Check that every fully qualified `BipolarBusemann.…` declaration named in RESULTS.md exists and depends only on
the standard axioms (propext, Classical.choice, Quot.sound).

Usage: python3 -I tools/check_results.py   (from the repository root; needs a built project)
"""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STD = {"propext", "Classical.choice", "Quot.sound"}
DECL_RE = re.compile(r"^(?:private |protected )?(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|instance) ([^\s:({\[]+)")

names = sorted(set(re.findall(r"`(BipolarBusemann\.[\w.'₀-₉]+)`", (ROOT / "RESULTS.md").read_text(encoding="utf-8"))))

decl_module = {}
for f in sorted((ROOT / "BipolarBusemann").rglob("*.lean")):
    mod = ".".join(f.relative_to(ROOT).with_suffix("").parts)
    ns = []
    for line in f.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^namespace (\S+)", line)
        if m:
            ns.append(m.group(1)); continue
        m = re.match(r"^end (\S+)", line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); continue
        m = DECL_RE.match(line)
        if m:
            decl_module.setdefault(".".join(ns + [m.group(1)]), mod)

missing = [n for n in names if n not in decl_module]
if missing:
    print("NOT FOUND:", ", ".join(missing)); sys.exit(1)

probe_dir = ROOT / ".lake" / "probes" / "results"
probe_dir.mkdir(parents=True, exist_ok=True)
probe = probe_dir / "Results.lean"
mods = sorted({decl_module[n] for n in names})
probe.write_text("".join(f"import {m}\n" for m in mods) + "\n" + "".join(f"#print axioms {n}\n" for n in names),
                 encoding="utf-8")
out = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, capture_output=True, text=True)
probe.unlink()
text = out.stdout + out.stderr
errors = [l for l in text.splitlines() if "error" in l and "getpwuid_r" not in l and "canonicalize" not in l]
if out.returncode != 0 or errors:
    print("\n".join(errors[:20]) or text[-2000:]); sys.exit(1)
blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text.replace("\n", " "))
bad = []
for decl, ax in blocks:
    axs = {a.strip() for a in ax.split(",") if a.strip()}
    if not axs <= STD:
        bad.append((decl, sorted(axs - STD)))
nofx = len(re.findall(r"does not depend on any axioms", text))
print(f"{len(names)} declarations in RESULTS.md; {len(blocks)} with standard axioms only checked, {nofx} axiom-free")
if bad or len(blocks) + nofx != len(names):
    print("NONSTANDARD or unaccounted:", bad); sys.exit(1)
print("RESULTS OK")
