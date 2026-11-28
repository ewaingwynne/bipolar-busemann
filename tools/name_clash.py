#!/usr/bin/env python3
"""Orchestrator pre-commit check: declaration names in untracked BipolarBusemann/*.lean files that clash with
names declared in other project files (or are declared twice among the new files).  Textual and conservative
(ignores namespaces): every CLASH line must be checked by hand.  Usage: python3 -I tools/name_clash.py"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
new = subprocess.run(["git", "ls-files", "--others", "--exclude-standard", "BipolarBusemann/"],
                     capture_output=True, text=True, cwd=ROOT).stdout.split()
pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                 r"(?:theorem|lemma|def|structure|abbrev|inductive|class)\s+([^\s(:{\[]+)", re.M)
names = lambda p: set(pat.findall((ROOT / p).read_text(encoding="utf-8")))
newn, old = {}, {}
for p in new:
    for n in names(p):
        newn.setdefault(n, []).append(p)
for p in (ROOT / "BipolarBusemann").rglob("*.lean"):
    rp = str(p.relative_to(ROOT))
    if rp not in new:
        for n in names(rp):
            old.setdefault(n, []).append(rp)
bad = 0
for n, ps in sorted(newn.items()):
    if n in old:
        print("CLASH", n, ps, old[n][:2]); bad += 1
    if len(ps) > 1:
        print("DUP-NEW", n, ps); bad += 1
print(f"{len(new)} new files, {len(newn)} names, {bad} suspicious")
sys.exit(1 if bad else 0)
