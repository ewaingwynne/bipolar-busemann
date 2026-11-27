#!/usr/bin/env python3
"""Byte audit of BipolarBusemann/Frozen/ against HEAD (brief R5c).

Classifies every frozen file as: new file | body replaced (only the files allowed by the brief) |
docstring locator only (the only differences are `paper.txt:L..` locators, and exactly the expected ones) |
unchanged.  Any other change makes the audit fail (exit 1).  Usage: python3 -I tools/packet/byte_audit.py"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BODY_REPLACED = {"BipolarBusemann/Frozen/Quadrant/IsQMostGeodesic.lean", "BipolarBusemann/Frozen/Quadrant/sliceH.lean"}
NEW_ALLOWED = {f"BipolarBusemann/Frozen/Infinite/{n}.lean"
               for n in ("rightPathEdgesHalf", "leftPathEdgesHalf", "BetweenFacesHalf", "BetweenEdgesHalf")}
LOCATORS = {  # file -> (old, new)
    "Anchors/prop_1_8_iii": ("L452", "L456-457"), "Anchors/prop_1_8_iv": ("L474", "L480"),
    "Anchors/prop_1_8_v": ("L476", "L482"), "Infinite/stage": ("L847-856", "L847-861"),
    "Anchors/lemma_2_18": ("L1211-1226", "L1211-1236"), "Anchors/lemma_2_19_rightmost": ("L1283-1285", "L1272-1279"),
    "Anchors/prop_2_11_limit": ("L927-933", "L925-933"),
}
LOC = {f"BipolarBusemann/Frozen/{k}.lean": v for k, v in LOCATORS.items()}
RE = re.compile(r"paper\.txt:L[\d-]+")


def head(path):
    r = subprocess.run(["git", "show", f"HEAD:{path}"], cwd=ROOT, capture_output=True)
    return r.stdout if r.returncode == 0 else None


def main():
    files = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "BipolarBusemann/Frozen").rglob("*.lean"))
    gone = subprocess.run(["git", "ls-tree", "-r", "--name-only", "HEAD", "BipolarBusemann/Frozen"], cwd=ROOT,
                          capture_output=True, text=True).stdout.split()
    errors, counts = [], {"new file": 0, "body replaced": 0, "docstring locator only": 0, "unchanged": 0}
    for g in gone:
        if g not in files:
            errors.append(f"{g}: deleted")
    for f in files:
        old, new = head(f), (ROOT / f).read_bytes()
        if old is None:
            kind = "new file"
            if f not in NEW_ALLOWED:
                errors.append(f"{f}: unexpected new file")
        elif old == new:
            kind = "unchanged"
            if f in BODY_REPLACED or f in LOC:
                errors.append(f"{f}: expected a change")
        elif f in BODY_REPLACED:
            kind = "body replaced"
        else:
            kind = "docstring locator only"
            o, n = old.decode(), new.decode()
            if f not in LOC:
                errors.append(f"{f}: unexpected change")
            else:
                a, b = LOC[f]
                if RE.sub("LOC", o) != RE.sub("LOC", n):
                    errors.append(f"{f}: changes beyond locators")
                ol, nl = RE.findall(o), RE.findall(n)
                exp = [x.replace(a, b) if x.endswith(a) else x for x in ol]
                if exp != nl or sum(1 for x in ol if x.endswith(a)) != 1:
                    errors.append(f"{f}: locator change is not exactly {a} -> {b}")
        counts[kind] += 1
        if kind != "unchanged":
            print(f"{kind:24s} {f}")
    print(counts)
    if errors:
        print("AUDIT FAILED:"); print("\n".join(errors)); sys.exit(1)
    print("AUDIT OK: no other change in BipolarBusemann/Frozen/")


main()
