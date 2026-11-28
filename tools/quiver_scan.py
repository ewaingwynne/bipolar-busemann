#!/usr/bin/env python3
"""Quiver-instance scan of the frozen surface (ruling R6, finding F7).

Elaborates every frozen constant and, for each occurrence of a distance or path predicate (`XDPKind.dist`,
`XDPKind.fin?`, `IsBusemann`, `Admissible`, `Quiver.Path`, `Quiver.Reachable`, `ldp`, `sdp`, `Quiver.Hom`), inspects the
carrier and instance arguments. It fails if any of them is `ℕ` or an order-category quiver (`ReflQuiver`, `smallCategory`,
`Preorder`): the frozen `HalfPlane ζ` is a `def` equal to `ℕ`, so a missing instance import silently resolves to Mathlib's
order category on `ℕ` (F7). Usage: python3 -I tools/quiver_scan.py   (exit 0 = clean)."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
mods = sorted("BipolarBusemann." + p.relative_to(ROOT / "BipolarBusemann").with_suffix("").as_posix().replace("/", ".")
              for p in (ROOT / "BipolarBusemann/Frozen").rglob("*.lean"))
body = (ROOT / "tools/lean/QuiverScanBody.lean.in").read_text(encoding="utf-8")
probe = ROOT / ".lake/probes/quiver_scan/QuiverScan.lean"
probe.parent.mkdir(parents=True, exist_ok=True)
probe.write_text("import Mathlib\n" + "".join(f"import {m}\n" for m in mods) + "\n" + body, encoding="utf-8")
r = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, capture_output=True, text=True)
out = "\n".join(l for l in (r.stdout + r.stderr).splitlines() if "getpwuid" not in l and "canonicalize" not in l)
print(out.strip())
ok = r.returncode == 0 and "error" not in out
print("QUIVER SCAN OK" if ok else "QUIVER SCAN FAILED")
sys.exit(0 if ok else 1)
