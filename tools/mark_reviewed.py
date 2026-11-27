#!/usr/bin/env python3
"""Mark the nodes and coverage items of a slice packet as REVIEWED by the given reviewer (orchestrator only).

Usage: python3 -I tools/mark_reviewed.py SLICE REVIEWER_TAG [--with-orchestrator]
Run only after the slice review's fixes have been applied and the merged graph lints.
Records whose EXTRACTOR is the reviewer itself (nodes the review's fixes added) cannot be self-reviewed:
they are left PROPOSED with REVIEWER '-' and are reviewed by the global review. Records the orchestrator added
(`EXTRACTOR: orchestrator/...`) are deferred the same way unless --with-orchestrator says the reviewer saw them.
"""
import re, sys
from pathlib import Path
slice_, tag = sys.argv[1], sys.argv[2]
with_orch = "--with-orchestrator" in sys.argv[3:]
p = Path(__file__).resolve().parent.parent / "graph" / "packets" / f"slice-{slice_}.md"
blocks = re.split(r"(\n\s*\n)", p.read_text(encoding="utf-8"))
deferred = []
for i, b in enumerate(blocks):
    if not re.search(r"(?m)^(TOPOLOGY|COVERAGE)_STATUS: ", b):
        continue
    if re.search(rf"(?m)^EXTRACTOR: {re.escape(tag)}(?:\s|$)", b) or (
            not with_orch and re.search(r"(?m)^EXTRACTOR: orchestrator/", b)):
        b = re.sub(r"(?m)^TOPOLOGY_STATUS: .*$", "TOPOLOGY_STATUS: PROPOSED", b)
        b = re.sub(r"(?m)^COVERAGE_STATUS: .*$", "COVERAGE_STATUS: PROPOSED", b)
        b = re.sub(r"(?m)^REVIEWER: .*$", "REVIEWER: -", b)
        m = re.search(r"(?m)^(?:NODE|ITEM|ID): (.*)$", b)
        deferred.append(m.group(1) if m else "?")
    else:
        b = re.sub(r"(?m)^TOPOLOGY_STATUS: .*$", "TOPOLOGY_STATUS: REVIEWED", b)
        b = re.sub(r"(?m)^COVERAGE_STATUS: .*$", "COVERAGE_STATUS: REVIEWED", b)
        b = re.sub(r"(?m)^REVIEWER: .*$", f"REVIEWER: {tag}", b)
    blocks[i] = b
p.write_text("".join(blocks), encoding="utf-8")
print("marked", p.name, "; deferred to global review:", ", ".join(deferred) or "none")
