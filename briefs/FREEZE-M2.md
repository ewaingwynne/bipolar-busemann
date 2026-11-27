# Brief FREEZE-M2 — mechanical freeze of the author-approved statement surface (ruling R4)

The author approved (ERRATA R4) the exact candidate `.lake/probes/surface/Surface.approved.lean`
(sha256 ca0e162d39f40dbbfa330f5fc5dff9722a4a181de9f0414f106d688626569a8f; identical to `Surface.lean`): 265 definitions +
35 theorems. You execute the freeze for the orchestrator. **This brief grants you, for this task only, write access to
`BipolarBusemann/Frozen/**`, provider stub modules under `BipolarBusemann/Internal/**` created by the freeze tool,
`frozen-anchor-manifest.json` (only through `tools/manifest_add.py`), `tools/manifest_add.py` (only its `REVISION`
constant), new files `tools/packet/*.py` (copied/adapted helpers), and `.lake/probes/freeze/`.** Everything else in hard
rule 1 stays read-only. You must not change a single byte of any approved declaration paragraph.

Pattern: the previous campaign's freeze in `~/directed-distance-ust` (read-only): `.lake/probes/surface3/{gen_deps.sh,
deps_probe.part.lean, SPEC.json}`, `tools/packet/make_manifest_spec.py`, and our `tools/freeze_from_probe.py`,
`tools/manifest_add.py`, `tools/check_frozen_anchors.py`, `tools/leanprobe.py` (read their docstrings and code first).

Steps:
1. `DEPS.txt`: elaborate `Surface.approved.lean` ++ a deps probe printing `DEP <const> :: [<used constants>]` for every
   `BipolarBusemann.*` constant (adapt `deps_probe.part.lean`; namespace `BipolarBusemann`).
2. `SPEC.json`: header = the approved file's `public import` lines; opens = the lines after `noncomputable section` (if any)
   exactly as in the candidate; decls = all 300 declarations IN FILE ORDER with kind (`definition` for
   def/structure/abbrev/instance/inductive, `theorem` for theorems), a module path under `BipolarBusemann.Frozen.*` grouped
   by topic (e.g. `Frozen.Walk.*`, `Frozen.Maps.*`, `Frozen.KMSW.*`, `Frozen.Geodesic.*`, `Frozen.Infinite.*`,
   `Frozen.Local.*`, `Frozen.Quadrant.*`, `Frozen.Section4.*`, `Frozen.Busemann.*`, `Frozen.Anchors.*` for theorems;
   file names from declaration names, dots → underscores, unique), and a short title from the docstring.
3. Run `python3 -I tools/freeze_from_probe.py .lake/probes/surface/Surface.approved.lean DEPS.txt SPEC.json` (try
   `--dry-run` first). If the tool needs an adaptation for this candidate (e.g. instances without names, `open … in` before
   a docstring, a `noncomputable` prefix, docstring-less instances), adapt the TOOL (report the diff), never the declarations.
4. `lake build` every new frozen module and every provider stub (build the leaves that import all others, or list them);
   theorems must give exactly one `sorry` warning each; nothing else may fail.
5. Byte check: for every declaration, its paragraph in the frozen file must be byte-identical to its paragraph in
   `Surface.approved.lean` (write a script; report "300/300 identical").
6. Manifest: adapt `make_manifest_spec.py` (namespace `BipolarBusemann`; approval_ref "review/approvals/M1-M2.md (probe
   sha256 ca0e162d…a8f); review/audits/AU-M1-anchors.md; review/audits/AU-M1-defs.md; ERRATA.md R4"; ruling_ref
   "ERRATA.md R1–R4, AUTO-1…AUTO-14"; approved_at 2026-11-26; source_range from each docstring's `paper.txt:L…` locator —
   report any declaration without one and give it the nearest correct locator), set `REVISION` in `manifest_add.py` to
   `paper.txt sha256:fbd4099534a932fe2a9be66c1766799c4baa519cb550ca01bf2256fe7ea526e0`, run `manifest_add.py`.
7. `tools/check.sh` must print ALL CHECKS PASSED (it runs `check_frozen_anchors.py`, ABI verification and the build).
   Report DRAFT_ANCHORS = 35 (list) and the definition count.
Do not commit (the orchestrator commits). No subagents, no background processes (use `timeout`; long builds in the
foreground). Report: SPEC summary (directory layout), tool adaptations (diffs), build output, byte-check result, manifest
counts, check.sh output, and anything unexpected.
