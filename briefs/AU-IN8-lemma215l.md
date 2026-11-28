# Audit brief AU-IN8: sealed anchor `BipolarBusemann.lemma_2_15_left` (Lemma 2.15, leftmost directed paths merge)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly; read it in full first. Read
`P/CLAUDE.md` and `P/ERRATA.md`, including AUTO-27 and AUTO-28. Do not spawn subagents. The right case was audited in
`P/review/audits/AU-IN7-lemma215r.md`; read it for context.

## Target

- **Anchor:** `thm.lemma_2_15_left.v1`, SEALED. The implementation is `BipolarBusemann.Internal.lemma_2_15_left`.
- **Baseline:** the freeze `8d25a12`. The seal is the latest commit touching
  `BipolarBusemann/Frozen/Anchors/lemma_2_15_left.lean`.
- **Source:** Lemma 2.15 and its proof (`P/source/paper.txt` L1114–1140, checked against the PDF), together with the
  definitions of leftmost and rightmost directed paths (L316–L333). The proof's left case is by reflection:
  `lem:2.15#mirror-paths`, `P/review/plans/maps-side-design.md` §5.2.
- **Definitions in the closure:** `leftPathPlane`, `leftOutPlane`, `planeLim`, `KState.leftOut`, `Weights.lawZ`. Bind
  to the M1 audit if their bytes are unchanged; re-read `leftPathPlane` and `leftOutPlane` in full.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table. The statement is the mirror of the right case: for all
   `p q : ℤ × Bool`, both leftmost paths are defined forever and merge up to a shift. Check the indexing and the single
   a.s. event, as for AU-IN7.
3. **Inhabitation.** `W.lawZ` is a probability measure.
4. **Seal.** The only change from the baseline is the proof body. Run `lake build`, `leanprobe.py axioms` and
   `tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the provider and `Internal/Boundary/LeftMerge.lean`.
   - Skim the reflection chain: `Internal/Transport/{Coupling*,MirrorPlane,MirrorSel*,TimeMap,Window*,PartIso*,Sel*,SelBridge*}`.
   - The proof uses `coup_law` (the coupling `Psi` pushes `W.lawZ` to `W.dual.lawZ`; it rests on the sealed `lemma_2_14`)
     and the sealed `lemma_2_15_right` for `W.dual`. Check that `W.dual` is a legitimate `Weights` instance: the
     frozen `Weights.dual`, whose existence is part of the frozen surface.
   - Confirm no smuggled hypothesis, and that no DRAFT_SORRY anchor or provider is imported.

Put transient checks in `P/.lake/probes/AU-IN8/` and delete them afterwards. Run no full builds. Another worker writes
`Internal/Section4/*`; ignore it.

## Output

Write `P/review/audits/AU-IN8-lemma215l.md` with the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
