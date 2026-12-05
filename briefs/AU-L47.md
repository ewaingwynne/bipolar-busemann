# Audit brief AU-L47: sealed anchors `lemma_4_7`, `thm_1_7_i`, `thm_1_7_ii`, `prop_1_8_i`, `prop_1_8_ii`

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Before you start, read:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full, and follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`: R5, R6, AUTO-5, AUTO-8, AUTO-29, AUTO-31.
- The earlier audits `P/review/audits/AU-T16-thm16.md`, `AU-T17-thm17-iii-iv.md` and `AU-P18a-prop18-y.md`. Bind to them for
  shared definitions whose bytes are unchanged.

## Targets

All five are SEALED; check the manifest ids. Implementations are in `Internal/Anchors/{lemma_4_7,thm_1_7_i,thm_1_7_ii,
prop_1_8_i,prop_1_8_ii}.lean`. Baseline is `2ac4754` (tag `surface-v3`).

Sources, in `P/source/paper.txt`; check every formula against the PDF:
- Lemma 4.7: L2495–2497 and its proof (§4.4).
- Theorem 1.7: L399–420.
- Proposition 1.8: L440–490.

Definitions in the closure: `sliceG`, `sliceMap`, `MapWM` (σ-algebra ⊤), `qGeod`, `thetaX`, `coalescence?`,
`IsQMostGeodesic` (v3, with the barrier clause), `IsInfGeodesic` (v2), `RightFacesHalf`, `LeftFacesHalf`, `iIndepFun`,
`IdentDistrib`.

## Tasks (skill order), for each anchor

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS.
   - **lemma_4_7.**
     - Is `sliceG left xdp (shiftSeq ξ 0) k` the paper's slice G^q_k (Definition before Lemma 4.7): the region between
       `P^q_{x_{k-1}}` and `P^q_{x_k}` up to coalescence, as a rooted map with missing edges?
     - Check the face set `RightFacesHalf (range p) ∩ LeftFacesHalf (range q)` in the frozen `sliceG`.
     - Is `iIndepFun` over `k ∈ ℤ` the paper's "independent"? Is "stationary" as `IdentDistrib` to k = 1 (for k ≥ 1) and
       to k = 0 (for k ≤ 0) faithful?
     - Are both `left` values and both XDP kinds covered?
     - Is the first conjunct (all slices defined) non-vacuous?
   - **thm_1_7_i, thm_1_7_ii.**
     - Are the increments independent over ℤ, with the two stationarity families as printed?
     - Are the hypotheses `hX`, `hB` satisfiable via `thm_1_6`?
   - **prop_1_8_i, prop_1_8_ii.**
     - Are the Y increments for k ≥ 1 (`ℕ+`) independent and identically distributed?
     - Is natural-number subtraction safe?
     - Are the hypotheses satisfiable via `prop_1_8_exists_y`?
3. **Inhabitation.** Every hypothesis must be satisfiable for the real objects; give a compiled probe for each.
4. **Seal.** Confirm only the proof body changed. Run `lake build`, `python3 -I tools/leanprobe.py axioms` and
   `python3 -I tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the providers, `Internal/Section4/Lemma47Prov.lean`, `Thm17iLengths.lean` (`thm_1_7_{i,ii}_of_lemma47`) and
     `Prop18QFinal.lean` (`prop_1_8_{i,ii}_of_thm17`).
   - Trace that every conditional helper on the chain is discharged, not assumed:
     - `lemma45` (`Lemma45Done2`);
     - `slices_determined` (`RigidCoreDoneMain`);
     - `ae_sliceG_isSome` (`SliceOuterLate`);
     - `ae_hout` (`SliceOuterHout`);
     - `qm_law` (`Prop18QMain`).
   - Check that every Prop package on the chain has a non-vacuity lemma: `SliceGood5`, `H1Good`, `H2Good`, `Glue3Good`,
     `ArcFacts`, `QmEta`. Grep for their `ae_…` lemmas.
   - Confirm no DRAFT_SORRY anchor or provider is in the import closure. The remaining drafts are `prop_1_8_v` and
     `lemma_4_12`.

Put transient checks in `P/.lake/probes/AU-L47/` and delete them afterwards. Run no full builds. Ignore any untracked files.

## Output

Write `P/review/audits/AU-L47.md`. For each of the five anchors, give the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for all five anchors and any findings.
