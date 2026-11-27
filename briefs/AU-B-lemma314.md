# Audit brief AU-B: sealed anchor `BipolarBusemann.lemma_3_14` (Lemma 3.14, the law of the first bead)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for **one sealed theorem**; read it
in full first. Read `P/CLAUDE.md` and `P/ERRATA.md` (rulings R1–R5 and the AUTO entries). Do not spawn subagents.

## Target and baselines

- **Manifest entry:** `thm.lemma_3_14.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.lemma_3_14`.
- **Baseline:** the freeze `8d25a12`. The anchor's bytes were not touched by the R5 re-freeze; confirm this with
  `git -C P log -- BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`.
- **Seal commit:** the commit that changes the proof body to `by exact BipolarBusemann.Internal.lemma_3_14 W μ hμ n ℓ r M hM`.
  Find it with `git -C P log -1 -- BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`.
- **Source:** `P/source/paper.txt`, checked against the PDF `P/source/busemann.pdf`:
  - Def 3.1 (the quadrant map) and (3.5) (the events `A_n`, `B_n`);
  - Lemma 3.8;
  - Def 3.13 (bead, first bead D), L1915–L1931;
  - Lemma 3.14, its formula (3.12)–(3.14) and its proof, from L1932;
  - the face-weight dictionary of Section 1 and Section 2 (Thm 2.5, Cor 2.6).

  `paper.txt` garbles hats, fractions and sub/superscripts, so check every formula against the PDF.
- **Source audit:** `P/review/source-audit/S3.md`. Look for the Lemma 3.14 items, including typo T1 in (3.12).
- **Design notes:** `P/review/plans/section34-design.md` §4.3 and §9 F4. F4 is the orchestrator's check of the exponent
  and of the face-weight dictionary. Verify it independently; do not trust it.
- **Definitions in the statement's closure:**
  - maps: `IsQuadrantLaw`, `Weights`, `Weights.nu`, `Rep`, `IsMnLR`, `isoSetoid`, `MAll`, `MAll.ofRel`, `IsBead`,
    `faceCount`;
  - infinite: `firstBead`, `firstCutIdx`, `leftBdyVtx`, `eastVtx`, `ulEntry`, `lrEntry`, `leftBdyEdges`, `rightBdyEdges`,
    `SideEdgesHalf`, `LeftFacesHalf`, `FaceAdjHalf`, `faceSideHalf`, `faceIdOfDart`, `evLim`;
  - KMSW: `KSubDM`, `stageN`, `KState`.

  They were audited at M1. If their bytes are unchanged since `8d25a12`, bind to that audit. Still re-read `firstBead`,
  `firstCutIdx`, `SideEdgesHalf`, `LeftFacesHalf`, `KSubDM` and `MAll.ofRel` in full. These encode "the first bead"; the
  question is whether they really denote the paper's D.

## Tasks (skill order)

1. **Pin.** Check the ABI with `python3 -I P/tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_3_14 BipolarBusemann.lemma_3_14`
   against the manifest.
2. **Reconstruct and tabulate.** Reconstruct the statement independently from the PDF and build the five-bin table; fail
   on EXCESS. Check in particular:
   - Is the event `{firstBead ζ = some ⟦M⟧}` the paper's `{D = d}`? In particular:
     - the class identification (`MAll.ofRel`, `isoSetoid`, marked outer face);
     - the boundary lengths `ℓ`, `r` and the size `n` (edges);
     - the role of the cut vertex;
     - the external-face convention ("the external face contains the left boundary segment on its left").
   - Exponents and weights:
     - Is `ν(east)^(n − Σ faceCount)` the paper's power of `ν(1,−1)`? Check the count `#E − #F` of non-face steps,
       including the closing east step, and the single-edge case.
     - Is `∏ ν(face (b−1)(a−1))^{f_{a,b}}` the paper's product? Check that the indices `(a, b)` of `faceCount` match the
       face type in (3.14), which may be reversed.
   - The quantifiers: every bead `M` (`IsBead M.1`), every `μ` with `IsQuadrantLaw W 0 μ`, every `W`.
3. **Inhabitation.** The hypotheses are satisfiable: `IsQuadrantLaw W 0 μ` has a solution (sealed
   `exists_unique_quadrantLaw`), and beads exist (a single edge). Check that the conclusion is not vacuous: for the
   single-edge bead, the right side is `ν(east)`, which is positive under the frozen `Weights` axioms.
4. **Seal.** Confirm that the only change from the baseline is the proof body
   (`git -C P diff 8d25a12 <seal commit> -- BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`). Run
   `lake build BipolarBusemann.Frozen.Anchors.lemma_3_14` and
   `python3 -I P/tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.lemma_3_14 BipolarBusemann.lemma_3_14`.
5. **Provider sanity.**
   - Read the provider `P/BipolarBusemann/Internal/Anchors/lemma_3_14.lean` and
     `P/BipolarBusemann/Internal/Quadrant/Bead*.lean` (about 3000 lines).
   - Check `BeadCriterion`, `BeadStageLink` and `BeadNoEarlierCut`: these `Prop` packages are now theorems
     (`beadStageLink`, `beadNoEarlierCut`); confirm that the provider uses the theorems, not hypotheses.
   - Confirm no smuggled hypothesis.
   - Confirm that no DRAFT_SORRY anchor or provider is imported (the manifest lists the states).
   - Note any copied DLQG1 code without a `PROVENANCE.md` row.

Put transient checks in `P/.lake/probes/AU-B/` and delete them afterwards. Run no full builds; check `df -h ~` first,
since the disk is tight (about 5 GB free). Another worker is writing `Internal/Boundary/*` and
`Internal/Anchors/lemma_2_13_boundaries.lean`; ignore those files.

## Output

Write `P/review/audits/AU-B-lemma314.md` with the skill's verdict lines and the commands and outputs behind each:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
