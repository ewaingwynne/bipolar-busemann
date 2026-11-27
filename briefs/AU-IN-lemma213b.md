# Audit brief AU-IN: sealed anchor `BipolarBusemann.lemma_2_13_boundaries` (Lemma 2.13, first part: the boundaries of M_{n,∞})

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for **one sealed theorem**; read it
in full first. Read `P/CLAUDE.md` and `P/ERRATA.md`, in particular rulings R1–R5 and the AUTO entries that mention Lemma
2.13 or the boundary sets. Do not spawn subagents.

## Target and baselines

- **Manifest entry:** `thm.lemma_2_13_boundaries.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.lemma_2_13_boundaries`.
- **Baseline:** the freeze `8d25a12`. The anchor was not touched by the R5 re-freeze; confirm this with `git -C P log`.
- **Seal commit:** the latest commit touching `BipolarBusemann/Frozen/Anchors/lemma_2_13_boundaries.lean`.
- **Source:** `P/source/paper.txt`, checked against the PDF `P/source/busemann.pdf`. Read:
  - Def 2.9 and Remark 2.10 with (2.10), L847–L933;
  - the conventions L947–L969;
  - Lemma 2.13 with (2.11)–(2.13) and its proof, L970–L1046;
  - Lemma 2.7, from L786.

  The anchor is the *boundaries* half of Lemma 2.13. It is a conjunction of 16 statements: (B1)–(B4), (U1)–(U3),
  (R1)–(R3), (L1)–(L3) and (E1)–(E3), in the naming of `P/review/plans/maps-side-design.md` §4.1. The *submap* half is a
  separate draft anchor, out of scope.
- **Source audit:** `P/review/source-audit/S2.md`, in particular P3 (the a.s. event and the "contradiction" step of the
  proof) and any items on the boundary paths β_n^L, β_n^R.
- **Definitions in the statement's closure:**
  - walk and stages: `Weights.lawZ`, `stage`, `shiftSeq`, `lamId`, `KState` (`UL`, `UR`, `LR`, `LL`);
  - times: `urTimes`, `ulTimes`, `lrTimes`, `planeEdgeTime`, `edgeTime`, `evLim`, `evLimBot`;
  - boundary paths: `betaL`, `betaR`, `leftInPlane`, `rightOutPlane`, `planeLim`, `KState.leftIn`, `KState.rightOut`.

  They were audited at M1. If their bytes are unchanged since `8d25a12`, bind to that audit. Still re-read `betaL`,
  `betaR`, `urTimes`, `ulTimes`, `lrTimes` and `planeLim` in full. These encode the paper's β_n^L, β_n^R and the boundary
  edge sets; check that they denote the paper's objects. Pay attention to times versus edge ids, and to the index shift
  `k : ℕ+`.

## Tasks (skill order)

1. **Pin.** Check the ABI with
   `python3 -I P/tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_13_boundaries BipolarBusemann.lemma_2_13_boundaries`
   against the manifest.
2. **Reconstruct and tabulate.** Reconstruct each of the 16 conjuncts from the paper, as the claims of Lemma 2.13 and the
   facts its proof states, and build the five-bin table; fail on EXCESS. For each conjunct, say which sentence of the paper
   or the proof it formalizes. Flag any conjunct that is stronger or weaker than the source, or that the paper does not
   state. Check in particular:
   - the monotonicity directions (as `j` grows, as `a ↓`);
   - (U3), (R3) and (L3) as set equalities with `betaR` and `betaL`;
   - (B4): every `betaL n k` is defined;
   - (E1)–(E3): the eventual-value statements;
   - "almost surely, for all n ∈ ℤ" as the order of quantifiers.
3. **Inhabitation.** `W.lawZ` is a probability measure for every `Weights` (or exhibit one `W`), so the a.s. statement is
   not vacuous.
4. **Seal.** Confirm that the only change from the baseline is the proof body. Run
   `lake build BipolarBusemann.Frozen.Anchors.lemma_2_13_boundaries` and `leanprobe.py axioms`.
5. **Provider sanity.**
   - Read the provider `P/BipolarBusemann/Internal/Anchors/lemma_2_13_boundaries.lean` and
     `P/BipolarBusemann/Internal/Boundary/*.lean` (about 2650 lines).
   - Look for `Prop` packages and check that they have non-vacuity lemmas.
   - Confirm no smuggled hypothesis.
   - Confirm that no DRAFT_SORRY anchor or provider is imported.
   - Confirm that any DLQG1 code is attributed in `PROVENANCE.md`.

Put transient checks in `P/.lake/probes/AU-IN/` and delete them afterwards. Run no full builds; check `df -h ~` first,
since the disk is tight (about 4 GB free). Another worker is writing `Internal/Quadrant/FinGeod*`; ignore those files.

## Output

Write `P/review/audits/AU-IN-lemma213b.md` with the skill's verdict lines, plus the commands and outputs behind each:
- `DECLARATION_FIDELITY`
- the five-bin table
- a per-conjunct source map
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
