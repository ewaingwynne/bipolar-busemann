# Audit brief AU-IN2: sealed anchor `BipolarBusemann.lemma_2_13_submap` (Lemma 2.13, second part: the submaps M_{n,∞} and M_{-∞,n})

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for **one sealed theorem**; read it
in full first. Read `P/CLAUDE.md` and `P/ERRATA.md`, in particular rulings R1–R5 and the AUTO entries that mention Lemma
2.13 or the boundary sets. Do not spawn subagents.

## Target and baselines

- **Manifest entry:** `thm.lemma_2_13_submap.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.lemma_2_13_submap`.
- **Baseline:** the freeze `8d25a12`. The anchor was not touched by the R5 re-freeze; confirm this with `git -C P log`.
- **Seal commit:** the latest commit touching `BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean`.
- **Source:** `P/source/paper.txt`, checked against the PDF `P/source/busemann.pdf`. Read:
  - Def 2.9 and Remark 2.10 with (2.10), L847–L933;
  - the conventions L947–L969;
  - Lemma 2.13 with (2.11)–(2.13) and its proof, L970–L1046;
  - Lemma 2.7, from L786.

  The anchor is the *submap* half of Lemma 2.13: (F1)–(F6) in the naming of `P/review/plans/maps-side-design.md` §4.1.
  - (F1), (F2): the left and right faces of `pathTimes ξ n`.
  - (F3), (F4): the edge sets of the two halves.
  - (F5), (F6): the `betaL` times are `< n` and the `betaR` times are `> n`.
  The *boundaries* half is the separate sealed anchor `lemma_2_13_boundaries`, already audited in
  `P/review/audits/AU-IN-lemma213b.md`; it is out of scope except as a consumed dependency.
- **Source audit:** `P/review/source-audit/S2.md`, in particular P3 (the a.s. event and the "contradiction" step of the
  proof) and any items on the boundary paths β_n^L, β_n^R.
- **Definitions in the statement's closure:**
  - faces of the plane: `LeftFacesPlane`, `RightFacesPlane`, `FaceAdjPlane`, `faceLeftOf`, `faceRightOf`,
    `faceSidePlane`, `faceIdOfDart`;
  - the path: `pathTimes`;
  - boundary paths: `betaL`, `betaR`;
  - also `Weights.lawZ`, `stage`, `evLim`, `evLimBot`.

  They were audited at M1. If their bytes are unchanged since `8d25a12`, bind to that audit. Still re-read `LeftFacesPlane`, `RightFacesPlane`, `FaceAdjPlane`,
  `faceSidePlane` and `pathTimes` in full. Check that they denote the paper's objects:
  - faces are identified with the times of the face steps;
  - the external face is excluded;
  - the path is `β_n^L ∪ {λ_n} ∪ β_n^R` as times.

## Tasks (skill order)

1. **Pin.** Check the ABI with
   `python3 -I P/tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_13_submap BipolarBusemann.lemma_2_13_submap`
   against the manifest.
2. **Reconstruct and tabulate.** Reconstruct each of the 6 conjuncts from the paper, as the claims of Lemma 2.13 and the
   facts its proof states, and build the five-bin table; fail on EXCESS. For each conjunct, say which sentence of the paper
   or the proof it formalizes. Flag any conjunct that is stronger or weaker than the source, or that the paper does not
   state. Check in particular:
   - (F1)/(F2): is "the faces of `M_{n,∞}`" the left faces of the path, with face `j` the face created at step `j`? Check
     the boundary case `j = n` (strict `n < j` versus `j ≤ n`).
   - (F3)/(F4): the edge sets. Here `t ≥ n` (respectively `t ≤ n`) is described as the path's half plus the edges
     adjacent to a face of that side and not on the other boundary. See `maps-side-design.md` §7 item 7(ii) on the `none`
     faces.
   - "almost surely, for all n ∈ ℤ" as the order of quantifiers.
3. **Inhabitation.** `W.lawZ` is a probability measure for every `Weights` (or exhibit one `W`), so the a.s. statement is
   not vacuous.
4. **Seal.** Confirm that the only change from the baseline is the proof body. Run
   `lake build BipolarBusemann.Frozen.Anchors.lemma_2_13_submap` and `leanprobe.py axioms`.
5. **Provider sanity.**
   - Read the provider `P/BipolarBusemann/Internal/Anchors/lemma_2_13_submap.lean` and
     the new `P/BipolarBusemann/Internal/Boundary/{TD,FaceEx,Straddle,Submap}*.lean` (about 1360 lines).
   - Look for `Prop` packages and check that they have non-vacuity lemmas.
   - Confirm no smuggled hypothesis.
   - Confirm that no DRAFT_SORRY anchor or provider is imported.
   - Confirm that any DLQG1 code is attributed in `PROVENANCE.md`.

Put transient checks in `P/.lake/probes/AU-IN2/` and delete them afterwards. Run no full builds; check `df -h ~` first,
since the disk is tight (about 4 GB free). Other workers are writing `Internal/Quadrant/FinGeod*` and `Internal/Boundary/{RightOut,Merge}*`; ignore those
files.

## Output

Write `P/review/audits/AU-IN2-lemma213s.md` with the skill's verdict lines, plus the commands and outputs behind each:
- `DECLARATION_FIDELITY`
- the five-bin table
- a per-conjunct source map
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

When AU-IN2 is done, audit the second anchor in `P/briefs/AU-IN7-lemma215r.md` in the same way.

Final message: the verdict lines for both anchors and any findings.
