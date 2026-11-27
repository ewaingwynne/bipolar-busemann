# Audit brief AU-LB: sealed anchor `BipolarBusemann.prop_2_11_limit` (Prop 2.11, second statement)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read it in
full first. Read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-21; especially AUTO-6, AUTO-9 and AUTO-11). Do
not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.prop_2_11_limit.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.prop_2_11_limit` in `BipolarBusemann.Internal.Anchors.prop_2_11_limit`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/prop_2_11_limit.lean`. The baseline is `8d25a12`; the seal commit
  is `6bc8a8b`.
- **Source:** `P/source/paper.txt`:
  - Prop 2.11, L918–L935;
  - Def 2.9 (`M_{−∞,∞}`), L842–L880;
  - the Benjamini–Schramm topology, around L900–L917.

  Check formulas against the PDF `P/source/busemann.pdf`.
- **Source audit:** `P/review/source-audit/S2.md`, especially P5, P6 and Q1.
- **Definitions used:** `LocalMap`, its topology, `ProbabilityMeasure LocalMap` with its topology, `LocalMap.ball`,
  `Weights.IsPlaneLaw`, `ballOfPlane`, `Weights.lawMnRooted`, `LocalMap.ofRooted`, `rfRootedAt`, `coneEvent`,
  `Weights.lawZ`.
  - These were audited at M1 (`P/review/audits/AU-M1-defs.md`).
  - Bind to that audit if the bytes are unchanged since `8d25a12`.
  - Re-read `IsPlaneLaw`, `lawMnRooted`, `ballOfPlane` and the `LocalMap` topology instance in full.

## Tasks (skill order)

1. **Pin.** Check the ABI: `leanprobe.py abi` against the manifest.
2. **Reconstruct and table.** Reconstruct the second statement of Prop 2.11 independently. Then fill in the five-bin
   table and fail on EXCESS. Check in particular:
   - **Quantifier order and independence:** `∃ μ` comes before `∀ ℓ r n`, so the limit is independent of `(ℓ, r, n_k)`.
   - **Convergence sense:** `Tendsto` in `ProbabilityMeasure LocalMap` with the weak topology induced by the local
     (Benjamini–Schramm) topology on `LocalMap` is the paper's notion.
   - **`IsPlaneLaw`:** it characterizes "the law of `(M_{−∞,∞}, λ_0)`" through cylinders, without hidden mass on
     "undefined".
   - **`lawMnRooted`:** it is the law of `M_{n_k}` rooted at a uniform edge (tail dart), with the correct normalization.
   - **Admissibility hypothesis:** it is exactly the first statement's bound.
3. **Inhabitation.** The admissibility hypothesis is satisfiable: the sealed `prop_2_11_exists` provides it. The
   conclusion is not vacuous.
4. **Seal.**
   - The only change from the baseline is the proof body
     (`git -C P diff 8d25a12 6bc8a8b -- BipolarBusemann/Frozen/Anchors/prop_2_11_limit.lean`).
   - `lake build` succeeds on the anchor.
   - `leanprobe.py axioms` shows no non-standard axioms.
5. **Provider sanity (no smuggling).** Read the provider and `P/BipolarBusemann/Internal/LocalLimit/{Limit,Window,Ball,Exhaust}*.lean`.
   Skim `Infrastructure/Probability/{BlockHoeffding,Scheffe}` and `Infrastructure/Walk/Fluct/Oscillation`. Confirm:
   - no hypothesis is assumed that the source proves;
   - conditional helpers (`*_of_compat`, `*_of_vertexExh`) are discharged in the final chain;
   - every `Prop` package has a non-vacuity lemma;
   - no draft anchor or other provider is imported;
   - the adopted AUTO-11 route (Hoeffding windows in place of [DZ10]) proves the statement as printed.

Put transient Lean checks in `P/.lake/probes/AU-LB/` and delete them afterwards. Disk is tight: run no full builds.
Another worker is writing `Internal/CutGlue/*`; ignore those files.

## Output

Write `P/review/audits/AU-LB-prop211-limit.md` with the verdict lines of the skill, each backed by commands and outputs:
- `DECLARATION_FIDELITY`;
- the five-bin table;
- inhabitation;
- `SEAL`;
- `AXIOMS`;
- `STATUS: PROVED | FAIL`.

Add any finding. Do not edit any other file and do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the
verdict lines and any finding.
