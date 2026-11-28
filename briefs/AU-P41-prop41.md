# Audit brief AU-P41: sealed anchor `BipolarBusemann.prop_4_1` (Proposition 4.1: independence of M̂_{n,∞} and M̂′_{n,∞}; law of M̂_{n,∞})

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Before starting, read:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full. Follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`, in particular AUTO-13 (S4-Q1: the root and flags of M̂′, and that the edges of β_n are flagged missing).
- `P/review/audits/AU-M1-anchors.md`, finding F-C, which added the `hatMap'`-defined conjunct.

## Target

- **Anchor:** `thm.prop_4_1.v1`, SEALED. The implementation is `BipolarBusemann.Internal.prop_4_1`
  (`Internal/Anchors/prop_4_1.lean`).
- **Baseline:** `2ac4754` (tag `surface-v3`). The seal is the latest commit touching `Frozen/Anchors/prop_4_1.lean`.
- **Source:** `P/source/paper.txt`. Check every formula against `P/source/busemann.pdf`.
  - Definitions of M̂_{n,∞}, M̂′_{n,∞}, their roots and the missing edges: around L2140–2176.
  - The statement of Proposition 4.1: L2172–2176.
  - Its proof, §4.5: search for "Proof of Proposition 4.1".
  - [BG25] Prop 4.1/4.2 in `P/source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`.
- **Definitions in the closure:**
  - `hatMap`, `hatMap'` (`Frozen/Quadrant/hatMap*.lean`), `ballOfSub`, `SideEdgesHalf`, `betaEdgesHalf`, `leftOutHalf`, `endId`;
  - `LocalMap` and its σ-algebra on `Option LocalMap` (needed for `IndepFun`), `BallClass`, `LocalMap.ball`;
  - `ballOfHalf`, `IsQuadrantLaw`, `shiftSeq`, `Weights.lawZ`.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - **Conjunct (a).** Is `IndepFun` of the two `Option LocalMap`-valued maps, for each `n : ℤ`, the paper's independence of
     (M̂_{n,∞}, λ_n) and M̂′_{n,∞}? Is the σ-algebra on `Option LocalMap` the intended one (the local topology's Borel
     σ-algebra)? Could independence hold trivially, for example because the σ-algebra is trivial or one map is a.s. constant?
   - **Roots and flags.** Are the roots and flags of `hatMap` and `hatMap'` those of the paper and of AUTO-13?
   - **Conjunct (d).** Is "same law as P̂_{(0,0)}" faithfully rendered as equality of the radius-`r` ball probabilities for
     every `r` and class `c`, for any `μ` with `IsQuadrantLaw W 0 μ`? Does this determine the law on `LocalMap`? It is a
     π-system of cylinder events; say whether it is enough.
   - **Conjuncts (b), (c).** The a.s.-defined conjuncts.
3. **Inhabitation.**
   - `IsQuadrantLaw W 0 μ` has a solution: the sealed `exists_unique_quadrantLaw`.
   - Conjunct (a) is non-trivial: both maps are a.s. `some` by (b) and (c), and their laws are not Dirac. Argue this briefly
     from (d) and the quadrant law.
4. **Seal.**
   - Confirm the only change from the baseline is the proof body.
   - Run `lake build`, `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.prop_4_1 BipolarBusemann.prop_4_1`
     and `python3 -I tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the provider and `Internal/Section4/Indep41*.lean`.
   - Skim the chain the provider uses:
     - `GeoMeasHreg.geo_functional`, `GeoMeasClass.geo_class`, `GeoMeasFut`;
     - `HatMeas*`;
     - `Prop41Law*` (`prop41_b/c/d`);
     - `Transport` (`Psi`, `coup_law`).
   - Confirm that the conditional helpers on that chain are discharged, not assumed:
     - `geo_functional_of_stage`, `ae_hreg_of_*`, `bh_hatMap_of_link`, `bh_hatMap'_of_stub`;
     - any `_of_` lemma.
     Trace `#print axioms` and read the final assembly lines.
   - Confirm that no DRAFT_SORRY anchor or provider is in the import closure.

Put transient checks in `P/.lake/probes/AU-P41/` and delete them afterwards. Run no full builds. Another worker writes
`Internal/Section4/Prop18Y*` and the `prop_1_8_exists_*`/`law_z` providers; ignore them.

## Output

Write `P/review/audits/AU-P41-prop41.md` with the skill's verdict lines:
- `DECLARATION_FIDELITY`;
- the five-bin table;
- inhabitation;
- `SEAL`;
- `AXIOMS`;
- `STATUS: PROVED | FAIL`.

Add any findings. Do not edit any other file, and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
