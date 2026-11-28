# Brief G6: Prop 3.7 assembly: tail triviality, the reverse-martingale limit, σ-algebra identification, provider of `prop_3_7` (packet G6; S37.7–S37.9)

## Goal

This is packet G6 of `review/plans/section34-design.md` (§4.2, S37.7–S37.9). Prove the frozen anchor `prop_3_7`
(`thm.prop_3_7.v3`, `BipolarBusemann/Frozen/Anchors/prop_3_7.lean`) in its provider:
- module `BipolarBusemann.Internal.Anchors.prop_3_7`;
- export `BipolarBusemann.Internal.prop_3_7`, with exactly the anchor's statement.

The frozen statement, for `μ` with `IsQuadrantLaw W 0 μ` and every `xdp` and `left`:
- (a) a.s. `qSideMap left xdp true ζ 0` and `qSideMap left xdp false ζ 0` are `some`;
- (b) `IndepFun (qSideMap left xdp true · 0) (qSideMap left xdp false · 0) μ`, on `Option LocalMap`.

## Committed material (read the signatures)

- **G5, G5b, G5c** (`Internal/Quadrant/Prop37*.lean`, 34 modules):
  - `qFilt`, `qFiltN` (null-completed, exactly antitone; `qFiltN_antitone`, `condExp_qFiltN`, `qFiltN_tendsto`);
  - `condIndep_sides`, `tendsto_measure_Ek`;
  - `product_formula_sides` and its `_R` twin, which leave `hAm`/`hBm` measurability to you;
  - `sideMapZ` (the finite sides `M^L_s`, `M^R_s`, AUTO-26), `ae_sideMapZ_eq`, `determined_left/right`;
  - `qGeod_restrict_past`;
  - `qT`, `qPast`, `qFut`, `qPhi`, `ae_qPhi_eq`.
- **RM** (`Infrastructure/Probability/ReverseMart*`): `tendsto_eLpNorm_condExp_iInf`,
  `tendsto_eLpNorm_condExp_sub_integral` (under triviality of `⨅ F`), `tendsto_integral_condExp_mul_condExp_mul_indicator`.
- **G2** (`Regen*`): `qCutTime`, `qZ` (the i.i.d. segments), `quad_iIndepFun`, `quad_iid_words`, `quad_Z_succ_mem`.
- **DLQG1 (allowed):** `DirectedDistances.Probability.IIDHewittSavage.iid_sequence_hs_zero_one`, the Hewitt–Savage 0-1
  law for i.i.d. sequences and events invariant under finite permutations.
- **Sealed:** `lemma_3_6` (via `qGeod`), `lemma_2_19_*`, `lemma_2_18`, `exists_unique_quadrantLaw`.
- **Frozen:** `qSideMap`, `ballOfSub`, `SideEdgesHalf`, the `LocalMap` σ-algebra `instMeasurableSpaceLocalMap`, and
  `Option LocalMap`.
- **Local limit:** the "EC pattern" from LL-D, eventually constant finite approximations, for measurability of ball-limit
  objects. Grep `Internal/LocalLimit/*` for `measurable_ballOf*` and `ballOfPlane` measurability lemmas.

## Deliverables

1. **Tail triviality (S37.7).** `⨅ k, qFiltN μ X k` is μ-trivial. Every event in it is (mod null) invariant under finite
   permutations of the i.i.d. segments `Z_j = qZ ζ j`. The walk is the concatenation of the segments, and `F_k` sees
   only the future after `T_{m_k}` and the additive totals `Ẑ(T_{m_k})` and XDP, which are symmetric functions of the
   first `m_k` segments. Apply `iid_sequence_hs_zero_one`. G5c estimated 150–300 lines.
2. **Measurability.** The events `{sideMapZ side q X s · ∈ S}` are measurable (the `hAm`/`hBm` of
   `product_formula_sides`). So are `qSideMap … · 0` into `Option LocalMap`.
3. **Finite-`s` independence.** `μ(M^L_s ∈ S ∩ M^R_s ∈ S') = μ(M^L_s ∈ S) μ(M^R_s ∈ S')`. Combine
   `product_formula_sides` with `C = univ`, the RM product corollary, triviality from 1, and `μ(E_k(s)) → 1`.
4. **`s → ∞` and σ-algebra identification (S37.8).**
   - (a): a.s. `qSideMap … ≠ none`. The ball limit exists, and the sides are locally finite rooted maps with no missing
     edges (G0).
   - Mod null, `σ(qSideMap side) = σ(M^side_s : s ∈ ℕ)`. Each ball of `qSideMap` is determined by `M^side_s` for large
     `s`. Conversely, `M^side_s` is a measurable function of `qSideMap`, or an a.e. version of one.
   - Then `IndepFun` follows from 3 by the π-λ theorem on the generating families.
5. **Rightmost (S37.9).** `left = false` uses the `_R` twins.
6. **Provider.** Replace the stub `Internal/Anchors/prop_3_7.lean`.

## Placement, validation and ownership

- **Placement.**
  - New files only: `Internal/Quadrant/Prop37{Tail,Meas,Fin,Ident,Main}*.lean`.
  - The provider stub `Internal/Anchors/prop_3_7.lean` is the only existing file you may edit.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.prop_3_7 W μ hμ xdp left` elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/g6/`. Another worker writes `Infrastructure/Walk/Cond/{Tight,Ident}*` and
  `Internal/Walk/{CondTight,CondIdent}*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land pieces in the order 1, 2, 3,
4, 5, 6.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the remaining gap.

## Hard rules (verbatim from `briefs/_hard_rules.md`)

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarBusemann/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarBusemann/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarBusemann/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check).

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.

