# Brief B5a: Prop 4.1 conjuncts (b), (c), (d): the law of M̂_{n,∞} and the a.s. existence of M̂ and M̂′ (S51.1, S51.6)

## Goal

The frozen anchor `prop_4_1` (`BipolarBusemann/Frozen/Anchors/prop_4_1.lean`) has four conjuncts. Conjunct (a),
`IndepFun` of `hatMap ∘ shiftSeq · n` and `hatMap′ ∘ shiftSeq · n`, needs GEO; another packet, planned by the design
spike D-PROP41, will prove it. **B5a proves (b), (c) and (d), for every `n : ℤ`, as named lemmas with exactly the
conjuncts' text.** Do not write the provider.

- (b) `∀ᵐ ξ ∂W.lawZ, (hatMap′ (shiftSeq ξ n)).isSome`
- (c) `∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x`
- (d) `∀ μ, IsQuadrantLaw W 0 μ → ∀ r c, W.lawZ {ξ | ∃ x, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} = μ {ζ | ∃ x, ballOfHalf ζ = some x ∧ x.ball r = c}`

Read `review/plans/section34-design.md` §5.2: rows S51.1 (stationarity reduction) and S51.6.

## Route

1. **n = 0.**
   - `lemma413_BR2_ae W` (BR2; `Internal/Section4/Lemma413BR2.lean`) gives a.s.
     `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))`.
   - `zl_br1_isQuadrantLaw W` (BR1; `Internal/Section4/ZhatLawMain.lean`) and the sealed `exists_unique_quadrantLaw`
     give `W.lawZ.map (Zhat ∘ shiftSeq · 0) = μ` for every quadrant law `μ`.
   - With `measurable_ballOfHalf` (`Internal/LocalLimit/MeasBall.lean`) and the AEMeasurability of `Zhat ∘ shiftSeq · 0`
     (`zl_aemeasurable_Zhat_shift`), that gives (d).
   - (c): `ballOfHalf ζ` is a.s. `some` under the quadrant law. Find this in the committed chain; candidates are
     `Internal/Quadrant/Prop37BallStab*` (`ballOfSub_spec`) and `Internal/LocalLimit/*`. If it is not there, prove it:
     under the quadrant law, the half-plane map is locally finite and its balls stabilise at cut stages, as in G6b's
     `ballOfSub_spec`.
2. **General n (S51.1).** `hatMap (shiftSeq ξ n)` is the same functional of `shiftSeq ξ n`. `W.lawZ` is invariant under
   the shift `ξ ↦ ξ(· + n)`; use `measurePreserving_shiftN` / `IIDShift` (`Infrastructure/Walk/IIDShift.lean`).
   `shiftSeq (ξ(· + n)) 0 = shiftSeq ξ n`. Transfer (c) and (d).
3. **(b) `hatMap′` is a.s. `some`.**
   - `hatMap′ ζ = (leftOutHalf ζ (endId ζ 0 false)).bind (ballOfSub ζ (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ))`.
   - Existence of the root: `leftOutHalf` at `λ_0^-` exists a.s. The tools are `lemma413_beta_ae` (`leftPathHalf … = some (bedge …)`,
     which gives existence of the first edge) and B2-pre `leftOutPlane_isSome`.
   - Existence of the ball limit: the restricted map is locally finite (finite degrees on `OscZ ∩ VertexExh`). Use the
     LL-D1 pattern (`Internal/LocalLimit/Meas*`) or the G6b `ballOfSub_spec` pattern.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/Prop41Law*.lean`, each at most 1500 lines.
- **Validation.**
  - `lake build` per module;
  - a probe in which each conjunct lemma `exact`s into a copy of the frozen conjunct;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b5a/`. Another worker (a design spike) writes only
  `review/plans/prop41-design.md`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when (b), (c) and (d) are proved for all `n`, or after 4 hours, not earlier.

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

