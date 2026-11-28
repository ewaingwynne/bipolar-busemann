# Brief B2b: finish Lemma 4.2 (Jordan fact, first claim, edge level, half-plane bridge)

## Situation

Read `briefs/B2-lemma42.md` and the committed `Internal/Section4/{Beta*,Lemma42*}.lean` (B2 partial, db63ac4).
`lemma42_second_of_jordan` proves the second claim of Lemma 4.2 assuming
`hJ : Disjoint (LeftFacesPlane ξ P') (RightFacesPlane ξ P')`, where `P' = β^L ∪ β_n` (as times).

## Deliverables (B2's gap list; check it)

1. **The Jordan fact `hJ`, about 1000–1500 lines.** A.s., for all `n`,
   `Disjoint (LeftFacesPlane ξ (β^L_n ∪ β_n)) (RightFacesPlane ξ (β^L_n ∪ β_n))`.
   - **Route.** Transfer to a finite stage map in which `β^L ∪ β_n` restricted to a window is a simple path, then reuse
     `CutGlue.leftFaces_disjoint_rightFaces` (`Internal/CutGlue/SideSets.lean`). That needs an `IsBipolar` map and an
     `IsSSPath`. The stage-to-`DirectedMapWithMissing` bridge is `kmap` / `kmapQ` (`Internal/KMSW/*`).
   - Alternatively, compare with how Lemma 2.13 gets the separation for `P_n = pathTimes`: `straddle_iff`,
     `time_dictionary`, `side_preservation`. A similar time-based argument may work if `β_n`'s edges are characterised
     by times. Choose the cheaper route and justify it.
2. **Lemma 4.2, first claim, about 500 lines beyond 1.** Every vertex of `M̂_{n,∞}` is reachable from `λ_n^-` inside
   `M̂_{n,∞}`. Ingredients:
   - (a) every vertex of `M̂` other than `λ_n^-` is `λ_m^-` for some `m`;
   - (b) `M̂ ∩ V(β^L) = {λ_n^-}`, an angle lemma using `ring_exists` and `FClosed`;
   - (c) `betaL_segment` / `betaL_succ` plus a concatenation step.
3. **Edge level, about 150 lines.** `t ∈ hatEdges ξ n ↔ n ≤ t ∧ Reach (λ_n^-) (tail λ_t)`. It needs a covering fact:
   every `t ≥ n` is in `hatEdges ∪ hatEdges'`.
4. **Half-plane bridge to the frozen objects, about 800–1200 lines.** Identify `hatEdges`, `hatEdges'` and `betaVSet`
   with the frozen `hatMap` / `hatMap'` / `betaEdgesHalf` edge-id sets for `shiftSeq ξ n`. Grep `Frozen/` for the exact
   definitions. The pieces:
   - `leftOutHalf` at the boundary vertex `λ_n^-`, which is not interior, so `selTime_embed` does not apply; argue
     directly from the stages;
   - `faceSideHalf` versus `faceSidePlane`;
   - the `SideEdgesHalf` closure versus `RightFacesPlane`.

   This also upgrades "leftmost in `M_{-∞,∞}` and lying in `M_{n,∞}`" to the frozen form.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/{Jordan,Lemma42,HatBridge}*.lean`. Do not edit committed files.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b2b/`; `.lake/probes/b2/` has B2's Python oracle. Another worker writes
  `Internal/Transport/{PartIso,Sel,MirrorBall}*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–4 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3, 4.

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

