# Brief BH4: `bh_hatMap'` (the complementary map M̂′ as a plane sub-map)

## Goal

Prove

```lean
theorem bh_hatMap' (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
    hatMap' (shiftSeq ξ n) = planeSubBall ξ (hatEdges' ξ n) (hatMissing' ξ n) ((betaV ξ n 1).getD n)
```

This is the statement in `review/plans/prop41-design.md` §3.1. If the root or flag argument forces a different but equivalent
right-hand side, for example a different root time, use it and say exactly why. Do not add hypotheses.

- **Frozen left side.** `hatMap'` (`Frozen/Quadrant/hatMap_prime.lean`) is
  `ballOfSub ζ (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ) e0`, with `e0 = leftOutHalf ζ (endId ζ 0 false)`.
- **Plane right side.** `hatEdges'` and `hatMissing'` are in `Internal/Section4/BetaMain.lean`. `planeSubBall` is in
  `PlaneSubDef.lean`, and its a.s. existence is `planeSubBall_hatEdges'_exists` in `PlaneSubAE.lean`.
- **Consumers.** D2 (measurability of `hatMap'`), T3b (`planeSubBall_mirror`), GEOm and T6a (`prop_4_1`).

## What is already committed

The unprimed case is done, and it is your template:
- `PlaneRotHat.hatMap_eq_planeSubBall_of_link`;
- `PlaneRotAe.bh_hatMap_of_link`;
- `HLinkMain.bh_hatMap`, by `filter_upwards` with `hlink_ae`.

Reuse its engine, `PlaneRotBall.ballCls_ksub_eq_of_embV`. That is the rotation-level sub-map class comparison with no
interior hypothesis, which handles outer-cycle darts. It needs these items:

1. **Edge dictionary.** For `ζ = shiftSeq ξ n`, `SideEdgesHalf ζ (betaEdgesHalf ζ) true (lamId ζ k) ↔ n + k ∈ hatEdges' ξ n`
   for the edges of `M_{n,∞}`. The `β_n^L` edges have times `< n`; they are not edges of `M_{n,∞}` but boundary of the stage.
   See item 2.
2. **Flags.** The missing flags in the half-plane ball are `betaEdgesHalf ζ` (the β_n edges) together with the stage's own
   missing left-boundary edges. Their plane images must be exactly `hatMissing' ξ n = betaLSet ξ n ∪ betaVSet ξ n`. Sources:
   - `lemma_2_13_boundaries` (sealed; `ulTimes`/`betaL` lists);
   - `bh_beta_ae` (`PlaneDictAe`): `lamId ∈ betaEdgesHalf ↔ n+i ∈ betaVSet`;
   - `BetaMain`: `hatEdges'_basic`-type facts such as `hatMissing' ⊆ hatEdges'`.
3. **Root.** `leftOutHalf ζ (endId ζ 0 false)` corresponds to the plane edge `betaV ξ n 1`. See `PlaneDictBeta.leftOut_half_plane`.
4. **Ball comparison.** Instantiate `ballCls_ksub_eq_of_embV` with the primed sets, the flags and the root, as
   `PlaneRotHat` does for the unprimed case.

## Suggested route for item 1 (faces avoided, as HL did)

HL proved `hlink_ae`: `S1c ζ (lamId ζ k) ↔ n + k ∈ hatEdges ξ n`, via reachability, with no faces. For the primed side,
first try a **complement identity** on both sides:

- **Half-plane.** Every active edge of `M_{n,∞}` is in `SideEdgesHalf ζ B false` (weakly right of β_n) or in
  `SideEdgesHalf ζ B true` (weakly left), with overlap exactly β_n. Look for this in `Internal/Quadrant/Prop37Side*`
  (`Prop37SideDef`, `Prop37SideFace`, `Prop37SideDict`), `BeadFaceSet`, `Lemma413Side`, `BR2QPlane` and `Prop41LawPrime`.
- **Plane.** For `t ≥ n`: `t ∈ hatEdges' ξ n ∖ betaVSet ↔ t ∉ hatEdges ξ n`. Use `jordan_ae` (`JordanMain`), the
  `Sub213` structure, `lemma42_edges`, and B6a's `hat_no_past_out` (`ContainPlane`).

Then item 1 follows from `hlink_ae` plus the B3F identity `hatEdges_eq_S1c` / `betaEdgesHalf_eq` (Lemma 4.13 files), which
gives `SideEdgesHalf … false = S₁-created`.

If one complement identity is false as stated, find the correct form with a small check on the reference model
`tools/ref/` (the GEO-D oracle `tools/ref/oracles/geo_oracle.py` builds plane windows), and report it.

## Placement, validation and ownership

- **Placement.** New files only: `BipolarBusemann/Internal/Section4/HatPrime*.lean`.
- **Probes.** Go in `.lake/probes/bh4/`.
- **Concurrency.** Another worker writes `Internal/Section4/CommonCut*`. Do not touch it.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.
- **Quiver hazard (R6).** Write `XDPKind.dist (V := HalfPlane ζ)` and `fin? (V := …)`. A second quiver on `Vtx` must be a
  type synonym.

## Stop condition and report

Use the full budget: stop when `bh_hatMap'` is proved, or after 4 hours, not earlier. Land each finished piece as a building
file.

Report:
- files and signatures;
- any statement changes, with reasons;
- commands and outputs;
- axioms;
- the remaining gap.

## Hard rules (verbatim)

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

