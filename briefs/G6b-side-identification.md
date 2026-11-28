# Brief G6b: Prop 3.7, identification of the infinite sides with their finite approximations (G1–G5), and the provider of `prop_3_7`

## Situation

Read `briefs/G6-prop37.md`, the committed `Internal/Quadrant/Prop37*.lean` (42 modules), and in particular
`Prop37Main.lean`. There, `prop_3_7_of_identification` derives the frozen conclusion from two hypotheses:
- `hsome`: both `qSideMap left xdp side ζ 0` are a.s. `some`;
- `hid`: for each side and each measurable `S ⊆ Option LocalMap`, `qSideMap⁻¹ S =ᵐ (sideSeq side …)⁻¹ T` for some
  measurable `T`.

Prove `hsome` and `hid`. Then write the provider `Internal/Anchors/prop_3_7.lean`, exporting
`BipolarBusemann.Internal.prop_3_7` with exactly the frozen statement.

## The G6 worker's plan (check it)

Notation: `p = qGeod left X ζ 0 = some p`, `D = SideEdgesHalf ζ (Set.range p) side`, `e0 = p 0`.

- **(G1) Exhaustion, about 300 lines.** `DsetZ ζ side p s` is monotone in `s`, and every active `e ∈ D` lies in some
  `DsetZ ζ side p s`. On a bead `m` the finite side is bipolar, so every dart reaches the sink; use `Prop37SideDict` and
  `anc_iff`.
- **(G2) Local finiteness, about 500–800 lines.** Each vertex has finitely many active `D`-edges, so a radius-`r` ball
  meets finitely many cut vertices. Use the local-limit properties of `M_{0,∞}` (the sealed `prop_2_11_limit_properties`
  chain, `Internal/LocalLimit/Props*`) and the cut structure (`cut_property`, `nv_le_endId_of_later`).
- **(G3) Ball stabilisation, the largest piece, 1500+ lines.** For large `K` and `s ≥ s₀(r, ζ)`, the radius-`r` ball of
  the stage-`K` restriction to `D` equals that of the restriction to `DsetZ … s`, and it is constant in `K`. This gives
  `isSome` of `ballOfSub` and the limit. It needs ball stability under restriction for `RFMapOn.ball`: stub balls keep the
  darts at vertices within distance `r`. Look first for committed pieces:
  - `Internal/LocalLimit/Ball*`: `ballCls_eq_of_embed`, `Reach_image`, `isBallAtSub_univ_iff`, `kRF_ksub`, `ksub_iso`;
  - `Internal/Quadrant/BeadRestrict*`, `Prop37SideKSub*`: `ksubDM_comp_val`.
- **(G4) Dictionary and rerooting, about 500 lines.**
  - `ballWM r : Option MapWM → Option BallClass` (forget to `RFMap`, well defined up to `DIso`), with
    `ballWM r (sideMapZ … s ζ) = ballCls (KSub … DsetZ …) r`.
  - Reroot from the boundary dart `markEdgeZ` to `2 * p 0`.
- **(G5) Measurability, about 300 lines.** A measurable `Λ : (ℕ → Option MapWM) → Option LocalMap`, by the cylinder
  pattern of `Phi.measurable_ball` (`Internal/Transport/Phi.lean`). This gives `hid`.

Simplify where you can. For example, if `qSideMap` can be shown to be a.e. a measurable function of `sideSeq` directly,
by a ball-by-ball eventual-constancy argument, G4's rerooting may collapse into it.

## Placement, validation and ownership

- **Placement.**
  - New files only: `Internal/Quadrant/Prop37{Exh,LocFin,BallStab,Dict,Lambda}*.lean`.
  - The provider stub `Internal/Anchors/prop_3_7.lean` is the only existing file you may edit.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.prop_3_7 W μ hμ xdp left` elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/g6b/`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land pieces as you go, in the order
G1, G2, G3, G4, G5, provider.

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

