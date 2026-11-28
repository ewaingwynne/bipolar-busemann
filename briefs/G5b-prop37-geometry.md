# Brief G5b: Prop 3.7 geometry (F_k monotonicity, restriction of P̂ to the finite map, finite sides M^L_s, M^R_s and their determinacy)

## Situation

Read `briefs/G5-prop37-cond.md`, the design `review/plans/section34-design.md` §4.2, and the committed G5 files
`Internal/Quadrant/Prop37*.lean` (10 modules, commit a0e8d15). G5 proved the probabilistic core. The remaining gaps are
its items 1–3, listed below. **AUTO-26** (ERRATA): `M^L_s` and `M^R_s` follow [BG25] §4.3 literally. They are the
vertices of `M̂^L` joined by a directed path in `M̂^L` to the `s`-th vertex on the *left boundary* of `M̂^L`, and
likewise on the right. `E_k(s)` is (4.13).

## Deliverables (G5's gap list; check it)

1. **Monotonicity `F_K ≤ F_k` for `K > k`.**
   - **Walk part, about 200 lines:** `qT ζ K = qT ζ k + g(qFut ζ k, Ẑ(T_k), K)` and
     `qFut ζ K = θ_{T_K − T_k}(qFut ζ k)`, via `qT_eq_iff_max` and a shift lemma `qCut_add_iff`.
   - **XDP part, about 1000 lines; the main blocker:** `hfun xdp (qPast ζ K) = hfun xdp (qPast ζ k) + d(qFut ζ k)`.
     It needs three pieces:
     - `geodLen?` of the stage class equals `X.dist` in `HalfPlane ζ` (`InfGeodDict.dist_vid` plus the dart-path and
       geodesic dictionary);
     - `ae_xdp_add_cut` / `ae_xdp_add_qCutTime`;
     - a **shift-bead lemma**: the bead chain between `c_k` and `c_K` is `KIso` to the KMSW map of the shifted walk.
       Generalise `BeadStageLink` (`Internal/Quadrant/BeadStage*`, `ksubDM_of_kiso`, `step_restrict`, `faceId_persist`)
       from the first bead to a later segment, using the regeneration of G2 (`Regen*`).
2. **Restriction of `P̂` to `M̂(T_{m_k})`, about 600–900 lines.** For a.e. `ζ`, with `p = qGeod left xdp ζ 0`:
   - the first `h` edges of `p`, where `h = X.dist(0, c_{T_{m_k}})`, form the barrier-leftmost (or barrier-rightmost)
     geodesic of the finite map;
   - `h = geodLen? (clsAll (qPast ζ k))`.

   Tools: `barrierLeftmost_consistency`, `path_bridge`, `dist_vid`, `sides_localise`, `frame_prefix`
   (`Internal/Quadrant/{FinGeod,InfGeod}*`).
3. **Finite sides and determinacy, about 800 lines.**
   - Define `M^L_s` and `M^R_s` as in AUTO-26, as `Option LocalMap` through `ballOfSub` on the finite edge set, or as
     finite classes. Follow the form `prop_3_7`'s σ-algebra identification (G6) will need; read the frozen `qSideMap`.
   - Prove: on `E_k(s)`, `{M^L_s = a} = {the left-part class of M̂(T_{m_k}) ∈ SA_a}` a.s., and the same on the right.
     This uses `cut_property`, acyclicity and item 2.
   - These are the `hA`/`hB` hypotheses of `product_formula_of_determined`; discharge them for the real objects.
   - G5's enumeration supports the finite statement: 40,172 cases, 0 failures.

## Placement, validation and ownership

- **Placement.** New files only, `Internal/Quadrant/Prop37*.lean`. Do not edit the 10 committed ones.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/g5b/`. Another worker writes `Infrastructure/Walk/Cond/*` and
  `Internal/Walk/Comparison*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–3 are proved, or after 4 hours, not earlier. Land in the order 2, 3, 1 (walk part), 1
(XDP part).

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

