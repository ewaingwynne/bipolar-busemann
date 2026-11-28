# Brief HL: the link `hlink` (S₁-created edges = plane hatEdges), by reachability; then `bh_hatMap`

## Goal

Prove a.s., for all `n` and `k`:

```lean
∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, ∀ k : ℕ, S1c (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) ↔ n + k ∈ hatEdges ξ n
```

Then derive `bh_hatMap : ∀ᵐ ξ ∂W.lawZ, ∀ n, hatMap (shiftSeq ξ n) = planeSubBall ξ (hatEdges ξ n) ∅ n` from the committed
`bh_hatMap_of_link` (`Internal/Section4/PlaneRotAe.lean`) by `filter_upwards`. BR2+ (`BR2Q*`) and BH3 are waiting on it.

## Why a reachability route

BH3 split `hlink` into a path part, which is proved (`bh_beta_ae`), and a face part: the half-plane `RightFacesHalf` versus
the plane `RightFacesPlane`, which is a Jordan-type connectivity fact. **Try instead to go through reachability, avoiding
faces.** Both sides of `hlink` characterise edges reachable from the root `λ_n^-`:

1. **Plane side (committed).** `lemma42_edges` (`Lemma42Edge.lean`): `t ∈ hatEdges ξ n ↔ n ≤ t ∧ ReflTransGen (PStep ξ) (λ_n^-) (λ_t^-)`.
2. **Half-plane side.** Show that `S1c ζ e` holds iff `e` is active and its tail is reachable from `λ_0^-` in `HalfPlane ζ`,
   where `ζ = shiftSeq ξ n`. Use:
   - BR2+ (`BR2QCanon`: `canon_lam_S1c`, `canon_surj`, `canon_endId_iff`; `BR2QEmb`: `hatQEmb`, `hatVtxQ_range`). The
     S₁-created edges are exactly the images of the quadrant map of `Zhat ζ`.
   - In the quadrant map every vertex is reachable from the source. Look for this in `Internal/Quadrant/Structure*`
     (`bead_vertex_iff`) or prove it from the beads (`qb_reach_cut`, `qb_lt_bead_iff` in `QBusCut`).
   - Conversely, an edge whose tail is reachable from `λ_0^-` in `M_{n,∞}` is `S1c`, because the S₁ quiver is
     out-closed. Look for this in B3F's `Lemma413Side` (`s1_fate`, `F1_rightFaces`) or BR2Q's `hatReach_outClosed`.
3. **Transfer reachability half ↔ plane.**
   - BH1: `HalfToPlaneAt`, `halfArrowEquiv`, `bh_endId`.
   - B6a: `ContainQEmb`, `contain_paths`, `hat_no_past_out`. Plane paths from `λ_n^-` use only edges `≥ n`, so they are
     half-plane paths.

If one step turns out to need the face connectivity after all, say exactly which, prove the face part (B) directly, and
report.

## Also, if time remains

The `bh_hatMap'` dictionary, as listed in BH3's report: `SideEdgesHalf … true` versus `hatEdges'`, the flags versus
`hatMissing'`, and the root. Then `bh_hatMap'`, using the committed engine `ballCls_ksub_eq_of_embV`.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/HLink*.lean`.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Probes.** Go in `.lake/probes/hl/`.
- **Concurrency.** Another worker writes `Internal/Section4/Geo*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when `hlink` and `bh_hatMap` are proved (and `bh_hatMap'` if possible), or after 4 hours, not
earlier.

Report:
- files and signatures;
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

