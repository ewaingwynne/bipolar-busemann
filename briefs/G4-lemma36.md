# Brief G4: Lemma 3.6, unique q-most infinite XDP geodesics in the quadrant map, provider of `lemma_3_6` (packet G4; S36.8–S36.12, plus S36.9)

## Goal

This is packet G4 of `review/plans/section34-design.md`. Read §4.1 (S36.8–S36.12 and S36.9, `sides_localise`), §9 F1 (the
barrier repair, frozen as ruling R5) and §8.1. Prove the frozen anchor `lemma_3_6`
(`BipolarBusemann/Frozen/Anchors/lemma_3_6.lean`, manifest `thm.lemma_3_6.v2`, the R5 successor) in its provider:
- module `BipolarBusemann.Internal.Anchors.lemma_3_6`;
- export `BipolarBusemann.Internal.lemma_3_6`, with exactly the anchor's statement.

The anchor statement is:

```
lemma_3_6 W μ (hμ : IsQuadrantLaw W 0 μ) xdp left : ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesic left xdp ζ x p
```

with the repaired frozen definition

```
IsQMostGeodesic left X ζ x p := IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i,
  p' i ∈ BetweenEdgesHalf ζ (range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)
```

## The route

Work on the a.s. event `BeadGood ζ` (`ae_beadGood`), with its infinitely many cut times `qCutTime ζ J`, and fix a vertex
`x`.

1. **`x` lies in a bead stage.** `x < (stageN ζ m).nv` for the stage `m = T_J − 1` at some cut time `T_J`, for `J`
   large. Use `bead_vertex_iff` (every vertex id is eventually created). Let `B_J` be the bipolar map of that stage, via
   `exists_marked_rep` or `KIso`.
2. **Finite geodesics.** `g_J(x)` is the barrier-leftmost XDP geodesic from `x` to `c_J` in `B_J` (G3:
   `exists_unique_barrierLeftmost`). Its prefixes are consistent: `g_{J'}(x)` restricted up to `c_J` is `g_J(x)`.
   - Use G3's `barrierLeftmost_consistency` with `beadRestrictLink`.
   - G3 left the final composition open, about 60 lines: G3 has no single theorem stating "the barrier-leftmost geodesic
     from x in `B_{m2}` is `ι(g_{m1}(x)) ++ k`". Write it here.
3. **Gluing (S36.8).** Define `p` by gluing the `g_J(x)` as `J → ∞`. Prove `IsInfGeodesic X ζ x p`. Every subpath is an
   XDP geodesic of `HalfPlane ζ`: it is a subpath of a geodesic of `B_J` for large `J`. XDP between vertices of `B_J` in
   `HalfPlane ζ` equals XDP in `B_J`, because a path leaving `B_J` passes `c_J` and cannot return (`cut_property`,
   acyclicity, `ae_xdp_add_cut`, `ae_inf_path_visits_cut`). G3's `FinGeodBeadVtx` (`vid`, `dartPath_cut`,
   `dartPath_closed`) is the dictionary between dart paths of `B_J` and `HalfPlane` paths.
4. **`sides_localise` (S36.9), the planar step.** Let `R_J` be the rightmost directed path from `x` in `B_J`. Show:
   - `rightPathHalf ζ · x` restricted to `B_J` is `R_J`. At a vertex of `B_J` other than `c_J`, all out-edges are in
     `B_J`, and the rotation is the restricted one: `step_restrict`, `ksubDM_of_kiso`.
   - The edges of `B_J` lying in `BetweenEdgesHalf ζ (range p) (rightPathEdgesHalf ζ x) false` are exactly the edges of
     G3's finite region `SideDarts B_J (Lx++g_J) false ∩ SideDarts B_J (Lx++R_J) true`, as edges.
   - Do this through the face-reachability form of the region: faces right of `g` reachable without crossing `g ∪ R`.
     G3 estimated this lemma at about 300 lines.
   - Translate between `faceSideHalf` and `B_J` faces with G78c's `faceId_persist`, `faceSide_old`, `faceSide_new`
     (`Internal/Quadrant/BeadFacePersist.lean`). They say that bead faces never change after the cut time, and that later
     faces use only new edges. So `BetweenFacesHalf` restricted to `B_J` is a finite statement about stage-`m` faces.
5. **Leftmost property (S36.10).** Every `IsInfGeodesic ζ x p'` passes every `c_J` for large `J`
   (`ae_inf_path_visits_cut`), so `p'|_{B_J}` is a finite geodesic from `x` to `c_J`. G3 puts it in the finite region,
   and step 4 puts it in `BetweenEdgesHalf`.
6. **Uniqueness (S36.11).** If `p₁` and `p₂` are both q-most, their restrictions to `B_J` are both barrier-leftmost.
   Every finite geodesic from `x` to `c_J` extends to an infinite one by `p₁`'s tail, then apply step 4 in the reverse
   direction. So they coincide by G3's uniqueness, for all `J`.
7. **Rightmost (S36.12).** The same with `left = false` (G3's `…Rightmost` twins, `leftPathEdgesHalf`).
8. **Provider.** Assemble for both `left` and every `xdp` (`X : XDPKind`).

## Proved material (committed; read the signatures)

- **G3** (`Internal/Quadrant/FinGeod*`):
  - `IsBarrierLeftmost`, `exists_unique_barrierLeftmost`, `…Rightmost`;
  - `isBarrierLeftmost_iff_greedy`;
  - `RestrictLink`, `beadRestrictLink`, `barrierLeftmost_consistency`;
  - `extMap_*`, `sym_sideDarts`, `FinGeodBeadVtx`.
- **G78c and G78b** (`Internal/Quadrant/Bead*`):
  - `faceId_persist`, `faceSide_old`, `faceSide_new`, `CutDecomp`, `FacesShape`, `sideEdges_eq_lt`;
  - `exists_marked_rep`;
  - `ksubDM_of_kiso`, `step_restrict`, `firstCutIdx_stage`.
- **G01 and G2**:
  - `bead_vertex_iff`, `cut_property`, `ae_cut_property`, `ae_xdp_add_cut`, `ae_inf_path_visits_cut`,
    `lemma_3_8_second`;
  - `qCutTime`, `ae_qCutTime_strictMono`, `ae_xdp_add_qCutTime`, `nv_le_endId_of_later`.
- **CutGlue**: `SideSets`, `LeftmostGeodesic`, `IsoGeodesic`.
- **Frozen**: `Frozen/Quadrant/{IsQMostGeodesic,IsInfGeodesic}` and
  `Frozen/Infinite/{BetweenEdgesHalf,BetweenFacesHalf,rightPathEdgesHalf,leftPathEdgesHalf,rightPathHalf,leftPathHalf,FaceAdjHalf,faceSideHalf}`.

## Before writing Lean

Check steps 4–6 numerically on finite windows:
- start from `tools/ref/sd_checks.py` check B (consistency) and `tools/ref/quadrant.py` (copy into `.lake/probes/g4/`);
- compute the frozen `BetweenEdgesHalf` on a large stage, and compare its restriction to `B_J` with the finite region for
  every vertex `x` of `B_J`;
- check that the glued greedy path is the unique q-most one.

Report the counts. If the frozen definition disagrees with the finite region, stop and report it: it would be a frozen
defect.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Quadrant/InfGeod*.lean`, each at most 1500 lines, with module headers.
  - The provider stub `Internal/Anchors/lemma_3_6.lean` is the ONLY existing file you may edit.
- **Imports.** Sealed anchors and their provider chains, plus any committed non-provider module, are allowed. Never
  import a DRAFT_SORRY anchor or its provider.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_3_6 W μ hμ xdp left` elaborates (check the binder
    names in the frozen file);
  - `#print axioms`;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 3.9 GB free. Run `df -h ~` before each `lake build`. If less than 2 GB is free, stop and
report; do not delete anything outside `.lake/probes/g4/`.

## Ownership

ONLY new files `Internal/Quadrant/InfGeod*.lean`, the stub `Internal/Anchors/lemma_3_6.lean`, and `.lake/probes/g4/`.
Another worker writes `Internal/Section4/Lemma43*`.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land in the order 1–3, 4, 5, 6, 7,
provider.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- the remaining gap with its precise statement.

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

