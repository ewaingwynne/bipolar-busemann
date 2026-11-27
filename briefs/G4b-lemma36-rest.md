# Brief G4b: Lemma 3.6 for the corrected `IsInfGeodesic`: sides_localise, q-most property, uniqueness, rightmost

## Situation

`briefs/G4-lemma36.md` is the full design; read it first. The G4 worker found frozen defect F7: the frozen
`IsInfGeodesic` measures the distance in the wrong quiver, so it is unsatisfiable (`review/approvals/M6-isinfgeodesic.md`,
`review/evidence/R6-lemma_3_6_false.lean`). An author ruling R6 has been requested. It will repair `IsInfGeodesic` to
measure the distance in `HalfPlane ζ`, which is exactly the committed internal `IsInfGeodesicHP`
(`Internal/Quadrant/InfGeodGlue.lean`).

**Do not touch anything frozen, and do not write the provider.** Prove Lemma 3.6 for the corrected reading entirely in
internal files.

Define, internally:

```
IsQMostGeodesicHP left X ζ x p :=
  IsInfGeodesicHP X ζ x p ∧ ∀ p', IsInfGeodesicHP X ζ x p' → ∀ i,
    p' i ∈ BetweenEdgesHalf ζ (range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)
```

This is the frozen `IsQMostGeodesic` text with `IsInfGeodesicHP` in place of `IsInfGeodesic`. Prove:

```
lemma_3_6_HP W μ hμ xdp left : ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesicHP left xdp ζ x p
```

After the re-freeze, the provider will be a one-line rewrite.

## Committed material

- **G4 partial** (commit 71191e8, `Internal/Quadrant/InfGeod{Bead,Dict,Frame,Glue}.lean`):
  - `path_vertices_lt`, `edge_lt_of_ends`, `dist_vid`;
  - `BeadMap`, `Frame`, `frame_prefix` (G3's composition);
  - `IsInfGeodesicHP`, `isInfGeodesicHP_of_beadGeod`, `exists_infGeodesicHP` (existence of the glued geodesic).
- **G3, G78c, G01, G2:** the same as in the G4 brief.

## Deliverables (the G4 worker's plan; check it)

1. **Step 4, `sides_localise`.** For `e < m+1`: `e ∈ BetweenEdgesHalf ζ (range p) (rightPathEdgesHalf ζ x) (!left)` iff
   its forward dart lies in G3's `BarrierRegion M (Lx ++ g) (Lx ++ R)`, for edges not in `Lx`.
   - `rightPathHalf` restricted to the bead is the finite `R` (`step_restrict`).
   - The face dictionary: `faceId_persist`, `faceSide_old`, `faceSide_new`. Old faces and new faces are never dual-adjacent.
   - The easy direction is closure inside the region (`leftFaces_disjoint_rightFaces`, the side colourings).
   - The hard direction is strip connectivity: apply `lconn_core_right` (`Internal/CutGlue/LConn*`) to the darts of
     region faces not reached from the seeds. Its boundary condition holds because the only boundary darts are `R`-darts.
   - The worker estimated about 800–1200 lines.
2. **Steps 5–7.**
   - Every infinite geodesic restricts to a finite geodesic through `c_J` (`ae_inf_path_visits_cut`, `path_of_half`).
   - Uniqueness follows by antisymmetry (`sym_sideDarts`, `sideDarts_inter`), using the easy direction of step 4.
   - `left = false` uses the G3 twins.
   - The worker estimated about 500–700 lines.
3. **`lemma_3_6_HP`.** Assemble via `ae_beadGood`.

## Before writing Lean

Check step 4 numerically on finite windows: compute the frozen `BetweenEdgesHalf` on a large stage and compare its
restriction to a bead with G3's finite region, for every vertex. Start from `tools/ref/sd_checks.py` and
`tools/ref/quadrant.py`, copied into `.lake/probes/g4b/`. Report the counts. If they disagree, stop and report the
counterexample.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Quadrant/InfGeod*.lean`. Do not edit the committed `InfGeod{Bead,Dict,Frame,Glue}`
  files; add new ones. Do not touch `Internal/Anchors/lemma_3_6.lean`.
- **Validation.**
  - `lake build` per module;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/g4b/`. Another worker writes `Infrastructure/Walk/Donsker/*` and
  `Internal/Walk/Donsker*`.
- **Disk.** It is shared; run `df -h ~` before builds, and stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when `lemma_3_6_HP` is proved, or after 4 hours, not earlier. Land pieces as you go.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- oracle counts;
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

