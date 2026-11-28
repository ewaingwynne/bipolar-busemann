# Brief G4c: finish Lemma 3.6 for the corrected `IsInfGeodesic` (barrier link, path bridge, q-most property, uniqueness, assembly)

## Situation

Read `briefs/G4-lemma36.md` (design) and `briefs/G4b-lemma36-rest.md` (the internal target). The author has approved
ruling R6 (`review/approvals/M6-isinfgeodesic.md`). The orchestrator is re-freezing `IsInfGeodesic` so that its distance
is taken in `HalfPlane ζ`; it will then be literally the committed internal `IsInfGeodesicHP`
(`Internal/Quadrant/InfGeodGlue.lean`).

Your target is internal, exactly as in G4b. Define

```
IsQMostGeodesicHP left X ζ x p := IsInfGeodesicHP X ζ x p ∧ ∀ p', IsInfGeodesicHP X ζ x p' → ∀ i,
  p' i ∈ BetweenEdgesHalf ζ (range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)
```

and prove

```
lemma_3_6_HP W μ hμ xdp left : ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesicHP left xdp ζ x p
```

Do not edit frozen files or the provider stub; the orchestrator writes the one-line provider after the re-freeze.

## Committed material

- **G4 and G4b** (`Internal/Quadrant/InfGeod*`, 9 files; read all of them):
  - `IsInfGeodesicHP`, `exists_infGeodesicHP`, `Frame`, `frame_prefix`, `dist_vid`, `path_vertices_lt`;
  - `sides_localise`, `between_iff`, `region_iff`, `region_iff_left`, `strip_connected`, `strip_connected_left`;
  - `fid_none_iff`, `fid_eq_of_sameCycle`.
- **G3** (`FinGeod*`): `IsRightmostDirected`, `IsLeftmostDirected`, `BarrierRegion`, `exists_unique_barrierLeftmost`
  and its twins, `sym_sideDarts`, `beadRestrictLink`.
- **IN34** (`Internal/Boundary/SelR*`, `SelL*`): the `RQ` invariant (`RQ.step`, `rightOut_after_activation`) and `LQ`.
- **G78c/b** (`Bead*`): `faceId_persist`, `step_restrict`, `ksubDM_of_kiso`.
- **KMSW**: `leftNb_kiso`.

## Deliverables (the G4b worker's gap list; check it)

1. **Barrier link (about 600–900 lines).** The old part of `rightPathEdgesHalf ζ x` (for `left = true`) is the edge set of
   G3's `R`, which is `IsRightmostDirected`. For `left = false`, use `leftPathEdgesHalf` and `IsLeftmostDirected`. Three
   pieces:
   - **(a)** `rightOutHalf ζ v` at a bead vertex `v ≠ c_m` equals `(stageN ζ m).rightOut v`. `RQ.step` is the
     stability tool, but it needs `2e+1 ∉ outerCycle`; right-boundary out-edges need a separate argument, the stage
     restriction from `step_restrict`.
   - **(b)** The local rule `isRightOut`/`rightNb` agrees with `M.rot` (`leftNb_kiso`).
   - **(c)** G3's globally rightmost `R` follows the locally rightmost out-dart at each vertex. This is a new lemma about
     G3's `IsRightmostDirected`, its key-order characterisation.
2. **Path bridge (about 300 lines).** Turn an infinite path `p'` into a dart list in a bead, with matching `eid` and
   `IsDartPathFromTo` (`ae_inf_path_visits_cut`, `path_vertices_lt`). The old edges of `range p` are exactly those of the
   finite part, and edges after `c_m` are `≥ m+1`.
3. **Existence with the prefix property (about 80 lines).** Restate `exists_infGeodesicHP` with `p i = F.eids[i]` for
   every frame `F` at a cut `≥ m0+1`.
4. **Steps 5–7 and assembly (about 500–700 lines).**
   - The q-most property comes from `sides_localise`.
   - Uniqueness follows by antisymmetry (`sym_sideDarts`, `sideDarts_inter`, plus a lemma that two simple source–sink
     paths with `A1 ⊆ A2` are equal).
   - `left = false` uses the `c = true` mirror.
   - Assemble via `ae_beadGood`.

## Placement, validation and ownership

- **Placement.** New files only, `Internal/Quadrant/InfGeod*.lean`. Do not edit the nine committed ones. Probes go in
  `.lake/probes/g4c/`.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Concurrency.** Another worker writes `Infrastructure/Walk/Donsker/*`. The orchestrator is editing frozen files and the
  manifest during your run; do not touch them. Expect `IsInfGeodesic`'s manifest entry to change to `.v2`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when `lemma_3_6_HP` is proved, or after 4 hours, not earlier. Land pieces as you go.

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

