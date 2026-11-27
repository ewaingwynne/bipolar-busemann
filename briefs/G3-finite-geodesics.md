# Brief G3: finite leftmost and rightmost XDP geodesics from an arbitrary vertex of a bead chain (packet G3; S36.6, S36.7)

## Goal

This is packet G3 of `review/plans/section34-design.md`. Read §4.1 (steps S36.6 and S36.7, and notes (i)–(iii) below the
table), §9 F1 (the barrier repair, now frozen as ruling R5), §8.1 (packet table) and §10 risk 4. G3 is the planar core of
`lemma_3_6`. G4 (S36.8–S36.12, the infinite geodesic) will use it, and so will `prop_3_7` (G5).

The statements are for a **finite** bipolar map `M` (no missing edges) and an arbitrary vertex `x` of `M`.
- **(S36.6)** Among the XDP geodesics from `x` to the sink there is a unique one, `g(x)`, that is leftmost in the
  barrier sense of Definition 3.5: every other XDP geodesic from `x` lies in the region between `g(x)` and the
  rightmost directed path from `x`. Moreover `g(x)` is the greedy path, which at each vertex takes the leftmost
  out-edge that starts an XDP geodesic to the sink. The same holds for rightmost, with left and right exchanged.
- **(S36.7)** In the bead chain of the quadrant map, `g_J(x)` (computed in `B_J`) passes the cut vertex `c_j` for
  `j < J`, and its initial segment up to `c_j` is `g_j(x)`.

## The route (design note (i): the "extension trick")

Let `L_x` be the leftmost directed path in `M` from the source to `x` (iterate the leftmost in-edge backwards, or take
any directed path). Then consider:
- `P_L := L_x ++ (leftmost directed path from x to the sink)`;
- `P_R := L_x ++ (rightmost directed path from x to the sink)`.

Both are source-to-sink paths. Define `M_x⁺ := cutLeft (cutRight M P_L) P_R`: the part of `M` weakly right of `P_L` and
weakly left of `P_R`.

**Claim A.** `M_x⁺` is the descendant region of `x` with the forced prefix path `L_x` attached. It is bipolar, by CG5 for
both cuts.

**Claim B.** XDP geodesics from the source in `M_x⁺` are exactly `L_x ++ (XDP geodesics from x in M)`. Every directed path
from `x` in `M` stays between the leftmost and rightmost paths from `x`, hence inside `M_x⁺`.

**Claim C.** Hence CG6 `existsUnique_leftmostGeodesic` applied to `M_x⁺` gives the unique leftmost geodesic in `M_x⁺`.
`SideDarts M_x⁺ · false` is the region between the path and the barrier `P_R`. This is exactly the barrier side of
Definition 3.5.

**Claim D.** The greedy characterisation. CG6's construction (`LeftmostExists`, `nextRef`, `keyAux`) is already greedy
from the source. Show that it equals "leftmost good out-edge at each vertex".

Rightmost: mirror (`Internal/Mirror/*`, `Lemma219MirrorSide`, `Lemma219MirrorXDP`) or the symmetric argument.

For **S36.7**, the bead chain `B_j ⊂ B_J` is a restriction:
- `ksubDM_of_kiso` and `step_restrict` (`Internal/Quadrant/BeadRestrict*`);
- `ae_xdp_add_qCutTime` and `cut_property` (every path from `x ∈ V(B_j)` passes `c_j`).

A more-left geodesic to `c_j`, composed with the suffix, would be a more-left geodesic to `c_J`.

## Proved material (committed; read the signatures)

- **CutGlue** (`Internal/CutGlue/*`):
  - pieces: `cutLeft`, `cutRight`, `exists_cutLeft`, `cutLeft_spec`, `isBipolar_restrict`, `isOuter_cutLeft_iff`,
    `faceSucc_cutLeft_leftFace`;
  - sides: `SideSets` (`sideDarts_true_eq`, `sideDarts_false_eq`, `leftFaces_eq`, colouring);
  - geodesics: `LeftmostGeodesic`, `LeftmostExists` (`existsUnique_leftmostGeodesic`), `LeftmostLocal`, `LeftmostScan`,
    `LeftmostVertices`, `GeodesicPath`;
  - restriction: `Restrict*` (`restrictMap`, `exists_restriction`, `restriction_diso`);
  - isomorphisms: `IsoGeodesic`.
- **Mirror** (`Internal/Mirror/*`) and the CG12 mirror lemmas (`Lemma219Mirror*`).
- **Quadrant** (`Internal/Quadrant/*`): `bead_vertex_iff`, `cut_property`, `ae_xdp_add_cut`, `lemma_3_8_second`;
  `qCutTime`, `ae_xdp_add_qCutTime` (`Regen*`); `ksubDM_of_kiso`, `step_restrict`, `ksubDM_diso` (`BeadRestrict*`).
- **Frozen**: `Frozen/Geodesic/*` (`IsXDPGeodesic`, `IsLeftmostGeodesic`, `SideDarts`, `LeftFaces`, `FaceAdj`,
  `IsDartPathFromTo`) and `Frozen/Maps/*`.

## Deliverables (names indicative; rule 12)

1. **Extension.** Define `L_x`, `P_L`, `P_R` and `M_x⁺`. Prove claims A and B.
2. **Leftmost from `x`.** Claim C. Prove `existsUnique` of the barrier-leftmost XDP geodesic from `x`, stated in `M`
   itself: a path from `x`, an XDP geodesic to the sink, and every other such geodesic inside
   `SideDarts M_x⁺ (L_x ++ g) false`. Also give a characterisation of that region in `M` that does not mention `M_x⁺`:
   the faces right of `g` reachable without crossing `g ∪ (rightmost path from x)`. G4 will compare it with the frozen
   `BetweenFacesHalf`.
3. **Greedy.** Claim D.
4. **Rightmost.** The same for `left = false`.
5. **Consistency (S36.7)** for the bead chain of the quadrant map, as above.

## Before writing Lean

Run `python3 -I tools/ref/sd_checks.py Ap 7` and `B 6 300` (or similar; read the script's `__main__`). It checks the
barrier version (unique and equal to greedy) and consistency along cut vertices. Then port your exact definitions of
`M_x⁺` and the region of deliverable 2 into a copy under `.lake/probes/g3/`. Check them against the script's barrier
version on all maps up to 7 edges, and report the counts.

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Internal/Quadrant/FinGeod*.lean`, each at most 1500 lines, with
  module headers.
- **Imports.** Any committed module that is not a DRAFT_SORRY anchor or its provider may be imported.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 5 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/g3/`.

## Ownership

ONLY new files `Internal/Quadrant/FinGeod*.lean` and `.lake/probes/g3/`. Other workers are writing:
- `Internal/Quadrant/BeadFace*`, `Internal/Quadrant/BeadStage*` and `Internal/Anchors/lemma_3_14.lean`;
- `Internal/Boundary/*` and `Internal/Anchors/lemma_2_13_boundaries.lean`.

## Stop condition and report

Use the full budget: stop when 1–5 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3, 4, 5.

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

