# Interface for the last class-level and planar core of the chain to `lemma_4_7`: `hdet`, rigidity, B8b-rest, `hout`

Status: design only. The Lean text in the Appendix is the verbatim probe `.lake/probes/rigid/Interface.lean` (deleted afterwards): **0 errors, 20 `sorry` warnings**,
importing `Lemma45GlueFactor, SliceClassCond, CommonCut, CoalMainX, Lemma45SideMatch, Lemma45BallShift, MirrorClassRestrict, PartIsoBall, GeoMeasSameFirst, Thm17iLengths`.
Two `example`s at the end typecheck with no `sorry` of their own: `ae_sliceG_isSome` from `ae_sliceRestrData` (via `ae_sliceG_isSome_of_restrData`), and the lengths
from `ae_hout` (via `ae_sliceG_lengths_of_outer`). Items that were NOT probed are marked "prose". Names live in `BipolarBusemann.Interface`; real files go to `Internal/Section4/`
(`SliceStruct*`, `SliceRigid*`, `Lemma45Glue*`). Line counts are +-50%. The C3b-factor file `SliceFactorMain.lean` (untracked, read only) already gives
`slices_determined_of_rigid` with exactly the two rigidity statements `slice_eq_of_side_eq_right/left` as hypotheses.

## 0. Findings

1. **Equal classes give finite partial isomorphisms for free, infinite isomorphisms are not needed.** `LocalMap = {c : ℕ → BallClass // …}`, so equality of `ballOfSub ζ D X e` and
   `ballOfSub ζ' D' X' e'` (as `some c`) is equality of all radius-`r` classes, and `ballOfSub_some_spec` + `exists_partIso_of_ballCls_eq` (`PartIsoBall`) give, for each `r` and late
   stages `k, k'`, a `PartIso A A' r ι` between the `KSub` witnesses. `PartIso.unique` makes the isomorphisms of different radii agree on their keep sets, so the dart-id map `f` is
   canonical; no compactness (`TmData`, `exists_tm`, which are for whole-plane maps with time labels) is needed. `RestrPartIso` + `exists_restrPartIso_of_ballOfSub_eq` + `RestrPartIso.agree` (probed) is the whole toolkit (a). ~250 lines.
2. **Recommended level: ball/stage level (finite certificates), not an infinite isomorphism of sides.** An infinite isomorphism would need `IsQMostGeodesic`, `IsInfGeodesic`, `RightFacesHalf`
   (all defined in `M_{0,∞}` with `HalfPlane ζ` distances and face ids of stages) to be transported, i.e. an intrinsic infinite theory on the side map. With a finite certificate the transport is
   finite combinatorics (rotation, flags, greedy rule), and the infinite objects enter only through (NC), (SUF) and the finite model SFM, which are statements about one map. See §3.
3. **One planar core serves three targets.** `ae_slice_region_finite`, `SliceRestrData` (a)-(d), `hout` and the rigidity transport all follow from the "slice structure" package
   `{SFM, J1, V1, O1}` (§2): the region is the finite dual-BFS region between the two segments (SFM), has no face on both sides of one geodesic (J1), the two segments are
   vertex-disjoint before the coalescence (V1), and the boundary edge exists for `k ≥ 1` (O1). Design them as one worker's packet.
4. **`hdet` is a different kind of problem** (KMSW gluing of the finite old map `M_{0,τ}` to infinite pieces); it shares only the toolkit (a).
5. **Oracle (§5): the reconstruction of slices from the side map alone is true in finite windows** (0 failures in 57,650 slices, 1.7M vertices, after a window-artefact guard).

## 1. Toolkit (a)

Probed: `ballOfSub_some_spec`, `RestrPartIso`, `exists_restrPartIso_of_ballOfSub_eq`, `RestrPartIso.agree`, `SideNext` (the stable first return to `D`-darts, the rotation of the infinite side), `sideNext_restrict`
(first return to `D' ⊆ D` of the first return to `D` is the first return to `D'`; this makes the restriction of a side isomorphism to a finite sub-edge set automatic).
Reused, not new: `PartIso.ballCls_eq/unique/comp/mono`, `exists_partIso_of_ballCls_eq`, `PartIso.restrict` (`MirrorClassRestrict`: partial iso of whole stage maps ⇒ partial iso of `KSub` restrictions; the
hypotheses `hD`, `hX` there say that the edge sets correspond on the reach set; this is the template for the transport and the tool for the invariance of `sliceMap`), `ksub_ball_eq`, `Lemma45SideMatch`
(`StageMatch` between stages of two walks with a time change: `ballOfSub_eq_of_match_sub`; used for hdet's right-hand pieces), `ballCls_ksub_eq_of_sameStart`, `firstRet_stageN` (`GeoMeasSameFirst`).
Invariance statements needed by rigidity: `sliceMap` of a finite `D` is `MapWM.ofRel (… KSubDM (stage k) D ∅ o …)`; if `f` maps `D` onto `D'` and is a radius-`R` `RestrPartIso` for restrictions of two stages,
`PartIso.restrict` again (restriction to the finite `D`) gives the same `MapWM` class. `IsQMostGeodesic`, `qGeodFrom`, `coalescence?` are NOT transported (infinite objects): they are replaced by the finite
certificate of §3. Cost of the invariance lemma `sliceMap_congr_of_restrPartIso`: ~300 lines (prose).

## 2. Slice structure (b2 + b4): `ae_slice_region_finite`, `SliceRestrData`, `hout`

Probed statements: `ae_slice_region_eq_finRegion` (SFM), `ae_slice_region_finite`, `ae_sliceRestrData`, `sliceDSet_finite`, `ae_rightFaces_inter_leftFaces_empty` (J1), `ae_segments_vertex_disjoint` (V1),
`ae_boundary_edge` (O1), `HoutStmt` (verbatim binder of `ae_sliceG_lengths_of_outer`), `ae_hout`.

| sub-lemma | lines | uses | new |
|---|---|---|---|
| S0 stability of face ids: for a fixed face id the set of edges with `faceSideHalf = some f` is finite (a face is finite once recorded) and `faceIdOfDart (stage K)` is eventually constant | 200 | `faceSideHalf, evLim, faceIdOfDart`, `KState.faces` append-only (`geom-hreg-interface` §0) | new |
| SFM region = finite dual BFS at late stage (`⊇`: finite BFS region faces are right of `p` and left of `q`; `⊆`: a face in the intersection is joined to a seed without crossing, by the chain induction of `bdLeak_faces_image`) | 700-1100 | `BdLeakMain/BdLeakFin` (regions, bead frames, `regionFacesC_not_outer`), `InfGeodRegion/InfGeodBetween.between_iff`, `Prop37SideDet` | new (Jordan) |
| J1 `Right ∩ Left = ∅` for one q-most geodesic | 400 | the side colouring `bdLeak_outer_right` pattern of `Lemma45SeedPlanar.rightFace_not_left_boundary`; q-most ⇒ no face on both sides (a face on both sides gives a cycle through two edges of `p`, impossible in an acyclic map) | new |
| V1 vertex disjointness before coalescence | 250 | `ae_qgeod_merge`, minimality of `θ` in `ae_thetaX_spec`, `isInfGeodesic_head_injective` | new, short |
| O1 boundary edge, `k ≥ 1` | 200 | `xk`, `xEast`, `LR` boundary: `x_{k-1}→x_k` is the LR edge, face on its right is external (`faceSideHalf = none`) | new |
| O2 `ae_hout` outer darts of the restriction | 900 | SFM, J1, V1, O1, `KSubDM.rot` (first return), face = φ-orbit of the restricted rotation (`restrictCM`, `SliceClassPlanar`) | new, hardest of the group |
| `ae_slice_region_finite` | 100 | SFM + S0 (BFS region of finitely many seeds in a finite stage map) | assembly |
| `ae_sliceRestrData` (a) finite `sliceDSet`, (b) root `p 0 ∈ sliceDSet`, (c) missing edges outer, (d) connected | 600 | (a) `sliceDSet_finite` (S0 + finite region); (b) trivial (`θ.1 ≥ 1` or the root is on the region; if `θ.1 = 0` the root edge `p 0` lies on `q`'s side: needs a case); (c) missing edges are LL boundary edges, whose darts lie on the external face of `M_{0,∞}`, hence outer in the restriction (`MissingOuterS`, with `exists_restriction_missing`, `SliceClassRestr`); (d) the dual region is connected by construction and the segments touch it (connected via the union of segments and faces; `isPlanar_restrictCM`) | new |

**Reuse of `BdLeak*`, `Lemma45Seed*`.** For `k ≥ 1` the whole slice lies in the bead of `M̂_{τ_{k-1}}` containing the coalescence (`τ_{k-1}` is a cut time, `x_{k-1}, x_k` are in `M̂`); then SFM is
the statement `regionFacesC` of the bead frame (`BdLeakQuad`, `InfGeodRegion`) transported to `M_{0,∞}` by `faceSide_right_half0_to_hat` and the dictionary `BdLeakAe.ae_beadGood_hat_tau`. This is the cheap case (~60% of SFM).
For `k ≤ 0` the slice lies in `M_{0,τ_k} ∪ M̂`; `Prop37SideDet` (`DsetZ`, finite pieces `M̂^side_s`) controls the part in the quadrant and the finite stage `M_{0,τ_k}` the rest; here `Lemma45Seed*` ((P) planar,
(R) boundary: `ur_new_after`, `face_time_ge_eta`) do NOT apply (they are `k ≥ 0` statements about the right side). Plan: prove SFM directly in `M_{0,∞}` by the bead frames of the quadrant `M̂_{τ_{k'}}` for `k' ≤ k`
small enough that both `x_{k-1}, x_k` are in it (`common_cuts`: cut vertices `v m` with `FinSep`), i.e. do `k ≤ 0` with the common cut vertex `w` rather than with `τ_k` (`FinSep` gives finiteness of the set reachable
avoiding `w`; the region is inside the faces incident to it). **Recommend** using the common-cut route for all `k` (one proof), keeping bead frames only as the source of the Jordan fact.

## 3. Rigidity (b3): `slice_eq_of_side_eq_right/left`

Probed: `SliceGood` (the chain47 package plus two new clauses: non-crossing NC, `range q ⊆ SideEdgesHalf (range p) false` for `m ≤ j`, and its left analogue), `ae_sliceGood` (non-vacuity),
`sliceDSet_subset_side`, `SideRadius`, `exists_sideRadius`, `slice_eq_of_restrPartIso`, `slice_eq_of_side_eq_right/left`.

Route (finite certificate, 5 steps):
1. **NC** (new, 500-900): `P_j ⊆ closed right side of P_m`, `j ≥ m` (left side for `j ≤ m`). From the suffix property (`ae_qmost_suffix_half`, B8a) and non-crossing: if `P_j` meets `P_m` it merges and follows it; before, it is on the right (Jordan, same input as SFM).
   Caveat: `SideEdgesHalf` uses `LeftFacesHalf`, i.e. dual connectivity avoiding the external face; the oracle (§5) shows the closed side of `P_m` run to a window's north frontier misses `P_j` (window artefact; with the guard 0 failures), but the claim must be proved for the Lean side definition.
2. **Slice inside the side** (`sliceDSet_subset_side`, 150): from NC, faces right of `P_{k-1}` are right of `P_m`.
3. **Finite certificate** (`exists_sideRadius`, 400): the slice edge set lies in the radius-`r` reach set of the side restriction for some `r`; this is finiteness (S0 + SFM) plus connectivity of the side from the root (every side edge is at finite distance
   from `x_m`; the side is connected through its root: restrictions of connected maps along dual-connected face sets).
4. **Transport** (`slice_eq_of_restrPartIso`, 900-1300): take `R ≫ r` from step 3 for `ζ`; by §1 a radius-`R` `RestrPartIso f` between late restrictions. Show `f(sliceDSet ζ …) = sliceDSet ζ' …`: (i) `f` maps the first `θ^-`, `θ`
   edges of `P_{k-1}, P_k` onto those of `P'_{k'-1}, P'_{k'}`; this is the geodesic transport, done at a cut vertex `w` of the side (`common_cuts` for `ζ`, the transported `f(w)` is a side-cut of `ζ'`: the set reachable inside the side avoiding `f(w)` is finite
   and visible in the ball), because every infinite path of the side from `x'_j` passes `f(w)` (NC for `ζ'` puts `P'_j` in the side). Then `P_j[x_j→w]` is the greedy q-most geodesic to `w` of the finite restricted map (`FinGeodGreedy`, Quadrant), whose
   greedy rule is a statement about the rotation and flags only and so is transported by `f`; the same holds for `ζ'`, hence `f(P_j[→w]) = P'_{j'}[→w']` by uniqueness of the greedy geodesic. The distance exchange (a detour through the other side is replaced by the segment of `P_m` between its endpoints; `IsInfGeodesic` gives `dist = b-a+1` on subpaths) shows
   side distances equal `M_{0,∞}` distances, needed so that "geodesic in the side map" is the same as "geodesic in `M_{0,∞}`" (distance exchange, ~250 lines, oracle T1). (ii) the region: SFM on both sides, BFS commutes with `f`. (iii) `f(2 p 0) = 2 p' 0` and flags: from `RestrPartIso`.
   (iv) `sliceMap_congr_of_restrPartIso` (§1) concludes equal classes.
5. Left/right: `slice_eq_of_side_eq_left` is the mirror (`m - d`); share by `left`-symmetric statements with `Bool` flag (`SideEdgesHalf … true/false`) in all lemmas.

Identification of `x_j` for `j > m`: by flags and the external face: `x_{m+1}, …` are the successive vertices along the external face walk of the side from the root with an outgoing present edge (Lemma 4.3 pattern, `xEast`); this lives inside the radius-`R` ball for each fixed `d` (it is the `d+1`-st such vertex).
**Risks** in §6. **Mirror alternative rejected:** infinite `SideIso` (`SideNext` relation + bijection on reach sets): cost estimate 1200 lines for the isomorphism, 1500+ more for transporting `RightFacesHalf`, `IsQMostGeodesic` with its barrier clause (the barrier is the leftmost path of `M_{0,∞}`, not of the side, for `q = R`; the clause is implied for starts on the external face, which `x_j` are: an extra lemma). The certificate route needs none of this.

## 4. `hdet` (b1)

Probed: `BallEq`, `localMap_ext_of_ballEq`, `BallDet` (ball-level form with `R` depending on `r` and on the past list), `hdet_of_ballDet` (the hypothesis `hdet` of `lemma45_of_determined`, verbatim), `splice_firstRet_old`.

Reduction (done by `hdet_of_ballDet`, 150 lines): determination at each radius `r` by finite balls of radius `R(r, past)` of the pieces `A = qSide ẑ`, `C = hatMap'`. Reason for `R` depending on the list: the old map `M_{0,τ}` is a fixed finite map determined by `l` (`stageN ζ₀ τ` is literally equal for equal lists)
and attaches to the new map along the first `ℓ(l)` boundary vertices, all within distance `ℓ(l) + r` of the root.

Proof of `BallDet` (stage level, ~3500-4500 lines, Fable): at stage `τ + j` of `ζ₀`, the restriction of the map to `D = Old ∪ shift D'` has darts `Old ⊔ New`.
* **G1 splice** (`splice_firstRet_old`, ~700): first return of the stage rotation to `Old ∪ D'` from an old dart is either the next old dart or the first `D'`-dart of the new block inserted at that corner; the first return to `Old` is the rotation of `stageN ζ₀ τ`
  (`firstRet_stageN`), to the new darts the rotation of `stageN (shiftSeq ξ τ) j` (`EmbV.run`, `EmbV.rot_firstRet` in `PlaneRotMain`, `ballOfSub_shift`, `shift_isBall_pair`). New stuff: which corners receive new darts, from `EmbV`'s `S.UL = P ++ s.UL.map π`, `S.UR = s.UR.map π ++ Q`: new darts attach at the corners of `UL` of the old stage.
* **G2 attachment** (~900): the attachment corners are the first `ℓ(l)` vertices of the lower boundary of `M_{τ,∞}`; this boundary is an external-face walk of `C` (resp. of `A`) from its root. The ball of the glued map is the old map with at each corner the first-return block of the piece.
* **G3 `β`-gluing** (`k ≥ 0`, left side: `M̂'` and the left part of `M̂` along `β_τ`; ~1200): both are restrictions of `M_{τ,∞}`; the union over `β` is the restriction to `SideEdgesHalf (ι ∘ P̂) true` in `M_{τ,∞}` (flags: `β` missing in `C`, present in `A`; the overlap is identified by order along `β`). Uses `ae_ball_hat`, `ballOfSub_hat_canon`, `ballOfSub_shift`.
* **G4 assemble** the three clauses and finish with `PartIso.restrict`-style transport of the rotation: for equal pieces up to radius `R`, build `ι = id` on `Old` and the radius-`R` iso on the new pieces, check the `PartIso` conditions corner by corner (the rotation of the restriction to `D` at an attaching vertex is old darts, then the first-return block).
Statement-level status: `k ≤ 0` right side (clause 3) is `Old ∪ (right of P̂ in M̂)` (no `C`), clause 2 is `C ∪ (left of P̂ in M̂)` with no past: these are G3 and G1 respectively with one factor trivial.
Reuse: `Lemma45SideMatch` (`StageMatch` between stages of two *different* walks) is the right tool only for the final comparison of `M̂`-type pieces; `hdet` between two different `ξ, ξ'` cannot use it (the stages of `ξ, ξ'` are not matched, only the classes of the pieces are equal), so the PartIso-level induction is necessary.
**Cheaper alternatives examined and rejected:** (i) probabilistic determination (conditional independence): needs the determination anyway; (ii) infinite iso of pieces then abstract gluing: needs an abstract `Glue` of rotation systems with corner insertion; the stage-level splice is the same content with the planarity already in `KState`.

## 5. Oracle

`tools/ref/oracles/rigid_oracle.py` (reads `s171_oracle.py`, `kmsw.py`, `walksim.py`; `python3 -I tools/ref/oracles/rigid_oracle.py --walks 1500 --seed 11 --N 900 --K 5 --laws A,B,C,F`, about 2.5 minutes).
For each stable window `M_{0,N}`, kind in {LDP, SDP}, q in {L, R}, each `m` and each side, the side map = closed side of `P_m` (dual BFS from the faces on that side, not crossing `P_m`, not entering the external face) with the FIRST-RETURN rotation and flags.
Everything is recomputed inside the side map: distances to the sink (T1 = distance exchange), greedy q-most geodesics from `x_j` with the out-block rule of the side rotation (T2: `P_j` is in the side and equals the full geodesic), and the slice between `P_{k-1}, P_k` by dual BFS in the side map
with the side's external face (face of the root dart) (T3: same edge set and same `θ` as the slice computed in the full window).
Counts (guarded run, seed 11, N = 900): **57,650 `(m, side, j)` instances, T1 1,699,328 vertex comparisons, T2a 0 failures, T2b 0 failures, T3 57,650 slices (38,710 with interior faces; 28,825 left side, 28,825 right side) 0 failures**, 494 walks per (kind, q), 14,458 `(m,q)` skipped by the guard.
Without the guard (all `m`): 216,472 instances, 1,448 T2 failures (0.67%), T1 6,844,964 comparisons 0 failures, T3 215,024 slices 0 failures; N = 2000: 54,784 instances, 240 T2 failures (0.44%), T3 0 failures. Every failure examined (one in detail) has `P_m`, extended to the window sink, running along the window's north frontier
(`UL/UR` vertices), whose outer face pinches the side: a window artefact. The guard (skip `P_m` through a frontier vertex before the cut vertex `w*`) removes all failures. Not run: the `hout` outer-face count (the slice-level S17.1 oracle `s171_oracle.py`, 5772 instances, already checks it), `hdet` (no finite oracle for equality of infinite classes).

## 6. Risks

| statement | true? | provable in the estimate |
|---|---|---|
| T1 distance exchange, T2 `P_j ⊆` side, T3 slice from side alone | 95% (oracle, §5) | 70% |
| NC for the Lean `SideEdgesHalf` (dual connectivity avoiding the external face): a pinch of the external face could drop part of the geometric side | 90%; if false, the frozen side definition excludes pinched-off pieces and `SliceGood` clause NC fails (report to the orchestrator, do not weaken silently) | 55% |
| SFM, J1, V1, O1 | 97% | 55% (SFM), 75% (the rest) |
| `ae_hout` | 99% (S17.1 oracle) | 45% |
| `ae_sliceRestrData` (b), the case `θ.1 = 0` (`p 0` on `q`, single boundary edge slice, `k ≥ 1`) | 90% | 70%: root `p 0` need not be a segment edge when `θ.1 = 0`; then `p 0 ∈ sliceDSet` fails unless the boundary edge is counted: check the statement `p 0 ∈ sliceDSet` (hp0) at `θ = (1,0)` in the oracle before proving. `sliceDSet` includes edges of region faces and the segments `p[0,θ.1)`; for `θ.1 = 0` the set is `q`-segment + region and `p 0 = q`-side edge of `θ`? (flag for the worker: this may force `SliceRestrData` to take the root from `2·p 0` with `θ.1 ≥ 1`; the paper says `θ_k^- ≥ 1` for `k ≥ 1` single-edge slices `θ^- = 1, θ = 0`, so `θ.1 ≥ 1` holds; verify) |
| `BallDet` (three clauses) | 90% | 40% |
| `hdet_of_ballDet` | 99% | 90% |
| certificate transport `slice_eq_of_restrPartIso` | 85% | 40% |
| `ae_sliceGood` extra clauses NC, SUF | 90% | 55% |
| `SliceRestrData` (c) missing edges outer | 95% | 70% |

## 7. Assemblies (c)

* `lemma45`: `lemma45_of_determined W xdp left k hmeas hdet` with `hdet := hdet_of_ballDet … (ballDet) (hsome) (hsome')`; `hmeas` from `Prop37Main` a.e. measurability; `[StandardBorelSpace (Option LocalMap)]` still open (100 lines, local).
* `slices_determined`: `slices_determined_of_rigid X left (Good := SliceGood left X) hgeo (ae_sliceGood …) slice_eq_of_side_eq_right slice_eq_of_side_eq_left` (hypotheses read in `SliceFactorMain.lean`: `QGeodMeasAE` for `hgeo`, `hgood`, `hrigR`, `hrigL`; the binder of `hrigR/hrigL` is `Good ζ → Good ζ' → qSideMap … ζ m = qSideMap … ζ' m' → ∀ d, sliceG … = sliceG …`, which is exactly the probed statement with `SliceGood`).
* `ae_sliceG_isSome`: `ae_sliceG_isSome_of_restrData W X left (ae_sliceRestrData W X left)` (probed `example`).
* `hout`: `ae_sliceG_lengths_of_outer W X left (ae_sliceG_isSome …) (ae_hout W X left)` (probed `example`), then `thm_1_7_i_of_lemma47`, `thm_1_7_ii_of_lemma47`.

## 8. Recommended split (one Fable, one Sonnet at a time)

* **Worker S (Fable): "slice structure" packet**, one worker, in this order: S0, SFM (common-cut route), J1, V1, O1, then `ae_slice_region_finite`, `ae_sliceRestrData`, then `ae_hout`. Unlocks `ae_sliceG_isSome` and the `hout`-conditional theorems (`thm_1_7_i/ii`). ~3500-4500 lines. It is the hard Jordan core; Sonnet attempts would stall at SFM.
* **Worker R (Sonnet first, Fable on failure): rigidity**, after S delivers SFM and the NC clause (needs NC; NC itself is a Fable-sized item and goes to S as "S-late", ~700 lines). Toolkit (a) (`exists_restrPartIso_of_ballOfSub_eq`, `RestrPartIso.agree`, `sliceMap_congr_of_restrPartIso`) is Sonnet-safe and can start immediately (~550 lines): do it first, independent of S. Transport (step 4) is Fable.
* **Worker G (Fable, last or in parallel with R when the budget allows): `hdet`** (G1-G4); `hdet_of_ballDet` and `localMap_ext_of_ballEq` are Sonnet-safe (200 lines) and should go first.
Order of value: S (unlocks `thm_1_7`), toolkit (Sonnet), G and R later. With the two-agent cap: S (Fable) + toolkit/`hdet_of_ballDet` (Sonnet), then R (Fable) when S is done, then G.

## Appendix: the probe (verbatim)
```lean
import BipolarBusemann.Internal.Section4.Lemma45GlueFactor
import BipolarBusemann.Internal.Section4.SliceClassCond
import BipolarBusemann.Internal.Section4.CommonCut
import BipolarBusemann.Internal.Section4.CoalMainX
import BipolarBusemann.Internal.Section4.Lemma45SideMatch
import BipolarBusemann.Internal.Section4.Lemma45BallShift
import BipolarBusemann.Internal.Section4.MirrorClassRestrict
import BipolarBusemann.Internal.Transport.PartIsoBall
import BipolarBusemann.Internal.Section4.Thm17iLengths
import BipolarBusemann.Internal.Section4.GeoMeasSameFirst

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState

open DirectedDistances.PlanarMap (DirectedMapWithMissing)

namespace BipolarBusemann.Interface

/-! ## (a) Toolkit: finite stage-level partial isomorphisms from class equality -/

/-- radius-`r` ball of the restriction of a stage is the class `c.1 r` for all late stages -/
theorem ballOfSub_some_spec {ζ : ℕ → Step} {D X : Set ℕ} {e : ℕ} {c : LocalMap}
    (h : ballOfSub ζ D X e = some c) (r : ℕ) :
    ∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D X (2 * e) (c.1 r) := by sorry

/-- a radius-`r` partial isomorphism between two stage restrictions, read on dart ids `f` -/
def RestrPartIso (r : ℕ) (s s' : KState) (D X D' X' : Set ℕ) (ρ ρ' : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (N N' : ℕ) (A : RFMap N) (A' : RFMap N') (K : KSub s D X ρ A) (K' : KSub s' D' X' ρ' A')
    (ι : Fin N → Fin N'), PartIso A A' r ι ∧ ∀ x ∈ A.Keep r, (K'.e (ι x)).1 = f (K.e x).1

/-- equal classes give partial isomorphisms of every radius between late stage restrictions (no infinite iso) -/
theorem exists_restrPartIso_of_ballOfSub_eq {ζ ζ' : ℕ → Step} {D X D' X' : Set ℕ} {e e' : ℕ} {c : LocalMap}
    (h : ballOfSub ζ D X e = some c) (h' : ballOfSub ζ' D' X' e' = some c) (r : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ᶠ k' in Filter.atTop, ∃ f : ℕ → ℕ,
      RestrPartIso r (stageN ζ k) (stageN ζ' k') D X D' X' (2 * e) (2 * e') f ∧ f (2 * e) = 2 * e' := by sorry

/-- two such isomorphisms of radii `r ≤ R` for the same pair agree on the radius-`r` keep set
(`PartIso.unique` for the isomorphism; stated on dart ids, uniform in the stage). -/
theorem RestrPartIso.agree {r R : ℕ} (hr : r ≤ R) {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f g : ℕ → ℕ}
    (hf : RestrPartIso R s s' D X D' X' ρ ρ' f) (hg : RestrPartIso r s s' D X D' X' ρ ρ' g) :
    ∀ d, d < 2 * s.E.length → d / 2 ∈ D → (∃ N A, ∃ K : KSub s D X ρ (A : RFMap N), ∃ x ∈ A.Keep r, (K.e x).1 = d) →
      f d = g d := by sorry

/-- the stable first return of the stage rotation to the darts of `D` (the rotation of the infinite side map) -/
def SideNext (ζ : ℕ → Step) (D : Set ℕ) (d y : ℕ) : Prop :=
  ∀ᶠ k in Filter.atTop, ∃ m, 0 < m ∧ (stageN ζ k).rotIter? m d = some y ∧
    y < 2 * (stageN ζ k).E.length ∧ y / 2 ∈ D ∧
    ∀ j, 0 < j → j < m → ∀ z, (stageN ζ k).rotIter? j d = some z →
      ¬ (z < 2 * (stageN ζ k).E.length ∧ z / 2 ∈ D)

/-- restriction of the first return: the first return to `D' ⊆ D` of the first return to `D` -/
theorem sideNext_restrict {ζ : ℕ → Step} {D D' : Set ℕ} (h : D' ⊆ D) {d y : ℕ} (hd : d / 2 ∈ D')
    (hy : SideNext ζ D' d y) : ∃ n : ℕ, ∃ path : ℕ → ℕ, path 0 = d ∧ path n = y ∧
      (∀ i < n, SideNext ζ D (path i) (path (i + 1))) ∧ (∀ i, 0 < i → i < n → path i / 2 ∉ D') := by sorry

/-! ### hdet: ball-level determination and the reduction to it -/

/-- the radius-`R` classes of two optional local maps agree (vacuous if either is `none`) -/
def BallEq (R : ℕ) (a b : Option LocalMap) : Prop :=
  ∀ c c' : LocalMap, a = some c → b = some c' → c.1 R = c'.1 R

theorem localMap_ext_of_ballEq {a b : Option LocalMap} (ha : a.isSome) (hb : b.isSome)
    (h : ∀ R, BallEq R a b) : a = b := by sorry

/-- ball-level determination of the three glue clauses; `R` may depend on the radius and on the past list -/
def BallDet (W : Weights) (X : XDPKind) (left : Bool) : Prop :=
  ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧
    (∀ (r : ℕ) (l : List Step), ∃ R : ℕ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
      (0 ≤ k → 0 ≤ k' → pastOf ξ k = l → pastOf ξ' k' = l →
        BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq R (hatMap' (shiftSeq ξ (tauZ ξ k))) (hatMap' (shiftSeq ξ' (tauZ ξ' k'))) →
        BallEq r (qSideMap left X true (shiftSeq ξ 0) k) (qSideMap left X true (shiftSeq ξ' 0) k')) ∧
      (k ≤ 0 → k' ≤ 0 →
        BallEq R (hatMap' (shiftSeq ξ (tauZ ξ k))) (hatMap' (shiftSeq ξ' (tauZ ξ' k'))) →
        BallEq R (qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq r (qSideMap left X true (shiftSeq ξ 0) k) (qSideMap left X true (shiftSeq ξ' 0) k')) ∧
      (k ≤ 0 → k' ≤ 0 → pastOf ξ k = l → pastOf ξ' k' = l →
        BallEq R (qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0)
          (qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0) →
        BallEq r (qSideMap left X false (shiftSeq ξ 0) k) (qSideMap left X false (shiftSeq ξ' 0) k')))

/-- the reduction (about 120 lines): ball determination plus a.s. definedness gives the `hdet` hypothesis of
`lemma45_of_determined`, verbatim -/
theorem hdet_of_ballDet (W : Weights) (X : XDPKind) (left : Bool) (hB : BallDet W X left)
    (hsome : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ), (qSideMap left X side (shiftSeq ξ 0) k).isSome)
    (hsome' : ∀ᵐ ξ ∂W.lawZ, ∀ (side : Bool) (k : ℤ),
      (qSideMap left X side (Zhat (shiftSeq ξ (tauZ ξ k))) 0).isSome ∧ (hatMap' (shiftSeq ξ (tauZ ξ k))).isSome) :
    ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
        (0 ≤ k → 0 ≤ k' → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X false (shiftSeq ξ 0) k = qSideMap left X false (shiftSeq ξ' 0) k') := by sorry

/-- G1 (splice, new): at a stage `n + j` of `ζ₀ = shiftSeq ξ 0`, the darts that the first return from an old dart
visits before returning to an old dart are new darts forming a block; the stage `n + j` restricted to
`Old ∪ New'` is the old stage with, at each attaching corner, the first-return block of `New'`.
Stated as the exact consequence used: the first return of `stageN ζ₀ (n+j)` to `Old ∪ {darts of D'}` from an old
dart `d` is the first new `D'`-dart of its block, or the next old dart. -/
theorem splice_firstRet_old (ζ : ℕ → Step) (n j : ℕ) (D' : Set ℕ) {d : ℕ} (hd : d < 2 * (stageN ζ n).E.length) :
    ∃ m, 0 < m ∧ ∃ y, (stageN ζ (n + j)).rotIter? m d = some y ∧
      (y / 2 ∈ D' ∨ y < 2 * (stageN ζ n).E.length) ∧
      ∀ i, 0 < i → i < m → ∀ z, (stageN ζ (n + j)).rotIter? i d = some z →
        ¬ (z / 2 ∈ D' ∨ z < 2 * (stageN ζ n).E.length) := by sorry

/-! ## (b2) Slice finite model (shared by B8b-rest and rigidity) -/

/-- faces of the stage `s` reachable by dual adjacency across edges outside `block` from the seed faces,
never entering the external face (`faceIdOfDart = none`) -/
def finRegion (s : KState) (block : Set ℕ) (seeds : Set ℕ) : Set ℕ :=
  {f | ∃ f₀ ∈ seeds, Relation.ReflTransGen
    (fun x y => ∃ e, e ∉ block ∧ ((faceIdOfDart s (2 * e) = some x ∧ faceIdOfDart s (2 * e + 1) = some y) ∨
      (faceIdOfDart s (2 * e) = some y ∧ faceIdOfDart s (2 * e + 1) = some x))) f₀ f}

/-- the two finite segments of the slice -/
def segEdges (p q : ℕ → ℕ) (θ : ℕ × ℕ) : Set ℕ := {e | ∃ t < θ.1, p t = e} ∪ {e | ∃ t < θ.2, q t = e}

/-- seed faces: right faces of the `p`-segment, left faces of the `q`-segment, as ids of the stage `K` -/
def segSeeds (s : KState) (p q : ℕ → ℕ) (θ : ℕ × ℕ) : Set ℕ :=
  {f | (∃ t < θ.1, faceIdOfDart s (2 * p t + 1) = some f) ∨ (∃ t < θ.2, faceIdOfDart s (2 * q t) = some f)}

/-- **SFM (Jordan, new, 700-1100 lines).**  For two a.s. merging q-most geodesics the infinite region
`RightFacesHalf ∩ LeftFacesHalf` is the finite dual-BFS region between the two segments at every late stage, and
the face ids are stable.  This is the one deterministic planar lemma behind finiteness of the region, the
connected restriction (`SliceRestrData`) and the rigidity transport. -/
theorem ae_slice_region_eq_finRegion (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      ∃ K0 : ℕ, ∀ K, K0 ≤ K →
        (∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q),
          faceIdOfDart (stageN (shiftSeq ξ 0) K) 0 = faceIdOfDart (stageN (shiftSeq ξ 0) K0) 0) ∧
        RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q) =
          finRegion (stageN (shiftSeq ξ 0) K) (segEdges p q θ) (segSeeds (stageN (shiftSeq ξ 0) K) p q θ) := by sorry

theorem ae_slice_region_finite (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)).Finite := by sorry

/-- B8b-rest, the four facts of `SliceRestrData` -/
theorem ae_sliceRestrData (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      SliceRestrData (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) := by sorry

theorem sliceDSet_finite {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {R : Set ℕ} (hR : R.Finite)
    (hfin : ∀ f : ℕ, {e | faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}.Finite) :
    (sliceDSet ζ p q θ R).Finite := by sorry

/-- the closure `ae_slice_region_finite -> ae_sliceG_isSome` is `ae_sliceG_isSome_of_restrData` -/
example (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome :=
  ae_sliceG_isSome_of_restrData W X left (ae_sliceRestrData W X left)

/-! ## (b3) Rigidity -/

def SliceGood (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  (∀ k : ℤ, ∃ x p, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p ∧
      ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) ∧
    (∀ k : ℤ, (thetaX left X ζ k).isSome) ∧ (∀ k : ℤ, (sliceG left X ζ k).isSome) ∧
    (∀ k : ℤ, (qSideMap left X true ζ k).isSome ∧ (qSideMap left X false ζ k).isSome) ∧
    -- new clauses, each proved a.s.: non-crossing (NC) and the suffix property (SUF)
    (∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X ζ m = some p → qGeod left X ζ j = some q → m ≤ j →
      Set.range q ⊆ SideEdgesHalf ζ (Set.range p) false) ∧
    (∀ (m j : ℤ) (p q : ℕ → ℕ), qGeod left X ζ m = some p → qGeod left X ζ j = some q → j ≤ m →
      Set.range q ⊆ SideEdgesHalf ζ (Set.range p) true)

theorem ae_sliceGood (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood left X (shiftSeq ξ 0) := by sorry

/-- the slice edge set lies in the side of `P_m` (from NC and `ae_slice_region_eq_finRegion`) -/
theorem sliceDSet_subset_side {ζ : ℕ → Step} {p q pm : ℕ → ℕ} {θ : ℕ × ℕ}
    (hp : Set.range p ⊆ SideEdgesHalf ζ (Set.range pm) false) (hq : Set.range q ⊆ SideEdgesHalf ζ (Set.range pm) false) :
    sliceDSet ζ p q θ
        (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) ⊆
      SideEdgesHalf ζ (Set.range pm) false := by sorry

/-- finite certificate (new, about 600 lines): the slice and the q-most geodesics up to a cut vertex `w` of the
side are determined by a finite part of the side map -/
def SideRadius (ζ : ℕ → Step) (D X : Set ℕ) (e : ℕ) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (R : Set ℕ) (r : ℕ) : Prop :=
  ∃ (K : ℕ) (N : ℕ) (A : RFMap N) (Ks : KSub (stageN ζ K) D X (2 * e) A),
    (∀ e' ∈ sliceDSet ζ p q θ R, ∃ x ∈ A.Reach r, (Ks.e x).1 / 2 = e')

theorem exists_sideRadius {left : Bool} {X : XDPKind} {ζ : ℕ → Step} (h : SliceGood left X ζ) (m : ℤ) (d : ℕ)
    {pm p q : ℕ → ℕ} {θ : ℕ × ℕ} (hpm : qGeod left X ζ m = some pm)
    (hp : qGeod left X ζ (m + d) = some p) (hq : qGeod left X ζ (m + d + 1) = some q) (hθ : coalescence? p q = some θ) :
    ∃ r, SideRadius ζ (SideEdgesHalf ζ (Set.range pm) false) ∅ (pm 0) p q θ
      (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) r := by sorry

/-- transport (new, about 900 lines): a partial isomorphism of the sides of radius `r + c` maps the slice edge
set of `ζ` onto the slice edge set of `ζ'`, hence the slice classes are equal -/
theorem slice_eq_of_restrPartIso {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (h : SliceGood left X ζ)
    (h' : SliceGood left X ζ') {m m' : ℤ} (d : ℕ)
    (hs : qSideMap left X false ζ m = qSideMap left X false ζ' m') :
    sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d) := by sorry

theorem slice_eq_of_side_eq_right {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step}
    (h : SliceGood left X ζ) (h' : SliceGood left X ζ') {m m' : ℤ}
    (hs : qSideMap left X false ζ m = qSideMap left X false ζ' m') (d : ℕ) :
    sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d) := slice_eq_of_restrPartIso h h' d hs

theorem slice_eq_of_side_eq_left {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step}
    (h : SliceGood left X ζ) (h' : SliceGood left X ζ') {m m' : ℤ}
    (hs : qSideMap left X true ζ m = qSideMap left X true ζ' m') (d : ℕ) :
    sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d) := by sorry


/-! ## (b4) hout and the slice structure (shared planar core) -/

/-- J1 (Jordan, new): a q-most geodesic has no face on both its sides. -/
theorem ae_rightFaces_inter_leftFaces_empty (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X (shiftSeq ξ 0) k = some p →
      RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range p) = ∅ := by sorry

/-- V1 (new, from `ae_qgeod_merge` and the minimality of `θ` in `ae_thetaX_spec`): the segments before the
coalescence share no vertex except the coalescence vertex. -/
theorem ae_segments_vertex_disjoint (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ →
      (∀ s t, s < θ.1 → t < θ.2 → edgeEnd (shiftSeq ξ 0) (p s) false ≠ edgeEnd (shiftSeq ξ 0) (q t) false) ∧
      (∀ s t, s < θ.1 → t < θ.2 → edgeEnd (shiftSeq ξ 0) (p s) true = edgeEnd (shiftSeq ξ 0) (q t) true →
        s + 1 = θ.1 ∧ t + 1 = θ.2) := by sorry

/-- the hypothesis `hout` of `ae_sliceG_lengths_of_outer`, as a proposition (verbatim binder) -/
def HoutStmt (W : Weights) (X : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ bnd : Option ℕ, (bnd.isSome ↔ 1 ≤ k) ∧
        (∀ b ∈ bnd, IsActiveEdge (shiftSeq ξ 0) b ∧
          b ∈ sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) ∧
          ∀ t < θ.2, q t ≠ b) ∧
        ∀ᶠ k' in Filter.atTop, ∀ (N : ℕ) (M : DirectedMapWithMissing (Fin N))
          (K : KSubDM (stageN (shiftSeq ξ 0) k') (sliceDSet (shiftSeq ξ 0) p q θ
            (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)))
            ∅ (2 * p 0) M) (x : Fin N),
          (M.IsOuter x ∧ ¬ M.missing x) ↔ (K.e x).1 ∈ sliceOutDarts p q θ bnd

/-- O1 (new): the boundary edge for `k ≥ 1`: `x_{k-1} → x_k` is the unique edge with tail `x_{k-1}`, head `x_k`
and the external face of `M_{0,∞}` on its right; it is not an edge of `q`. -/
theorem ae_boundary_edge (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ), 1 ≤ k → ∃ b : ℕ, IsActiveEdge (shiftSeq ξ 0) b ∧
      edgeEnd (shiftSeq ξ 0) b false = xk (shiftSeq ξ 0) (k - 1) ∧ edgeEnd (shiftSeq ξ 0) b true = xk (shiftSeq ξ 0) k ∧
      faceSideHalf (shiftSeq ξ 0) b true = none := by sorry

/-- O2 (new, the outer-face walk, about 900 lines): at late stages the face of the restriction containing the dart
`2 p 0` has exactly the darts of `sliceOutDarts`; uses J1, V1, the finite model and the dart-level description of
`M.IsOuter` through `KSubDM.rot`. -/
theorem ae_hout (W : Weights) (X : XDPKind) (left : Bool) : HoutStmt W X left := by sorry

/-- closure: `hout` + definedness give the lengths -/
example (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left X (shiftSeq ξ 0) k = some θ ∧
      sliceG left X (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0) :=
  ae_sliceG_lengths_of_outer W X left
    (ae_sliceG_isSome_of_restrData W X left (ae_sliceRestrData W X left)) (ae_hout W X left)

end BipolarBusemann.Interface
```
