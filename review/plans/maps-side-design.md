# Spike E: design of Lemmas 2.13 (boundaries, submap), 2.15 (merging) and 2.19 (cut-and-glue factorization)

Author: design worker SE. Status: design plus numeric oracles. **No Lean was written** (no Lean probe was needed; Lean facts were read from
`BipolarBusemann/{Frozen,Internal,Infrastructure}` and from `.lake/packages/DirectedDistances` and are marked "read"). Python probes
(`frozen_check.py`, `merge_check.py`, `merge2.py`, `strad.py`, `l219_big.py`) ran in `.lake/probes/se/` and were deleted afterwards; the two
new ones that carry evidence (`frozen_check.py`, `strad.py`) are reproduced in Appendix A/B. Conventions: `kmsw.py`/`geodesic.py` (darts `2e`
forward, `2e+1`; `phi` = `faceSucc` = next dart of the face on the left; `rot = sigma = alpha phi^-1`). Frozen anchors read:
`Frozen/Anchors/lemma_2_{13_boundaries,13_submap,14,15_right,15_left,19_leftmost,19_rightmost}.lean`.

## 0. Result in one screen

* **Nothing frozen is unprovable.** Every conjunct of the six anchors was checked against the carriers and against the oracle. Two
  observations (not defects): `hC : 0 < massMLR` in `lemma_2_19_*` is never used (the statement is trivially true when the law is the zero
  measure, §3.9); the frozen `LeftFaces`/`RightFaces` (outer face removed) differ in *definition* from the dart-closure used by DLQG1 and by
  `geodesic.py` (outer face split into two arcs); equality of the two is a lemma (`CG3`, L-conn), tested on every simple source-sink path of
  every map with `<= 7` edges (§2, N2) but not trivial to prove (risk 1).
* **Lemma 2.19 reduces to one bijection** `Phi : ML(l,h) x MR(h,r) ≃ M^h(l,r)` of *classes*, with `size`, `faceCount` and the part
  functions read off, and a short ENNReal argument (§3.9). The bijection is the whole cost: **≈ 15.4k Lean lines, 13 packets**
  (DLQG1's chain for triangulations is 26k lines: `PlanarPathCut*` 15.2k + `PlanarPathGlue*` 6.4k + `FiniteXDP*` 4.4k). The rightmost anchor
  follows from the leftmost one by the committed finite mirror (`Internal/Mirror/*`), ≈ 0.8k.
* **Lemmas 2.13 and 2.15-right are deterministic given the a.s. event `Osc ∩ VertexExh`** (LL-B3b, being written: oscillation (2.10) in
  `Infrastructure/Walk/Fluct/Oscillation*`, exhaustion `VertexExh` in `Internal/LocalLimit/Exhaust*`). They are list-level arguments on
  `KState` stages using the committed `Emb`/`Loc`/`selTime_*` layer: **≈ 9.9k lines for IN1-IN8 including 2.15**. A new *time dictionary* `jR(t) <= t < jL(t)` and the
  *straddling lemma* (`t ∈ path_n ⇔ jR(t) <= n < jL(t)`, §4.5, tested 14,850 edge/n pairs, 0 violations) turn `lemma_2_13_submap` into a
  short order argument.
* **Lemma 2.15-left is not deterministic** (leftmost paths *from* a vertex are not boundaries of any `m_{n,j}`; only a reflection moves
  right to left). It needs the planned coupling `Psi` (LL-T1..T4, `local-limit-design` §4.3, 6.2k + II-1/II-2). ≈ 1.5k extra lines on top.
* **Total ≈ 25k lines, 21 packets** (table in §6). Top risks: CG3 (L-conn), CG4/CG5/CG9 (first-return restriction and glue isomorphism bookkeeping),
  IN8 (dependence on the coupling), IN3/IN4 (selectors at boundary vertices).

## 1. What exists and is used (read)

* Frozen carriers: `Rep n l r = {M : DirectedMapWithMissing (Fin (2n)) // IsMnLR n l r M}`, `Mnlr = Quotient (isoSetoid)`, `MLR l r = Σ n, Mnlr n l r`,
  `MAll = Σ n l r, Mnlr n l r`, `weight`, `faceCount/faceType` (only on maps without missing edges), `IsBipolar` (`noMissing, planar,
  acyclic, unique source/sink, source_outer, sink_outer`), `DIso`, `IsRestriction M M' ι` (dart embedding `ι : Fin N' ↪ Fin N` commuting
  with `edgeInv`, `rot` of `M'` = first return of `M.rot` to `range ι`, `missing`, `tail` preserved; **the marked outer dart of `M'` is not
  constrained**), `SideDarts M P left`, `LeftFaces/RightFaces` (non-outer faces reachable by `FaceAdj M P`, which crosses only edges with
  neither dart in `P`), `IsXDPGeodesic`, `IsLeftmostGeodesic` (`∀ Q geodesic, ∀ d ∈ Q, d ∈ SideDarts M P false`), `IsLeftPart X M x`,
  `IsRightPart`, `leftPart?/rightPart?/geodLen?` (`∃!`-choice, `none` otherwise), `Weights.lawMLR/massMLR` (`lawMLR = massMLR⁻¹ • Σ_m w(m)•dirac m`,
  `w m = c^{m.1} * weight m.2`, discrete σ-algebra). Plane carriers: `stage`, `stageN`, `shiftSeq`, `lamId`, `edgeTime`, `planeEdgeTime`,
  `ulTimes/urTimes/lrTimes`, `evLim/evLimBot/planeLim`, `rightOutPlane/leftOutPlane/leftInPlane`, `rightPathPlane/leftPathPlane/leftInPathPlane`,
  `betaL/betaR`, `faceSidePlane/faceLeftOf/faceRightOf`, `FaceAdjPlane`, `LeftFacesPlane/RightFacesPlane`, `pathTimes`.
* Proved (committed): `Internal/KMSW/*` (`Good`, `Inv`, `lemma_2_7_{lengths_list,mono,sources,sinks}`, `lemma_2_8`, `QPaths`, `Q*`, `Peel*`,
  `thm_2_5`, `cor_2_6`, `lemma_2_18`); `Internal/Maps/FaceShape*` (`face_shape`, `vertex_shape`, `outer_shape`, `rep_outer_shape`);
  `Internal/Infinite/*` (`Emb`: `UL` of the smaller stage is a *suffix*, `UR` a *prefix* of the bigger one, `faces` the last faces;
  `Emb.run`, `glue_mono`, `selTime_mono` (M1), `selTime_embed` (M2), `planeLim_eq_of_interior`, `leftOutPlane_eq_of_interior`,
  `rightOutPlane_eq_of_interior`, `lamId_inj`, `edgeTime_*`, `IntV`); `Internal/Mirror/*` (`mirrorClassEquiv`, `mirrorMLR`, `weight_mirrorClass`,
  `massMLR_dual`, `lawMLR_dual`, `leftLen_mirror`, `rightLen_mirror`, `isBipolar_mirror`, `mirror_isOuter_iff`, `faceType_mirror`, `faceCount_mirror`).
* Planned elsewhere, treated as available: Lemma 2.14 (LL-C3, a law identity on `LocalMap`); **LL-B3b** (running): oscillation
  `∀ᵐ ξ ∂W.lawZ, inf L(n) = inf L(-n) = inf R(n) = inf R(-n) = -∞` and `VertexExh ξ := ∀ t σ, ∃ a₀ k₀, a₀ ≤ t ≤ a₀+k₀ ∧ IntV (stage ξ a₀ k₀) (endId … t σ)`.
  Everything below says `Osc` for the oscillation event and `Exh` for `VertexExh`.
* DLQG1 (pattern; closure measured with `clos.py`): `PlanarFaceCycleSpace` (**2 modules / 1350 lines**, generic `CombinatorialMap`: `planar_cycle_eq_faceBoundary`,
  `faceBoundary_eq_iff`), `PlanarPathCutData` (7 / 2075), `PlanarPathCutSeparation` (22 / 10.5k: `pathCut_exists_side_coloring`, `pathCut_offSeam_disjoint`),
  `PlanarPathGlue` (7 / 2251: `glueIdentify`, `glueCombinatorialMap`, `glueDirectedMap`), `PlanarPathCutGlueIso` (`glueRep_cutRep_iso`),
  `PlanarPathCutLeftmostBridge` (`isLexLeftmost_iff_geometricLeftmost`, `existsUnique_geometricLeftmostXDPGeodesic`), `GeneralEndpointGeodesic` (10 / 1916,
  already allowed). Only `GeneralBipolarBoundary.BipolarTriangulationWithBoundaryBase` carries the `innerFacesDegreeThree` field (used in 4+2+2+2+2+1+1 places
  of the cut/glue files); the cut/glue arguments themselves never use it. **None of them can be imported for general faces** (the structure forces degree 3);
  they are templates, and `PlanarFaceCycleSpace` is importable as is (Q-1).

## 2. Numeric checks (all run; exact counts)

Commands: `cd ~/bipolar-busemann; python3 -I tools/ref/geodesic.py selftest` (1.7 s), `python3 -I .lake/probes/se/{l219_big,frozen_check,merge_check,merge2,strad}.py`.

| id | claim | what was run | outcome |
|---|---|---|---|
| N1 | Lemma 2.19 oracle (region def == greedy rule; pieces in `ML(l,h)`,`MR(h,r)`; `glue(cut)=id`; `Phi` bijection; (2.19),(2.20); (2.21) exact weights) | `geodesic.lemma219_check`, **N = 8**, LDP/SDP x left/right, 3 random Ω | **PASS**, each of the four runs: 13,373 maps, 13,373 pairs glued (= bijection onto `M^h(l,r)`), 40,119 weight identities; 105 (LDP) / 70 (SDP) classes `(l,r,h)`. The shipped selftest (N = 6, 545 maps x 4) also passes. |
| N2 | **the frozen literal definitions** (dart level, `frozen_check.py`, Appendix A): `FaceAdj`, `LeftFaces`, `RightFaces`, `SideDarts`, `IsXDPGeodesic`, `IsLeftmostGeodesic`/`IsRightmostGeodesic` (literal `∀ Q, ∀ d ∈ Q, d ∈ SideDarts`), `IsRestriction` with first-return `rot`, the marked outer face, `leftLen/rightLen`, `faceType/faceCount` | all maps `<= 7` edges (2,619 maps) | **PASS.** (a) exactly one `P` satisfies the literal leftmost (resp. rightmost) definition and it equals the greedy rule: 10,476 (kind x side x map); (b) for **every** simple source-sink path (11,333 paths, not only geodesics): `LeftFaces ∩ RightFaces = ∅`, `LeftFaces ∪ RightFaces` = all non-outer faces, and they equal the node-BFS regions of `geodesic.py` that pass through the two outer arcs (so the frozen outer-face-excluded closure equals the DLQG1 arc closure: **L-conn holds**); (c) the first-return restriction to `SideDarts P true/false` is isomorphic (canonical code incl. outer face) to the `cut` pieces, is bipolar, has boundary lengths `(l,h)` / `(h,r)` by the frozen `leftLen/rightLen`, `S_L ∩ S_R` = the `2h` seam darts, `S_L ∪ S_R` = all darts, `|S_L|/2+|S_R|/2-h = n` ((2.19)), and the multisets of frozen `faceType` of non-outer faces add up ((2.20)): 10,476 each. |
| N3 | Lemma 2.15 finite shadow: `LR(m_{i,T})`, `LR(m_{j,T})` share a list suffix; their time sets differ by a finite set independent of `T` | triangulation weights, T = 300 (60 windows); T = 300 vs 900 (40 windows) | common suffix in 50/60 windows at T = 300 (the other 10 merge beyond the window: merging times have heavy tails, so no bound uniform in `T` exists, only "eventually"); symmetric difference below time 150 identical for T = 300 and 900 in **40/40** windows. Matches the design of §5 (finite difference + order argument, not a uniform bound). |
| N4 | time dictionary and straddling (§4.5) on finite windows `m_{-T,T}`, `40 <= T <= 70` | `strad.py` (Appendix B), 200 walks, 3 values of `n` each, edges with time in `[-12,12]` | 15,000 (edge,n) pairs; for the 14,850 with both a left and a right face: `jR(t) <= t < jL(t)` always; `(jR <= n < jL) ⇔ t ∈ UL(m_{-T,n}) ∪ LR(m_{n,T})` in all cases (2,723 straddling instances); **0 violations**. |
| N5 | (2.11) four claims, embedding `psi` well defined, rightmost out of `λ_n^+` equals `LR(m_{n,T})` after `λ_n` | shipped selftest S2-d | PASS (300 + 300 random windows; 487 + 463 edges compared). |

Not tested: maps with `>= 9` edges for Lemma 2.19 (N1 stops at 8, the cone tables); anything on infinite maps beyond finite windows; the leftmost
paths *from* a vertex merging (N3 is for `LR`, the rightmost side only: the left case is a reflection statement and is not a finite-stage identity).

## 3. Lemma 2.19 (`lemma_2_19_leftmost`, `lemma_2_19_rightmost`)

### 3.1 The frozen objects, read precisely

For `c : Mnlr n l r` and `X : XDPKind`: `geodLen? X c = some h` iff all XDP geodesics of all representatives have the same length `h`;
`leftPart? X c = some x` iff exactly one `x : MAll` admits a representative `M` of `c` with `IsLeftPart X M x`: a leftmost geodesic `P`, a
dart set `S_L := range ι = SideDarts M P true`, a restriction `M'` of `M` to `S_L` (first return of `rot`) with marked outer face = the face of `M'`
containing `edgeInv d` for the `d ∈ P` (all in one face), and `M' ≅ rep(x)` (`DIso`). `rightPart?` uses `S_R = SideDarts M P false` with the outer
face containing the darts `d ∈ P` themselves. **Pieces are literally restrictions**, so `M^L` is *not* "cut then relabelled": the rotation of `M^L` at a
vertex is the cyclic order of `M` restricted to `S_L`. Facts verified by N2: the restriction exists for any `edgeInv`-closed `S` (first return is a
bijection on `S`), the faces of `M'` are the faces of `M` contained in `S` plus one new face (the new outer face), and that face is the cycle
`UL darts (forward) ++ reversed P` for `M^L` and `P ++ LR darts reversed` for `M^R`.

Dart-level model used below: `D = Fin N`, `fwd d := M.tail d`, `α := edgeInv`, `φ := faceSucc = rot⁻¹ ∘ α`, `P : List D` forward darts,
`seam(P) := P ∪ α(P)`, `U := ulDarts` (forward outer darts), `Lr := lrDarts` (backward outer darts).

### 3.2 Mathematical statement of the core (what must be proved)

For `(l, r ≥ 1)`, `h ≥ 1`, define class sets (all inside `Mnlr`, finite):
* `ML l h := {a : Σ n, Mnlr n l h | the right boundary of a is its unique XDP geodesic}`,
* `MR h r := {b : Σ n, Mnlr n h r | the left boundary of b is an XDP geodesic}`,
* `Mh l r h := {m : MLR l r | geodLen? X m.2 = some h}`.

**(BIJ)** There is `Phi : ML l h × MR h r ≃ Mh l r h` with, for `m = Phi (a,b)`:
(i) `size m = size a + size b - h`; (ii) `∀ p q, faceCount m p q = faceCount a p q + faceCount b p q`, hence `weight W.ω m = weight a * weight b`;
(iii) `leftPart? X m.2 = some ⟨a⟩`, `rightPart? X m.2 = some ⟨b⟩`, `geodLen? X m.2 = some h`.
In particular `leftPart? X`, `rightPart? X`, `geodLen? X` are `some` on **every** `m : MLR l r` (so the a.s. conjunct holds without any measure).
Everything else is §3.9.

### 3.3 Step list (graph nodes in brackets; status: P = proved, A = planned elsewhere, N = new)

| step | Lean-like statement | source node | status |
|---|---|---|---|
| S1 | `isXDPGeodesic_exists (hB : IsBipolar M) : ∃ P, IsXDPGeodesic M X P`; `xdp_dist_eq (hP : IsXDPGeodesic M X P) (hQ : IsXDPGeodesic M X Q) : P.length = Q.length`; for LDP/SDP the dist is a natural number `h` | `def:2.16#unique-extreme` (first half) | N (pattern: DLQG1 `exists_isXDPGeodesicBase`, `GeneralEndpointGeodesic` is already allowed) |
| S2 | **prefix property** `geodesic_prefix (hP : IsXDPGeodesic M X P) (i) : X.dist s (vertex i) = i ∧ X.dist (vertex i) t = h - i` (and a path from `s` to a vertex `v` with `X.dist s v = |path|` extends to a geodesic) | `lem:2.19#geodesic-prefix` | N (pattern: `PlanarPathCutLeftmostRegion.xdpGeodesic_prefix_suffix_distanceNat`) |
| S3 | **planar separation**: `∃ side : D → Bool, (∀ d ∈ P ∪ U, side d) ∧ (∀ d ∈ α P ∪ Lr, ¬ side d) ∧ (∀ d, ¬ IsOuter d → side (φ d) = side d) ∧ (∀ d ∉ seam P, side (α d) = side d)` for `IsBipolar M`, `P` a simple source-sink dart path | `lem:2.19#cut-pieces-in-classes` | N (template `pathCut_exists_side_coloring`; needs `planar_cycle_eq_faceBoundary`, Q-1) |
| S4 | **cover**: `∀ d, d ∈ Lset P ∨ d ∈ Rset P`, where `Lset` (resp. `Rset`) is the `ReflTransGen` closure of `U ∪ P` (resp. `Lr ∪ α P`) under `φ` on inner darts, `φ` inside the arc, and `α` off the seam | same | N (template `pathCut_darts_cover`, 130 lines, uses only connectedness of the map) |
| S5 | **L-conn** (frozen = arc closure): for every simple source-sink path `P`: `LeftFaces M P = {faceOf d | d ∈ Lset P, ¬IsOuter d}` and `RightFaces M P = …Rset…`; hence `SideDarts M P true = Lset P ∪ α(Lset P)`, `S_L ∪ S_R = univ`, `S_L ∩ S_R = seam P`, no face in both (`pathCut_offSeam_disjoint`) | `lem:2.19#cut-pieces-in-classes` | N, **risk 1** (§3.4) |
| S6 | `exists_restriction (S : Set D) (hS : α-closed) : ∃ N' (M' : DirectedMapWithMissing (Fin N')) (ι), IsRestriction M M' ι ∧ range ι = S`, and uniqueness: two restrictions with the same range and the same marked face are `DIso` | `lem:2.19#classes`, `lem:2.19#parts-defined` | N (first return on a finite permutation; pattern `PermutationSplice` is allowed) |
| S7 | **faces of the restriction**: darts of an inner `S`-face keep their `φ`-cycle; the remaining darts of `S_L` form exactly one `φ'`-cycle, equal to `U-run(forward) ++ rev(P)` (and `P ++ rev(Lr-run)` for `S_R`) | `lem:2.19#cut-pieces-in-classes` | N (face shape `outer_shape` gives UL-run then LR-run; corner computation at source and sink) |
| S8 | **cut pieces are bipolar**: `IsBipolar M'`, `leftLen M' = l`, `rightLen M' = h` (`S_L`); `leftLen M'' = h`, `rightLen M'' = r` (`S_R`). Planarity: connected (every dart of `S_L` is reached by `rot`/`α`/`φ` steps from `P`) and `χ = 2`: `V' - E' + F' = 2` by counting (`F' = |LeftFaces| + 1` by S7; `V' = V ∩ vertices touched` since the restricted vertex cycle is still one cycle; `E' = |S_L|/2`) together with `eulerChar_le_two_of_isConnected` (already allowed) | same | N |
| S9 | **class membership**: `a := [M'] ∈ ML l h` (right boundary `= P` is the *unique* geodesic of `M'`: a geodesic of `M'` is a path of `M` inside `S_L`; if it differed from `P` it would contain a dart in `Lset ∖ seam`, i.e. strictly left of `P`, contradicting `IsLeftmostGeodesic` of `P` in `M`, using S5 and S2) and `b := [M''] ∈ MR h r` (left boundary `P` is a geodesic of `M''`, since `M''` is a submap and the XDP value of `P` is `h` already in `M`: `ldp`/`sdp` of a subquiver containing `P` still equal `h` because every path of the subquiver is a path of `M` and `P` is optimal) | `lem:2.19#cut-pieces-in-classes` | N |
| S10 | **leftmost geodesic**: existence and uniqueness of `P` with `IsLeftmostGeodesic M X P`: define `Pgreedy` by taking at each vertex the leftmost outgoing edge that lies on some geodesic (uses S2); prove `IsLeftmostGeodesic M X Pgreedy` (all geodesic darts lie in `Rset`) and that any `P` with `IsLeftmostGeodesic` equals `Pgreedy` (first divergence: the corner between the two edges lies in `LeftFaces P` by S5, so the greedy edge, strictly left of `P`'s, would lie in `LeftFaces`, contradicting `IsLeftmostGeodesic P` applied to `Pgreedy`) | `def:2.16#unique-extreme` | N (template `lexLeftmost_no_strict_left_dart_at_firstDivergence`, `isLexLeftmost_iff_geometricLeftmost`; N2(a) tests exactly this equivalence) |
| S11 | **iso-invariance**: `DIso M M₂ → (IsLeftPart X M x ↔ IsLeftPart X M₂ x)` and the same for `IsRightPart`, `IsLeftPartOfRightmost`, `IsRightPartOfRightmost`, `∃ P, IsXDPGeodesic M X P ∧ P.length = m`. Transports `faceOf`, `FaceAdj`, `LeftFaces` along `DIso.e` (as in the proof of `weight` well-definedness: `faceSucc` is conjugated, `Quotient.congr`) | `lem:2.19#parts-defined` | N (≈ 600, mechanical; pattern `weight` in `Frozen/Maps/weight.lean`) |
| S12 | **part functions are `some`**: for `c = [M] : Mnlr n l r` with `IsXDPGeodesic` length `h`: `leftPart? X c = some ⟨n_L, l, h, [M']⟩`, `rightPart? X c = some ⟨n_R, h, r, [M'']⟩`, `geodLen? X c = some h`. Existence from S6–S8, S10; uniqueness of `x` from S11 plus `DIso` classes being determined (`DIso` fixes the number of darts, `leftLen`, `rightLen`) | `lem:2.19#parts-defined` | N |
| S13 | **glue**: for `a = [A] ∈ ML l h`, `b = [B] ∈ MR h r` with chosen representatives, `GlueDart := {d : DL // α d ∉ rightPath A} ⊕ {d : DR // d ∉ leftPath B}`; `glueIdentify : DL ⊕ DR → GlueDart` (right boundary of `A` identified with left boundary of `B`, position by position, orientations respected); `edgeInv`, `tail`, `rot` (splice: at a seam vertex the cycle of `A` and the cycle of `B` are merged at the seam darts), `outer := ` the dart of `U-run(A)` ++ `rev Lr-run(B)`; `IsBipolar (glueMap A B)`: connected, `χ = 2` by counting (`V = V_A + V_B - (h+1)`, `E = E_A + E_B - h`, `F = F_A + F_B - 1`, so `χ = χ_A + χ_B - 2 = 2` once connected and `χ ≤ 2` by `eulerChar_le_two_of_isConnected`), acyclic (a directed cycle would split along the seam into paths of `A` and `B`; use a potential: source-distance in `A` on `A`-darts, `h`-shifted ordering on `B`-darts, equal on the seam), source/sink unique and on the outer face, `leftLen = l`, `rightLen = r` | `lem:2.19#Phi`, `lem:2.19#glue-in-class` | N (template `PlanarPathGlue*`, `glue_isOuterCycle`, `glueDirectedMap`; ≈ 1.8k) |
| S14 | **glue geodesic**: `XDP` distance of `glueMap A B` is `h`, the seam path is an XDP geodesic and it is the leftmost one. Proof: any source-sink path of the glued map decomposes into maximal segments inside `A`-darts and `B`-darts between seam vertices (a path leaving `A` into `B` or back does so at a seam vertex); by S2 applied to the seam, each segment between seam vertices at positions `i < j` has XDP length `≤ j-i` (LDP) / `≥ j-i` (SDP) *in `A`* (resp. `B`), using that the right boundary is the *unique* geodesic of `A` (strict inequality for non-seam segments in `A`) and a geodesic of `B`; hence `ldp = sdp = h` as needed and every geodesic's darts lie in `B ∪ seam = SideDarts (seam) false` | `lem:2.19#glue-in-class` | N (template `PlanarPathGlueGeodesic`, `glue_path_length_bound`, `glueSeamPath_extremal_length`; ≈ 1.1k) |
| S15 | **inverse laws**: (a) `cut (glue A B) ≅ (A, B)` as classes: `leftPart? X [glue A B] = some [A]`, `rightPart? … = some [B]` (the leftmost geodesic of the glue is the seam by S14+S10, `S_L(glue)` = image of `A`'s darts, first-return rotation of the glue restricted to `A`'s darts equals `rot_A` since the seam splice only inserts `B`-darts between `A`-darts at seam vertices); (b) `glue (cut M) ≅ M`: the dart map `GlueDart (M', M'') → D` induced by `ι_L, ι_R` is a bijection (S5: `S_L ∪ S_R = D`, `S_L ∩ S_R = seam`) commuting with `α`, `tail`, `outer`, and with `rot` (at a vertex, `rot_M d` is the first dart of `S_L ∪ S_R` after `d`; it lies in the same part as `d` unless `d` is a seam dart or the next dart changes part, exactly where the splice has been defined) | `lem:2.19#Phi` | N (template `PlanarPathCutGlueIso.glueRep_cutRep_iso`, `cutGlueDartEquiv_rot`; ≈ 1.4k) |
| S16 | **Phi at class level**: `Phi : ML l h × MR h r → Mh l r h`, `Phi (a,b) := [glue A B]` (well defined by `glue_congr`: `DIso A A₂ → DIso B B₂ → DIso (glue A B) (glue A₂ B₂)`), injective by S15(a), surjective by S12 + S15(b) | `lem:2.19#Phi` | N |
| S17 | **(2.19), (2.20)**: `numEdges (glue A B) = numEdges A + numEdges B - h` (`card_glueDart`); the non-outer faces of `glue A B` are the disjoint union of the non-outer faces of `A` and of `B` with unchanged `faceType` (inner `faceSucc` formulas `glue_faceSucc_left_inner/right_inner`; a face of the glue through a seam dart is an inner face of `A` or of `B`, or the outer face of the glue; see §3.6) ; hence `faceCount (glue A B) p q = faceCount A p q + faceCount B p q` | `eq:2.19`, `eq:2.20` | N (≈ 500, `finprod` over `ℕ+ × ℕ+` of `ω^{f_A + f_B}` = product) |
| S18 | weight identity (2.21) in `ℝ≥0∞`: `W.c ^ (size m) * weight W.ω m = (W.c ^ h)⁻¹ * (W.c ^ size a * weight a) * (W.c ^ size b * weight b)` — stated without inverse: `W.c ^ h * (c^{size m} * weight m) = (c^{size a} weight a) * (c^{size b} weight b)` | `eq:2.21` | N (two lines from S17 and `pow_add`) |
| S19 | probability: §3.9 | `lem:2.19#factorization` | N |
| S20 | rightmost: §3.10 | `lem:2.19#rightmost-mirror` | N |

### 3.4 Where the frozen definitions bite (all numerically checked, N2)

1. **Outer face excluded from `LeftFaces`.** DLQG1 and `geodesic.py` seed the left closure with the left outer arc `U` (the outer face is two nodes
   `EL`, `ER`). The frozen `LeftFaces` start only at `faceOf d` (`d ∈ P`) and never pass through the outer face. S5 must therefore prove: *every inner
   face of colour `true` is connected to a left face of a `P`-dart by inner adjacency across non-`P` edges*. N2(b) shows it holds for **all** simple
   source-sink paths `P` (11,333 paths), so no frozen statement is wrong. Proof route (not in DLQG1): let `T` be the set of coloured-`true` inner faces not
   reached; a face of `T` has no `P`-edge, all its non-outer neighbours are in `T`; the union of `T`-faces is closed under `φ`, and under `α` except
   across edges bordering the outer face; by connectedness of `M`, some `T`-face borders the outer face; across a `Lr` edge the colour would be `false`
   (seed, edge flip allowed off the seam), so it borders `U` only; a maximal such region has all its boundary edges in `U`, oriented with the region on
   their right, i.e. its boundary is a directed cycle, contradicting `IsAcyclic`. The cycle claim needs a short corner argument (the boundary walk of
   the region turns at each vertex through an outer corner, using `vertex_shape`/`outer_shape`). If this fails in Lean, the fallback is to prove S5 by the
   *face potential* `h(f) := XDP-distance of the bottom vertex of f` and well-founded descent "move right across the first right-boundary edge", which
   stays inside the left region by disjointness (S3) and ends at a `P` edge. Either way ≈ 900 lines; this is **risk 1**.
2. **`IsRestriction` leaves the marked outer dart free**, and the part definitions pin it by `edgeInv d` (`d ∈ P`) resp. `d`. Hence the part is the
   restriction *with that outer face*; uniqueness of the part up to `DIso` (S6) is needed for `leftPart?`'s `∃!`.
3. **`P` is a list of forward darts, parallel edges are distinct darts**, so "`P` unique" is uniqueness of a dart list (S10 handles it).
4. **`faceType` is only valid on maps without missing edges**: it is applied to `M'` and `M''` which have none.
5. **Pinching**: `U` and `P` may share edges (and `P` and `Lr`), then an edge of `M^L` has both its darts on the outer face of `M^L`;
   `leftLen`, `rightLen` count darts, so `l`, `h` are still correct (N2 includes all such maps).

### 3.5 The cut map, concretely (inputs of S6–S9)

Fix `M : Rep n l r`, `P` leftmost XDP geodesic, `S_L = Lset ∪ α(Lset)`, `S_R` likewise.
`rotL d := first d' ∈ S_L along d, rot d, rot² d, …` (exists: orbits are finite and `d ∈ S_L`). `ι_L : Fin N_L ↪ Fin (2n)` the order embedding of `S_L`.
`M_L := ⟨α_L, rotL, missing := ⊥, tail := tail ∘ ι_L, outer := ι_L⁻¹(α d₀)⟩` for any `d₀ ∈ P`. The six `DirectedMapWithMissing` fields
(`missing_edgeInv`, `tail_iff`, `tail_missing`, `missing_outer`) are trivial restrictions.
Characterisation used in S7/S8: for `d ∈ S_L` inner (`φ`-orbit in `LeftFaces`), `φ_L d = φ d` (the dart `φ d ∈ S_L` and `φ d = rot⁻¹ (α d)` is reached with
`k = 1`); `M_L` has exactly `|LeftFaces| + 1` faces; vertices of `M_L` = vertices of `M` touching `S_L`, **each with one rotation cycle** (the restriction of a cyclic order to
a nonempty subset is one cycle), so `V_L = |{v : ∃ d ∈ S_L, vertex d = v}|`.

### 3.6 Weight and size factorization on the frozen carriers

`faceCount M hM p q` counts `φ`-orbits (non-outer) of type `(p,q)`. With `M = glue(M_L, M_R)` as dart sets `D = S_L ∪ S_R`, `S_L ∩ S_R = seam`:
* every non-outer `φ`-orbit of `M` lies inside `S_L` (a left face) or inside `S_R` (a right face), by S4/S5: darts of a face are in the same colour, and the
  colour classes are `S_L ∖ seam` / `S_R ∖ seam` up to the seam darts, whose orbits are still inner orbits of the side that contains them (seam dart `p ∈ P`
  lies in the left face `faceOf p` of `M` if that face is inner; its reverse in the right face);
* in `M_L` such an orbit is an inner orbit (not the new outer face, which consists of `U` darts and `α P` darts only) with the same type; same for `M_R`;
* a face of `M` through a *seam dart on the outer face of `M`* (`p ∈ P ∩ U`) is the outer face of `M`, which is excluded from `faceCount M` and is, in `M_L`,
  part of the new outer face (excluded too).
Hence `faceCount M p q = faceCount M_L p q + faceCount M_R p q` (`Nat.card` of a disjoint union of subtypes). Sizes: `n = |S_L|/2 + |S_R|/2 - h`.
Numerically (N2(c), N1): 10,476 + 40,119 checks, no failure. In `ℝ≥0`: `weightRep ω M = ∏ᶠ ω^{f_M} = (∏ᶠ ω^{f_L}) (∏ᶠ ω^{f_R})` by `finprod_mul_distrib` on the finite support
(`Function.mulSupport` ⊆ the finitely many types occurring).

### 3.7 Why `Phi` is a bijection onto the right product set (summary of the argument)

`Phi` lands in `Mh l r h` (S13 + S14), `leftPart?/rightPart?` of `Phi (a,b)` are `a, b` (S15a), so `Phi` is injective; for `m ∈ Mh l r h`, S12 gives `(a,b) := (leftPart? m, rightPart? m)` in `ML l h × MR h r` (S9) and `Phi (a,b) = m` by S15(b). `Mh l r h` is the preimage of `some h` under `geodLen?` and `MLR l r` has the discrete σ-algebra, so no measurability issue arises.

### 3.8 DLQG1 chain versus the proposed chain (calibration)

| piece | DLQG1 (triangulations) | here (general faces) |
|---|---|---|
| planar separation + halves + cover | `PlanarFaceCycleSpace` 860 + `PlanarPathCutData/Separation/Halves` ≈ 2.4k (closure 10.5k) | CG2 1.5k (imports the 860-line cycle-space file; Q-1) |
| restriction / cut maps, planarity, faces, outer | `PlanarPathCutHalf*`, `*LeftBase`, `*RightBase`, `*HalfOuter`, `*RightHalfFaces`… ≈ 9k | CG4+CG5 3.0k (planarity by Euler count, no triangle bookkeeping; connectedness of halves is the longest part, 820 lines in DLQG1) |
| glue | `PlanarPathGlue*` 6.4k | CG7 1.8k |
| geodesics | `FiniteXDP*` 4.4k + `PlanarPathGlueGeodesic` | CG1 1.0k + CG8 1.1k |
| inverse laws / iso | `PlanarPathCutGlueIso`, `glueRep_cutRep_iso`, `LRCut*` | CG9 1.4k |
The factor-2 saving assumed is **risk 3**: DLQG1 proofs are verbose, but our sums are not smaller by construction; the estimate rests on (i) Euler counting
instead of tracking triangle faces, (ii) using the committed `FaceShape` for the outer face, (iii) the planned import of the cycle-space file.

### 3.9 Probability (S19), full argument

Let `w m := W.c ^ m.1 * (weight W.ω m.2 : ℝ≥0∞)` and `μ := W.lawMLR l r = Z⁻¹ • Σ w m • dirac m`, `Z := W.massMLR l r = Σ' w`.
For a set `T`: `μ T = Z⁻¹ * Σ' m, T.indicator w m` (discrete σ-algebra, `Measure.sum_apply`, `dirac_apply'`); write `W(T) := Σ' m ∈ T, w m`.
`cond μ S T = (μ S)⁻¹ * μ (S ∩ T)` (`ProbabilityTheory.cond_apply`, every set is measurable).
1. *Reduction.* If `Z = 0` or `Z = ⊤` then `Z⁻¹ = ⊤` or `0` and `μ = 0` (`⊤ • 0 = 0`), both sides of the claim are `0`. (This is why `hC` is not needed;
   `lemma_2_19_*` as frozen is therefore *stronger* than required and nothing in the proof breaks if `hC` is dropped. No action.) So assume `0 < Z < ⊤`; then `W(T) ≤ Z < ⊤`.
2. *Key lemma (KL).* For `S_h := {m | geodLen? X m.2 = some h}`, `A' := {m | leftPart? X m.2 ∈ A}`, `B' := {m | rightPart? X m.2 ∈ B}`:
   `W(S_h) * W(S_h ∩ A' ∩ B') = W(S_h ∩ A') * W(S_h ∩ B')`.
   Proof: by (BIJ) `S_h ∩ A' ∩ B'` is the image of `A_h × B_h` under `Phi` (`A_h := {a ∈ ML l h | some a ∈ A}`, same for `B_h`); `W(Phi(E × F)) = Σ_{(a,b) ∈ E×F} w(Phi(a,b))`
   (`tsum` over an injective image, `Equiv.tsum_eq`), and by S18 `c^h * w(Phi(a,b)) = f a * g b` with `f a := c^{size a} weight a`, `g b` likewise. Hence
   `c^h * W(Phi(E × F)) = (Σ_E f)(Σ_F g)` (`ENNReal.tsum_mul_tsum`, `tsum_prod'`). Applying it to `(univ,univ)`, `(A_h,univ)`, `(univ,B_h)`, `(A_h,B_h)` gives
   `c^{2h} W(S_h) W(S_h∩A'∩B') = (Σf)(Σg)(Σ_{A_h}f)(Σ_{B_h}g) = c^{2h} W(S_h∩A') W(S_h∩B')`; cancel `c^{2h} ∈ (0,∞)` (`0 < c ≤ 1` from `Weights`).
3. *Conclusion.* If `W(S_h) = 0` all terms vanish. Else with `a := μ S_h = Z⁻¹ W(S_h) ∈ (0,∞)`:
   `cond (A'∩B') = a⁻¹ Z⁻¹ W(S_h∩A'∩B') = W(S_h∩A'∩B')/W(S_h) = (W(S_h∩A')/W(S_h)) (W(S_h∩B')/W(S_h))` by KL, which is the product of the two `cond`.
The a.s. conjunct follows from S12 (everywhere, hence a.e.). The frozen statement carries no finiteness of `Z` hypothesis and none is needed.

### 3.10 Rightmost case (S20)

By `Internal/Mirror`: `mirrorMLR l r : MLR l r ≃ MLR r l`, `lawMLR_dual : (lawMLR W l r).map mirrorMLR = lawMLR W.dual r l`, `massMLR_dual`, `weight_mirrorClass`.
New (≈ 800): (i) `DIso`-level: `mirror` swaps `LeftFaces`/`RightFaces` (`faceOf (mirror) d = faceOf (α d)` by `faceEquiv`, `FaceAdj` symmetric) hence `SideDarts M.mirror P true = SideDarts M P false`;
(ii) `IsRightmostGeodesic M.mirror X P ↔ IsLeftmostGeodesic M X P`, `IsXDPGeodesic` unchanged (`tail`, `edgeInv` kept, `isSourceV_mirror_iff`, `isSinkV_mirror_iff`);
(iii) `IsLeftPartOfRightmost X (mirrorRep M) x ↔ IsRightPart X M (mirror x)` (the restriction of `M.mirror` to `S` is `(restriction of M to S).mirror`, `IsOuter` by `mirror_isOuter_iff`);
(iv) hence `leftPartOfRightmost? X (mirrorClass c) = (rightPart? X c).map mirrorAll` and `rightPartOfRightmost? X (mirrorClass c) = (leftPart? X c).map mirrorAll`, `geodLen?` invariant.
Then `lemma_2_19_rightmost W ℓ r` follows from `lemma_2_19_leftmost W.dual r ℓ` for `(A,B) ↦ (mirrorAll B, mirrorAll A)` (swap and mirror of `A`,`B` are measurable bijections of discrete spaces) and `cond` of a pushforward under an equivalence (`cond_map`-type lemma, ≈ 100 lines). `hC` for `W.dual` is `massMLR_dual`.
Alternatively (no mirror at all) the proof of §3.3–3.9 can be run verbatim for `MR' := {left boundary unique geodesic}`, `ML' := {right boundary a geodesic}` — **not recommended**: it duplicates S10, S14, S15 (≈ 3k).

## 4. Lemma 2.13

### 4.1 Frozen statements, conjunct by conjunct

`lemma_2_13_boundaries` (a.s., `∀ n`): (B1) `Monotone (j ↦ {e | e ∈ (stage ξ n j).LL})`; (B2) `lamId (shiftSeq ξ n) 0 ∉ LL` for all `j`; (B3) `∀ k, ∀ᶠ j, k ≤ |LL|`; (B4) `∀ k : ℕ+, ∃ t, betaL ξ n k = some t`;
(U1) `urTimes` monotone as `a ↓` for `a ≤ n`; (U2) `n ∉ urTimes ξ a (n-a)`; (U3) `⋃_{a ≤ n} urTimes ξ a (n-a) = {t | ∃ k, betaR ξ n k = some t}`;
(R1) `lrTimes ξ n j` monotone in `j`; (R2) non-empty ⇒ contains `n`; (R3) `⋃_j lrTimes ξ n j = {n} ∪ βR`;
(L1) `ulTimes ξ a (n-a)` monotone as `a ↓`; (L2) non-empty ⇒ contains `n`; (L3) `⋃_a ulTimes ξ a (n-a) = {n} ∪ βL`;
(E1) every `e ∈ UR(stage ξ a (n-a))` has `evLim (planeEdgeTime ξ a · e) = some t`; (E2) `∀ k, ∀ᶠ j, ∃ e, LL.reverse[k-1]? = some e`; (E3) `betaL ξ n k = some t → ∀ᶠ a → atBot, (UL(stage ξ a (n-a)).reverse[k]?).bind (planeEdgeTime …) = some t`.
`lemma_2_13_submap`: (F1) `LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ east}`; (F2) `RightFacesPlane … = {j | j ≤ n ∧ ξ j ≠ east}`; (F3) `{t | n ≤ t} = path_R ∪ {t | t ∉ βL ∧ adjacent to a left face}` (with `path_R := {n} ∪ βR`);
(F4) `{t | t ≤ n} = path_L ∪ {t | t ∉ βR ∧ adjacent to a right face}`; (F5) `betaL t → t < n`; (F6) `betaR t → n < t`.

### 4.2 The a.s. events and where they come from

`Osc` (LL-B3b deliverable 1): for `lawZ`-a.e. `ξ`, `∀ M : ℕ, ∃ j ≥ n, L(j) - L(n) ≤ -M` and the same for `R(j)` (forward minima, used by B3, E1, E2: lengths and consumption of `UR`/`LL`),
and `∃ a ≤ n, L(a) - L(n) ≤ -M` etc. for the backward minima (used by lengths of `UL`, `UR` as `a → -∞`: `|UL(stage a (n-a))| = L(n) - min_{[a,n]} L + 1` by `lemma_2_7_lengths_list`,
`|UR| = R(n) - min R`). `Exh` (= `VertexExh`) is used only in the plane face-side lemma (IN5) and in 2.15 (IN7). A countable intersection over `n ∈ ℤ` is harmless (`Osc` is shift invariant; `ae_all_iff`).

### 4.3 Deterministic stage lemmas (new, IN1–IN2, no probability)

* **IN1-a.** `lemma_2_7_mono` gives (B1), (R1) directly. (B2): `LL ⊆ missing edges` (`kmap_missing_iff`: missing = `UR ∪ LL`) and edge `0` is present in every stage (initial, never made missing).
* **IN1-b** (times transport). For `a' ≤ a ≤ n`, `Emb (stage ξ a k) (stage ξ a' (k+a-a')) π ψ` (committed `Emb.run`, `embed_run`) and `π (lamId (shiftSeq ξ a) i) = lamId (shiftSeq ξ a') (δ+i)`, `δ = (a-a').toNat`:
  `planeEdgeTime ξ a' (k+δ) (π e) = planeEdgeTime ξ a k e`. Then `UL = P ++ UL_small.map π` gives (L1), `UR = UR_small.map π ++ Q` gives (U1) (the limit `evLim` commutes with `π` because `edgeTime` is monotone `edgeTime_mono`).
  (U2): an edge missing at stage `n-a` has activation index `> n-a`. (L2), (R2): the active edge `λ_n` is `UL.last` and `LR.head` (`KState.active`).
* **IN2** (consumption). `UR` evolves by `stepEast`: pop the head if `UR ≠ []` (the popped edge becomes the new active edge, `step_new_present_active`), `stepFace`: prepend `y` new ids. Hence the edge at depth `p` of `UR(stage ξ a (n-a))` is popped at the first `k > n` with `min_{n ≤ i ≤ k}(R(i) - R(n)) = -(p+1)` (induction on steps with the list invariant `|UR| = R - min R`), and
  its time is `a + (that k - a)` = that `k` (the active edge at stage index `k - a`). Under `Osc` the first-hitting time is finite ⇒ (E1). (B3), (E2): `|LL| = - min_{[n,n+j]} L` (`lemma_2_7_lengths_list`) tends to `∞`; `LL.reverse[k-1]` exists once `|LL| ≥ k` (and stabilises: `LL` only grows as a suffix, `lemma_2_7_mono_LL`). ≈ 800 lines.

### 4.4 The β identification (IN3 and IN4), the heart of `boundaries`

*Local selectors at boundary vertices (IN3).* Let `s = stage ξ a (n-a)` (Good). `UR(s) = e₀, e₁, …` is a directed path starting at `head λ_n` (`QPaths`: `UL·UR` is the outer path from the source to the sink; `UL.last = λ_n`, so `tail e₀ = head λ_n`).
**KR.** For `v_k := tail(e_k)`: (i) in every stage after `n`, no present outgoing dart at `v_k` exists before `e_k` is activated (`lemma_2_7_sinks` at time `n`; afterwards a present out edge at `v_k` arises only from popping `e_k` or from a face step with bottom `v_k`, and `v_k` becomes a non-top `UL` vertex only after `e_{k-1}` has been popped; then the next pops are `e_k`, and a face step has bottom strictly below the top);
(ii) `isRightOut (2 e_k)` holds from activation on: `e_k` was created as a non-first edge `m_i` (`i ≥ 1`) of the left boundary of some face, whose cycle contains `2 m_i + 1` followed by `2 m_{i-1} + 1` (`faceCycle`), so `rightNb (2 e_k) = φ(2e_k+1) = 2 m_{i-1}+1` is a reverse dart: `e_k` is the only dart with the right neighbour non-outgoing ⇒ `KState.rightOut s' v_k = some e_k` for all later stages `s'` (also needs: the out-darts at `v_k` are a contiguous block; `vertex_shape` of FaceShape for interior vertices, direct for boundary vertices);
(iii) therefore `selTime rightOut ξ a k' (n_k) true` is the activation time of `e_k` for `k'` large, independently of `a ≤ a₁` (prefix property of `UR` under `Emb`, IN1-b), so `rightOutPlane ξ t true = some (time e_k)`, and by induction `betaR ξ n (k+1) = some (time e_k)`.
**KL** (mirror image, by the same corner argument on `UL`, not by reflection): `UL(s) = …, f₂, f₁, λ_n`; `u_k := tail(f_k)`; the incoming darts at `u_k` do not change after time `n` (new edges attach at `UL` bottoms as *outgoing* edges and at the top as incoming; `u_k` is neither), and `f_{k+1}` has the outer face on its left at stage `n` so `isLeftIn (2 f_{k+1} + 1)`: ⇒ `leftInPlane ξ (time f_k) false = some (time f_{k+1})`, hence `betaL ξ n k = time(UL.reverse[k])` for `a` small: this **is** (E3) and, by the same union argument, (L3).
(iv) **IN4 sets.** `⋃_a urTimes ξ a (n-a) = {time e_k | k, a ≪ 0}` = `{betaR n k}`: (⊇) KR, (⊆) every element of every `UR(stage a (n-a))` is `e_k` of a deeper stage by Emb prefix, and `e_k = betaR (k+1)`. (R3): the edges of `LR(m_{n,j})` after `λ_n` are the popped heads `e₀, e₁, …` of `UR(stage a (n-a))` for any `a ≪ 0` (Emb applied at the starting time `n`: `UR(small) = []` ⇒ `UR(big) = Q = UR(m_{a,n})`, each case-(b) step of the small run is case (a) of the big one popping the next head), so `lrTimes ξ n j = {n} ∪ {time e_i | i < |LR(m_{n,j})| - 1}` and `|LR| = 1 - min R` ⇒ union = `{n} ∪ βR`. (B4) follows from KL for all `k` (needs `|UL(m_{a,n})| ≥ k+1` for `a ≪ 0`: `Osc` backward minimum of `L`).
Numeric evidence for KR/KL: N5 (487 + 463 edges compared at interior vertices) and the finite-window claim inside `geodesic.window_check`.

The sets of the paper's proof (sources/sinks `J(n,k)`, "contradiction with sink") are replaced by KR/KL; this is how `SOURCE_GAP` S2-P3(iii) (missing outgoing edge bounding `f`) is resolved: the corner is the *reverse dart of the previous left-boundary edge*, a local fact of `faceCycle`.

### 4.5 Time dictionary, straddling, and `lemma_2_13_submap` (IN5 and IN6)

* **TD (time dictionary).** For every `t` with `faceLeftOf ξ t = some jL` and `faceRightOf ξ t = some jR`: `jR ≤ t < jL`, and `ξ jL ≠ east`, `ξ jR ≠ east`.
  Proof: in a stage, the face step `j` has right boundary `= consumed UL edges (times < j) ++ new LL edges (identified with times < j)` and left boundary `= λ_j :: y UR edges (times ≥ j)`; `faceSidePlane` is the (double) eventual value of `faceIdOfDart`, which is `rl.2.head? = λ_j`. N4 verified `jR ≤ t < jL` on 14,850 pairs.
* **FS-ex (faces exist).** Under `Exh`: for every `t`, `faceLeftOf ξ t` and `faceRightOf ξ t` are `some`. Proof: take `a₀,k₀` with both endpoints of `λ_t` interior (`VertexExh`); an edge whose endpoints are off the outer cycle is not on the outer cycle, so both its darts lie on recorded faces (`Good`: non-outer `φ`-cycles are exactly `faces`, I10), and `faceIdOfDart` of the stage is constant for larger stages and for smaller starts by `Loc.phi_transport` (faces of the small stage are the last faces of the big one, `Emb.faces`), hence the double limit is eventually constant.
* **Straddle (the key lemma).** For `t, n : ℤ` (with FS-ex): `(jR(t) ≤ n ∧ n < jL(t)) ↔ t ∈ pathTimes ξ n` (`n = t`: `jR(n) ≤ n < jL(n)` by TD).
  (⇐) `t ∈ βR n`: `t` is a missing `UR` edge of stage `(a,n)` (IN4), created as left-boundary edge of a face `j' ≤ n` ⇒ `jR(t) = j' ≤ n`, and `jL(t) > t > n` by TD and F6. `t ∈ βL n`: `t ∈ UL(stage a (n-a))` (E3), so no face on its left exists up to time `n` ⇒ `jL(t) > n`; `jR(t) ≤ t < n` by TD and F5.
  (⇒) for `t > n` with `jR(t) ≤ n`: `t` is on the left boundary of face `jR ≤ n` and not yet active at `n` ⇒ `t ∈ UR(stage a (n-a))` for `a < jR` ⇒ `t ∈ βR n` by (U3). For `t < n` with `jL(t) > n`: `t ∈ UL(stage a (n-a))` for `a ≪ 0` ⇒ `t ∈ βL n` by (L3). N4: 2,723 positive instances, 0 violations.
* **Side preservation.** If `t ∉ pathTimes ξ n` then `jL(t)` and `jR(t)` are on the same side of `n` (`both > n` or `both ≤ n`): from Straddle and TD (`jR ≤ t < jL`; if `jL ≤ n` then `jR < n`; if `jR > n` then `jL > n`).
* **(F1)/(F2).** (⊆) a left face of a path edge has `jL > n` (Straddle); `FaceAdjPlane P j j'` is `∃ t ∉ P, faceLeftOf t = j ∧ faceRightOf t = j'` — both faces are on one side, so closure stays in `{j > n}` (resp. `≤ n`); and faces are non-east steps (TD). (⊇) strong induction on `j > n`, `ξ j ≠ east`: the active edge `λ_{j-1}` is on the right boundary of face `j` (`stepFace`: `consumed` contains the active edge, `x+1 ≥ 1` edges), so `faceLeftOf (j-1) = some j`; if `j-1 ∈ path` then `j ∈ LeftFacesPlane`; else by side preservation `jR(j-1) > n` and `jR(j-1) ≤ j-1 < j`, a smaller left face adjacent across the non-path edge `λ_{j-1}`; apply the induction hypothesis. For `RightFacesPlane` the dual induction goes through `jR(t) ≥ …`: face `j ≤ n` is reached from the face `jL`-side of its first left-boundary edge `λ_j`; go **upward** in `j` until `n` (finite descent measure `n - j`) — each step passes across `λ_j` (its right face is `j`, its left face `jL(j) > j`; if `jL(j) ≤ n` same side and larger; else `j ∈ path`).
* **(F3), (F4).** As computed in §4.1: for `t ≥ n` not in the path, `jR(t) > n` (else Straddle) so `t` is adjacent to the left face `jR(t)`; `t ∉ βL` by F5; conversely adjacency to a left face `j > n` with `t ∉ βL`: if `faceRightOf t = j` then `t ≥ j > n`, if `faceLeftOf t = j` and `t < n` then `jR(t) ≤ t < n < jL(t)`, Straddle gives `t ∈ βL` contradiction. (F4) symmetric. (F5), (F6): from (B4), KL/KR identification and increasing times (`betaR n k = time e_{k-1}`, `time e > n`; `betaL n k < n` since `UL.reverse[k]` edges have times `< n`).
≈ 1200 + 1300 lines. `claim:2.13#dual-properties` is free: all statements are `∀ W`, so `W.dual` is an instance.

## 5. Lemma 2.15

### 5.1 Right case (deterministic given `Osc ∩ Exh`)

Frozen: `∀ p q : ℤ × Bool, (∀ n, (rightPathPlane ξ n p).isSome) ∧ (∀ n, … q …) ∧ ∃ s t, ∀ n, rightPathPlane ξ (s+n) p = rightPathPlane ξ (t+n) q`.
* **RO (existence).** Under `Exh`, for every `(t,σ)`: `rightOutPlane ξ t σ = some t'` with `t' > t` if `σ = true` and `t' ≥ t` if `σ = false`... Proof: `rightOutPlane_eq_of_interior` (committed) reduces to `selTime rightOut ξ a₀ k₀ t σ`, and in a Good state at an interior vertex `v`, `rightOut s v = some e`: the out-darts at `v` are non-empty (`IntV.present`: an interior vertex has a present out dart: it is not the sink since the sink is on the outer face) and form a contiguous block (`vertex_shape`, exactly two switch corners), so exactly one out dart has a non-outgoing right neighbour, and `edgeTime` identifies it as a time. New lemma `rightOut_some_of_interior` (≈ 400); `leftOut` likewise. `t' > t` for `σ = true`: the out-edge of the head of `λ_t` is activated later (F6 of `submap`, or by `Emb`: an out edge of `head λ_t` has id ≥ …; use `lamId` order: `λ_t'` is created after `λ_t` since `t'` is an out-edge of a vertex that exists after step `t`).
  Consequently `rightPathPlane ξ n (t,true) = some` for all `n` and `rightPathPlane ξ (k) (t,true) = betaR ξ t (k+1)` (definition), with **strictly increasing** times.
* **σ = false.** `rightPathPlane ξ (n+1) (j,false) = rightPathPlane ξ n (t₀,true)` with `t₀ := rightOutPlane ξ j false` (definition, RO). So reduce to `p = (i,true)`, `q = (j,true)` and shift `s,t` by one.
* **MG-a (finite difference), `i < j`.** Using the list form of §4.4: `stage ξ a (j-a)` is obtained from `stage ξ a (i-a)` by the steps `ξ(i+1..j)`; `UR(stage a (j-a)) = X ++ drop q UR(stage a (i-a))` with `|X| ≤ W := Σ_{i<t≤j}(y_t)`, `q ≤ j-i` (induction on steps: east pops at most one head; face prepends `y`), the new edges `X` independent of `a` (ids created by the steps `i+1..j` after the common prefix), and `drop q` removes the first `q` elements, which are the same for all `a ≪ 0` (Emb prefix). By (U3) `βR j ⊆ βR i ∪ X' ` and `βR i ⊆ βR j ∪ H'` with `X', H'` finite sets of times (`X'`: activation times of `X`, exist by (E1); `H'`: times of the first `q` heads). Hence `βR i Δ βR j` is finite. N3: stable for T = 300, 900 in 40/40 windows.
* **MG-b (order).** Both `k ↦ betaR i k` and `k ↦ betaR j k` are strictly increasing sequences with finite symmetric difference of ranges: for `m > max(Δ)` the ranges above `m` coincide, so enumerating them gives a common tail up to a shift (`Nat.find` index of the first element `> max(Δ)`); that is `∃ s t, ∀ n, … = …`. ≈ 400.
  (The paper's "equality of edge sets of `M_{i,∞} = M_{j,∞} ∪ M_{i,j-1}`" is never formed: only the stage-list identity is used.)
Lines: RO 400 + MG 900 = IN7 ≈ 1.3k.

### 5.2 Left case (not deterministic; needs the reflection)

`leftPathPlane` iterates `leftOutPlane`, the leftmost out edge at successive heads: forward leftmost paths are **not** boundaries of any `m_{n,j}` (the boundaries are `βL` = leftmost path *into* `λ_n^-` and `βR`), and no stage-wise symmetry exchanges left and right (any pathwise symmetry — time reversal, rotation — preserves chirality; the pathwise 180-degree rotation relates `βR` to `βL`, not forward-leftmost to forward-rightmost). The paper's proof is the reflection (`lem:2.15#mirror-paths`): the law identity of Lemma 2.14 applied to the event "rightmost paths merge" for `Ω*`. In the frozen carriers this event is about `ξ`, so a **transport** is needed:
1. COUP (local-limit-design §4.3, packets LL-T1..T3, ≈ 6.2k, planned): measurable `Psi : (ℤ → Step) ⇀ (ℤ → Step)` with `Psi_* W.lawZ = W.dual.lawZ` and `∀ᵐ ξ, ballOfPlane W.dual (Psi ξ) 0 = (ballOfPlane W ξ 0).map mirror`.
2. II-1 (rigidity: equality in `LocalMap` gives a rooted isomorphism of the whole walk-built maps, ≈ 700) and II-2 (mirror equivariance of `leftOut ↔ rightOut`, ≈ 900), both already in the LL-T4 list.
3. New (this lemma, IN8 ≈ 1.5k): an isomorphism `ι : M_W(ξ) ≅ mirror M_{W*}(Psi ξ)` carries vertices `(j,σ)` to vertices `(j',σ')` and edge times to edge times (a bijection of `ℤ`), `leftPathPlane ξ n p = (τ⁻¹ ∘ rightPathPlane W.dual (Psi ξ) n (p̃))`, where `τ` is the induced time bijection, and the two enumerations agree edge by edge; hence merging for `Psi ξ` (the right case for `W.dual`, a.s. by `ae_of_map` applied to the right case for `W.dual`) gives merging for `ξ`.
`∀ p q` and `∀ n` are universal on a single probability-one set (countably many `(p,q) ∈ (ℤ×Bool)²`), so the null set does not depend on `p,q`. Under the frozen statement nothing more is required.
**Alternative considered and rejected**: a direct proof that forward-leftmost paths merge (it is the coalescence of a leftmost-geodesic forest, which for this model is exactly what the reflection symmetry gives; no pathwise argument is known to us).

## 6. Packets (Sonnet-sized; Lean lines are estimates, ±40%)

Dependency key: CG0 → … see column. "FC" = Fable candidate (only after a Sonnet attempt failed). `LL-*` are existing/planned packets of other fronts.

| id | content | statements (names provisional) | needs | est. lines |
|---|---|---|---|---|
| CG0 | iso-invariance (S11): `DIso` transport of `faceOf`, `FaceAdj`, `LeftFaces`, `RightFaces`, `SideDarts`, `IsXDPGeodesic`, `IsLeftmostGeodesic`, `IsRestriction` (with marked face), `IsLeftPart/IsRightPart/…OfRightmost`; `leftPart?`/`geodLen?` representative-independence | `isLeftPart_diso`, `geodLen_diso` | frozen only | 900 |
| CG1 | geodesic basics (S1,S2): existence for `IsBipolar`, equal lengths, prefix property, `XDPKind.dist` value as a `ℕ` | `exists_geodesic`, `geodesic_prefix`, `geodLen_some` | DLQG1 `GeneralEndpointGeodesic` (allowed) | 1000 |
| CG2 | planar separation (S3,S4): side colouring, cover, off-seam disjointness, for general faces | `side_coloring`, `lset_rset_cover`, `lset_rset_disjoint` | **Q-1** (`PlanarFaceCycleSpace`), CG1 | 1500 |
| CG3 | L-conn and frozen-side identification (S5): `LeftFaces = coloured faces`, `SideDarts = Lset ∪ α Lset`, `S_L ∩ S_R = seam`, `S_L ∪ S_R = univ`; uniqueness of the colouring's classes | `leftFaces_eq`, `sideDarts_inter`, `sideDarts_union` | CG2, FaceShape, acyclicity | 1200 (**FC if the cycle argument fails**) |
| CG4 | restriction objects (S6,S7): `exists_restriction`, uniqueness up to `DIso`, `φ'` formulas, inner faces preserved, the new outer face is `U-run ++ rev P` (resp. `P ++ rev Lr-run`) | `restrict`, `faceSucc_restrict_inner`, `outer_cycle_restrict` | CG0, CG3, `outer_shape` | 1500 |
| CG5 | cut pieces bipolar (S8): connected, `χ = 2`, acyclic, source/sink unique and outer, `leftLen/rightLen`; non-vacuity: pieces of all maps of size 1..3 | `isBipolar_cutLeft`, `isBipolar_cutRight`, `leftLen_cutLeft`… | CG4, `eulerChar_le_two_of_isConnected` | 1500 |
| CG6 | leftmost geodesic and parts (S9,S10,S12): `existsUnique_leftmostGeodesic`, class membership `ML/MR`, `leftPart?`/`rightPart?`/`geodLen?` = `some` | `leftPart_eq_some`, `rightPart_eq_some`, `mem_ML`, `mem_MR` | CG0,1,3,5 | 1100 |
| CG7 | glue construction (S13): `GlueDart`, `glueMap`, planarity by counting, acyclic, poles, outer, lengths; `glue_congr` | `isBipolar_glue`, `leftLen_glue`, `glue_congr` | CG5 (types), template `PlanarPathGlue*` | 1800 |
| CG8 | glue geodesic (S14): XDP distance `h`, seam is the leftmost geodesic | `glue_geodesic`, `isLeftmost_seam` | CG1, CG7 | 1100 |
| CG9 | inverse laws (S15): `cut_glue`, `glue_cut_diso` | `leftPart_glue`, `rightPart_glue`, `glue_cut` | CG4–CG8 | 1400 (**FC candidate**: rot splice on `Fin` dart types) |
| CG10 | class-level `Phi` and weights (S16–S18) | `Phi : ML l h × MR h r ≃ Mh l r h`, `size_Phi`, `faceCount_Phi`, `weight_Phi` | CG6, CG9 | 1000 |
| CG11 | probability (§3.9) and `lemma_2_19_leftmost` provider | `keyLemma`, `lemma_2_19_leftmost_proof` | CG10 | 600 |
| CG12 | mirror (§3.10) and `lemma_2_19_rightmost` provider | `isLeftPartOfRightmost_mirror`, `lemma_2_19_rightmost_proof` | CG11, `Internal/Mirror/*` | 800 |
| IN1 | stage-level boundary facts (§4.3 IN1): B1, B2, R1, R2, L1, L2, U1, U2 and times transport | `urTimes_mono`, `ulTimes_mono`, `lrTimes_mono` | `Emb`, Lemma 2.7 | 900 |
| IN2 | consumption and lengths (§4.3 IN2): E1, E2, B3 | `ur_consumed`, `ll_length_atTop` | IN1, **LL-B3b** (`Osc`) | 800 |
| IN3 | boundary-vertex selectors KR, KL (§4.4) | `rightOut_ur`, `leftIn_ul` | `Good`, `QPaths`, `FaceShape`, IN1 | 1400 (**FC candidate**) |
| IN4 | β identification: U3, R3, L3, E3, B4, F5, F6; closes `lemma_2_13_boundaries` | `betaR_eq_ur`, `betaL_eq_ul`, `lemma_2_13_boundaries_proof` | IN1–IN3 | 1500 |
| IN5 | plane faces: TD, FS-ex | `faceSide_isSome`, `time_dictionary` | IN1, **LL-B3b** (`Exh`), `Emb.faces` | 1200 |
| IN6 | Straddle + `lemma_2_13_submap` | `straddle_iff`, `leftFacesPlane_eq`, `rightFacesPlane_eq`, `lemma_2_13_submap_proof` | IN4, IN5 | 1300 |
| IN7 | 2.15 right: `rightOut_some_of_interior`, MG-a/b | `rightPath_isSome`, `betaR_finite_diff`, `lemma_2_15_right_proof` | IN4, IN5, `Exh` | 1300 |
| IN8 | 2.15 left: transport of paths through the reflection coupling | `leftPath_eq_rightPath_mirror`, `lemma_2_15_left_proof` | IN7, COUP (LL-T3), II-1, II-2 (LL-T4) | 1500 (**FC candidate**) |
| Total | | | | CG 15.4k + IN 9.9k ≈ **25.3k** (of which IN8's dependencies on LL-T are counted elsewhere) |
Critical path: CG0/1 → CG2 → CG3 → CG4 → CG5 → CG6 → (CG7 → CG8 → CG9) → CG10 → CG11 → CG12; IN1 → IN2 → IN3 → IN4 → IN6; IN5 ∥; IN7 after IN4,IN5; IN8 last.
CG7 can start after CG5's *types* (the classes `ML`,`MR` and the boundary-path lemmas) without waiting for CG6, which shortens the chain by one packet.
Each CG packet should ship a non-vacuity lemma for its `Prop` packages (rule 3): e.g. `mem_ML` is non-empty for the one-edge map and for the cut pieces of the 545 maps of size `≤ 6` (oracle table), `glue` of two one-edge maps is the digon.

## 7. Risks (ranked)

1. **CG3 / S5 (L-conn).** The frozen closure excludes the outer face; DLQG1 proves everything for the arc closure. True (N2(b), 11,333 paths) but needs an acyclicity-based planar argument absent from DLQG1. Fallback: face-potential descent (§3.4). If both fail the cut chain stops; no statement change is available (frozen).
2. **CG4/CG5/CG9: restriction and splice bookkeeping on `Fin` dart types.** DLQG1 needed 26k lines; our estimate (15.4k) assumes Euler counting and the committed FaceShape. Mitigation: do CG5 for `P` an *arbitrary* simple source-sink path (no geodesic hypothesis) so CG7/CG9 are path-generic like DLQG1's `PlanarPathCut*`; test each statement against `frozen_check.py` before proving.
3. **Q-1 import** of `PlanarFaceCycleSpace` (2 modules, 1350 lines, generic). If refused, the cycle-space argument (`χ`-dimension of the cycle space, ≈ 800 lines in DLQG1) must be re-done: +1.5k.
4. **IN8 depends on LL-T1..T4** (≈ 18k, planned, the top risk of the local-limit design). If COUP is delayed, `lemma_2_15_left` is the last anchor to close; it blocks only the consumers of leftmost merging (see the DEPGRAPH in-edges of `lem:2.15.left`).
5. **IN3 (KR/KL).** The "exactly one dart satisfies `isRightOut`" conditions of `KState.rightOut/leftIn` must be established at boundary vertices of `Good` stages (committed lemmas cover interior vertices only: `Loc.rightOut_eq`, `LocalOut`). The contiguity of out-darts at a `UR` vertex follows from `vertex_shape` plus the outer corner; length ≈ 1.4k is a guess.
6. **IN5 (FS-ex, double limit).** `faceSidePlane` is an `evLimBot (evLim …)` of `faceIdOfDart`; the eventual constancy in `a` needs the face-list transport of `Emb`/`Loc` (committed) and `Exh`; no new topology but long case analysis of `step`.
7. **Statement-level**: none unprovable. Minor: (i) `hC` is superfluous (§3.9); (ii) `lemma_2_13_submap (F3)` quantifies `∃ j ∈ LeftFacesPlane, faceLeftOf t = some j ∨ faceRightOf t = some j` — requires FS-ex for edges with `faceLeftOf t = none`; under `Exh` every edge has both faces, so the right-hand side never relies on `none`; (iii) the left case of Lemma 2.15 is a *probabilistic* anchor although it is stated as a pathwise a.s. property of the walk; the transport uses coupling data that are only defined a.e.
8. **Oracle limits**: N1/N2 stop at 8/7 edges; Lemma 2.19 for pinched pieces is covered (all maps), but nothing is known about `h` large and pieces of size > 8.

## 8. Questions for the orchestrator

* **Q-1 (import).** Approve `DirectedDistances.PlanarMap.PlanarFaceCycleSpace` (closure 2 modules / 1350 lines, generic `CombinatorialMap`) for `DLQG1Imports.lean`. `eulerChar_le_two_of_isConnected` (CombinatorialMapEulerBound) is already approved (AUTO from Thm 2.5).
* **Q-2 (copy-adapt).** Approve copying (Apache header, `PROVENANCE.md`) of the *statements and proofs* of `PlanarPathCutData`, `PlanarPathCutSeparation` (side colouring), `PlanarPathGlue` (glue map), `PlanarPathCutGlueIso` with `BipolarTriangulationWithBoundaryBase` replaced by a degree-free structure (the degree-three field is unused there). Alternatively proceed from scratch (§3.8, risk 2).
* **Q-3 (hC).** AUTO candidate: none needed. If the author wants, `hC` may stay (harmless).
* **Q-4 (left merging).** Confirm that `lemma_2_15_left` waits for COUP; no re-statement is needed. If COUP slips, the author could be asked whether to allow a `LocalMap`-level statement; **not** recommended (the frozen form is provable).
* **Q-5 (VertexExh form).** IN5/IN7 consume `VertexExh ξ` (pointwise) and `Osc`; please confirm LL-B3b exports them as `∀ᵐ ξ ∂W.lawZ, Osc ξ ∧ VertexExh ξ`.

## Appendix A: `frozen_check.py` (evidence N2; run as `python3 -I frozen_check.py 7`)

```python
#!/usr/bin/env python3
"""SE probe: the FROZEN literal definitions of Lemma 2.19 (IsXDPGeodesic, FaceAdj, LeftFaces, RightFaces, SideDarts,
IsLeftmostGeodesic, IsRestriction with first-return rotation, IsLeftPart/IsRightPart, faceType/faceCount) implemented on
dart level and compared with tools/ref/geodesic.py (region definition, greedy rule, cut/glue).

usage: python3 -I frozen_check.py NMAX
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
sys.path.insert(0, "/home/ewain/bipolar-busemann/tools/ref")
import kmsw                       # noqa
import geodesic as G              # noqa
from kmsw import PMap, perm_cycles  # noqa
from geodesic import Info, cut, glue, collect_maps, extreme_geodesic_greedy  # noqa

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6


class Frozen:
    """Dart-level model of the frozen carriers for one bipolar map (PMap)."""

    def __init__(self, pm):
        self.pm = pm
        self.D = pm.D()
        self.phi = pm.phi
        inv = [0] * self.D
        for d, p in enumerate(self.phi):
            inv[p] = d
        self.sigma = [inv[d] ^ 1 for d in range(self.D)]          # rot
        cyc = perm_cycles(self.phi)
        self.fid = [0] * self.D
        for i, c in enumerate(cyc):
            for d in c:
                self.fid[d] = i
        self.nfaces = len(cyc)
        self.fo = self.fid[min(pm.outer)]
        assert all(self.fid[d] == self.fo for d in pm.outer)
        self.faces = cyc

    def is_outer(self, d):
        return self.fid[d] == self.fo

    def face_adj_closure(self, P, starts):
        """faces q (non-outer) with ReflTransGen (FaceAdj P) start q for some start."""
        Pd = set(P) | {d ^ 1 for d in P}
        adj = defaultdict(set)
        for d in range(self.D):
            q, q2 = self.fid[d], self.fid[d ^ 1]
            if q != self.fo and q2 != self.fo and d not in P and (d ^ 1) not in P:
                adj[q].add(q2)
        seen = set()
        stack = list(starts)
        seen |= set(starts)
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return {q for q in seen if q != self.fo}

    def left_faces(self, P):
        return self.face_adj_closure(P, [self.fid[d] for d in P])

    def right_faces(self, P):
        return self.face_adj_closure(P, [self.fid[d ^ 1] for d in P])

    def side_darts(self, P, left):
        Fs = self.left_faces(P) if left else self.right_faces(P)
        Pset = set(P)
        return {d for d in range(self.D) if d in Pset or (d ^ 1) in Pset or self.fid[d] in Fs or self.fid[d ^ 1] in Fs}

    def restrict(self, S, outer_marker_darts):
        """IsRestriction: first-return rotation to S.  Returns PMap with the marked outer face = face of the given darts
        (all must lie in one face) and the old->new dart index map."""
        S = sorted(S)
        Sset = set(S)
        assert all((d ^ 1) in Sset for d in S)
        rot2 = {}
        for d in S:
            x = self.sigma[d]
            k = 1
            while x not in Sset:
                x = self.sigma[x]
                k += 1
                assert k <= self.D + 1
            rot2[d] = x
        assert sorted(rot2.values()) == S, "first return is not a bijection"
        invrot = {v: k for k, v in rot2.items()}
        edges = sorted({d >> 1 for d in S})
        eidx = {e: i for i, e in enumerate(edges)}
        new = {d: 2 * eidx[d >> 1] + (d & 1) for d in S}
        phi2 = [None] * (2 * len(edges))
        for d in S:
            phi2[new[d]] = new[invrot[d ^ 1]]        # faceSucc = rot^{-1} o edgeInv
        # faces of the restriction
        cyc = perm_cycles(phi2)
        fidn = {}
        for i, c in enumerate(cyc):
            for d in c:
                fidn[d] = i
        marks = {fidn[new[d]] for d in outer_marker_darts}
        assert len(marks) == 1, "marker darts not in one face of the restriction"
        fo = marks.pop()
        outer = [d for d in range(len(phi2)) if fidn[d] == fo]
        pm2 = PMap(phi2, [d % 2 == 0 for d in range(len(phi2))], outer)
        return pm2, new, fidn, fo


def frozen_geodesic_check(info, fr, kind):
    """IsXDPGeodesic literal: P forward-dart path from source to sink of XDP length. Compare leftmost/rightmost."""
    h, Ds, Dt, geods = info.xdp(kind)
    res = {}
    for side in ("left", "right"):
        cands = []
        for Pe in geods:
            P = [2 * e for e in Pe]
            region = fr.side_darts(P, left=(side == "right"))     # leftmost: all Q in SideDarts P false (right side)
            if all((2 * e) in region for Q in geods for e in Q):
                cands.append(Pe)
        assert len(cands) == 1, "literal IsLeftmost/IsRightmost: %d candidates" % len(cands)
        assert cands[0] == extreme_geodesic_greedy(info, kind, side), "literal != greedy"
        res[side] = cands[0]
    return h, res, geods


def face_type_counts(pm_faces_cycles, fwd_of, outer_fid, fid_of):
    out = Counter()
    for i, c in enumerate(pm_faces_cycles):
        if i == outer_fid:
            continue
        a = sum(1 for d in c if not fwd_of(d))
        b = sum(1 for d in c if fwd_of(d))
        out[(a, b)] += 1
    return out


def main():
    tables, _ = kmsw.cone_tables(NMAX)
    maps = collect_maps(tables, NMAX)
    st = Counter()
    for (n, l, r, code, pm, types) in maps:
        info = Info(pm)
        fr = Frozen(pm)
        # ---------- (A) frozen sides for EVERY simple source-sink path: disjoint, covering, equal to the node-BFS region
        allpaths = []

        def dfs(v, path):
            if v == info.sink:
                allpaths.append(tuple(path))
                return
            for e in info.out[v]:
                path.append(e)
                dfs(info.head[e], path)
                path.pop()
        dfs(info.source, [])
        for Pe in allpaths:
            P = [2 * e for e in Pe]
            LF, RF = fr.left_faces(P), fr.right_faces(P)
            inner = {q for q in range(fr.nfaces) if q != fr.fo}
            assert not (LF & RF), "LeftFaces and RightFaces overlap"
            assert LF | RF == inner, "a non-outer face is on neither side (L-conn fails)"
            Ln, Rn = G.classify(info, Pe)
            # node BFS nodes: face index in info.node (inner faces by cycle index, EL/ER for outer darts)
            assert {q for q in Ln if q >= 0} == LF and {q for q in Rn if q >= 0} == RF, "frozen LeftFaces != node-BFS region"
            st["paths(all simple s-t)"] += 1
        # ---------- (B) per XDP kind: literal leftmost/rightmost; restriction; class membership; weights
        for kind in ("LDP", "SDP"):
            h, res, geods = frozen_geodesic_check(info, fr, kind)
            st["literal leftmost/rightmost unique & = greedy"] += 2
            for side in ("left", "right"):
                Pe = res[side]
                P = [2 * e for e in Pe]
                SL = fr.side_darts(P, True)
                SR = fr.side_darts(P, False)
                # left part: marker = edgeInv of P darts
                mL, newL, fidL, foL = fr.restrict(SL, [d ^ 1 for d in P])
                mR, newR, fidR, foR = fr.restrict(SR, P)
                cutL, cutR = cut(info, Pe)
                assert mL.canonical() == cutL.canonical(), "IsRestriction(left) != cut"
                assert mR.canonical() == cutR.canonical(), "IsRestriction(right) != cut"
                iL, iR = Info(mL), Info(mR)
                iL.check_bipolar()
                iR.check_bipolar()
                assert (len(iL.UL), len(iL.LR)) == (l, h) and (len(iR.UL), len(iR.LR)) == (h, r)
                # frozen leftLen / rightLen: present forward / backward darts on the outer face
                assert sum(1 for d in mL.outer if d % 2 == 0) == l and sum(1 for d in mL.outer if d % 2 == 1) == h
                assert sum(1 for d in mR.outer if d % 2 == 0) == h and sum(1 for d in mR.outer if d % 2 == 1) == r
                # (2.19) darts / (2.20) frozen faceCount additivity
                assert (len(SL) + len(SR)) // 2 - h == n, "edge count (2.19)"
                assert len(SL & SR) == 2 * h, "S_L cap S_R is exactly the seam"
                assert (SL | SR) == set(range(fr.D)), "S_L cup S_R covers all darts"
                tM = face_type_counts(fr.faces, lambda d: d % 2 == 0, fr.fo, None)
                tL = face_type_counts(perm_cycles(mL.phi), lambda d: d % 2 == 0, fidL_outer(mL), None)
                tR = face_type_counts(perm_cycles(mR.phi), lambda d: d % 2 == 0, fidL_outer(mR), None)
                assert tM == tL + tR, "faceCount additivity with frozen faceType"
                st["restriction=cut, classes, (2.19),(2.20) frozen [kind x side x map]"] += 1
    print("PASS frozen-definition check, maps with <= %d edges: %d maps" % (NMAX, len(maps)))
    for k, v in sorted(st.items()):
        print("   %-80s %d" % (k, v))


def fidL_outer(pm):
    cyc = perm_cycles(pm.phi)
    for i, c in enumerate(cyc):
        if c[0] in pm.outer:
            return i
    raise AssertionError


if __name__ == "__main__":
    main()
```

## Appendix B: `strad.py` (evidence N4)

```python
import sys, random
sys.path.insert(0,"/home/ewain/bipolar-busemann/tools/ref")
import kmsw, geodesic as G
from kmsw import STEP_E
rng=random.Random(3); alpha=kmsw.steps_upto(3)
cnt=dict(edges=0,dict_ok=0,strad_checked=0,strad_in_path=0,violations=0)
for trial in range(200):
    T=rng.randint(40,70)
    xi={t:(STEP_E if rng.random()<0.45 else rng.choice(alpha)) for t in range(-T,T+1)}
    big=kmsw.Stage.initial(-T,True)
    stg={-T:big}
    for t in range(-T+1,T+1):
        big=big.step(xi[t]); stg[t]=big
    fb=G.face_boundaries(big)             # t -> (rb, lb, lam)
    tm=lambda e: big.E[e][4]
    jL={}; jR={}
    for t,(rb,lb,lam) in fb.items():
        for e in rb: jL[e]=t
        for e in lb: jR[e]=t
    # path_n: UL(m_{-T,n}) edges + LR(m_{n,T}) edges (as times)
    for n in rng.sample(range(-8,9),3):
        mid=stg[n]
        ul=set(mid.UL[i] for i in range(len(mid.UL)))   # ids in big map = same ids (same run)
        ulT={tm(e) for e in ul if big.E[e][4] is not None}
        small=kmsw.run_walk([xi[t] for t in range(n+1,T+1)],True,n)
        lrT={small.E[e][4] for e in small.LR}
        path=ulT|lrT
        for e,(tl,hd,mis,ml,tlab) in enumerate(big.E):
            if tlab is None or abs(tlab)>12: continue
            t=tlab
            cnt['edges']+=1
            l=jL.get(e); r=jR.get(e)
            if l is not None and r is not None:
                assert r<=t<l,(r,t,l)
                cnt['dict_ok']+=1
                st=(r<=n<l)
                cnt['strad_checked']+=1
                assert st==(t in path),(t,n,r,l,st)
                cnt['strad_in_path']+=st
print(cnt)
```
