# Survey A: combinatorial / planar-map side of DLQG1 (for the BGW general-face paper)

Repo: `~/ext-src/dlqg1` @5c4602b. Paths below are relative to `~/ext-src/dlqg1/DirectedDistances/` unless noted.
Whole library: 2768 modules, 873,113 lines (KMSW/ 606 files 208k; PaperProofs/ 1144 files 355k; PlanarMap/ 438 files 174k;
Probability 30k; RandomWalk 43k; Recursive 47k; Paper/ 98 thin wrappers 7k).
Method for closure sizes: `tools/closure/base_closure.py` (copy of the earlier survey's `closure.py`) + `tools/closure/cl2.py`: follow
`import`/`public import` lines recursively inside `DirectedDistances.*`, sum `wc -l`. Mathlib not counted. Nothing was compiled; no proof was
audited line by line. Statements quoted below were read from source. Earlier survey `~/directed-distance-ust/review/M0-dlqg1-api.md` A/C not repeated.

## 0. Headline findings

1. DLQG1's KMSW layer is a **3-step, triangle-only** development. The one genuinely generic part of the *state machine* is the record `State`
   (`KMSW/BoundaryDynamics.lean:26`) with the four boundary lists; everything built on top (`kmswStepOfStep`, rotation tables, planarity invariants, inverse,
   boundary lemma, Hat/Primed/Quadrant simulation) has the three step cases hard-wired.
2. **Face-degree-generic finite carrier already exists**: `BipolarMapWithBoundaryBase D ℓ r` (`PlanarMap/FiniteBipolarBoundary.lean:26`) has NO degree-3
   field; `BipolarTriangulationWithBoundaryBase` (`PlanarMap/GeneralBipolarBoundary.lean:19`) is the same plus `innerFacesDegreeThree`. But only ~12 files
   use the generic one (3-path/XDP extremal-connector material). The classes, isomorphism notion, Boltzmann space, cut/glue, mirror-on-classes and the whole KMSW bijection
   are all stated on the **triangulation** carrier. Re-targeting them = edits (not imports).
3. The local-limit machinery splits cleanly: `Probability/BSLocalCriterion*.lean` (436+136+66 lines, Mathlib-only, fully generic "ball classes ⇒ law convergence")
   is importable for free. The BG25 Prop 3.9 proof itself (closure 1783 modules / 586k lines = 67% of the library) is not.
4. BG25's finite→infinite convergence is NOT a conditioned-walk local limit/LDP. It is: (a) a hand-built padding/bridge **subexponential lower bound**
   `exp(-εn) ≤ P[admissible]` (`PaperProofs/Section3/UIBOTSubexponentialConditioning.lean:230`), (b) **finite-alphabet Hoeffding** for empirical frequencies of
   root-window patterns of the iid uniform walk (`Probability/FiniteAlphabetHoeffding.lean:28`), (c) a deterministic "ball determined by window" capture comparison, (d) `BSLocalCriterion`.
   Same architecture as the new paper's Appendix A (exp(-c n^α) lower bound + concentration), but the alphabet is `Fin 3`.
5. Reflection (BG25 Prop 5.9) = **finite map-level mirror equivalence + local limit + continuity of mirror**, i.e. exactly the proof of the new Lemma 2.14. A generic
   `CombinatorialMap.mirror` / `DirectedMapWithMissing.mirror` and a generic "limit of mirror-invariant laws is mirror-invariant" lemma exist. This is the best-matching reusable pattern.
6. BG25 Prop 5.1 independence (hat-map ⟂ primed-map) is proved at **walk-code level** by a deterministic splitting/interleaving of the 3-letter code stream and a
   Pitman flip (`RandomWalk/QuadrantSplit.lean` 1903 lines, `PitmanCodes.lean`), then lifted to maps by a ~41k-line simulation (Hat*/Primed*/QuadKMSW*/Mhat*/FlowLine*). Nothing of this transfers; the new paper's reflection route avoids it.

---

## 1. KMSW procedure carrier

### 1.1 Objects (file:line)
* `KMSW/Walk.lean` (215 lines): `inductive Step | down | left | up` with `dx,dy` giving (1,-1), (-1,0), (0,1); words, `horizontal`, `vertical`, `InQuadrantFrom`. 3 constructors only.
* `KMSW/BoundaryDynamics.lean` (367 lines; closure 7 modules/1845 lines, incl. 5 `RandomWalk` modules because `kmswCodeStep_coordinates` imports `lazyTwoDimensionalStep`):
```lean
structure State where            -- l.26
  nextVertex : ℕ
  nextEdge : ℕ
  west : ℕ → ℕ
  east : ℕ → ℕ
  present : ℕ → Bool            -- false = missing edge
  triangles : List (ℕ × ℕ × ℕ)  -- old active, new active, third side  (TRIANGLE-SPECIFIC)
  active : ℕ
  UL : List ℕ    UR : List ℕ    LL : List ℕ    LR : List ℕ
@[expose] def kmswInit : State                                   -- l.40
@[expose] def State.addEdge (s : State) (a b : ℕ) (p : Bool) : State   -- l.55
@[expose] def kmswCodeStep (c : Fin 3) : Step                    -- l.64
@[expose] def kmswStepOfStep (s : State) : Step → State          -- l.81, 3 match arms
@[expose] def kmswStep (s : State) (c : Fin 3) : State
@[expose] def kmswStage (w : ℕ → Fin 3) : ℕ → State             -- l.129
@[expose] def L / R / runningMin / minL / minR
```
  Edge and vertex ids are naturals in creation order; edges carry geometric west/east endpoint ids even when missing; orientation is implicit (west→east).
  `.down` = step (1,-1): pop `UR` head if nonempty (activate missing edge) else new edge from `east active` to a fresh vertex; `.left` = (-1,0): pair with `UL.dropLast.reverse` head
  or, if none, new missing edge on `LL`; `.up` = (0,1): add new edge + missing edge, push onto `UR`. These are exactly the (x,y)=(1,0) and (0,1) instances of the new paper's Def 2.3(2)(a)/(b).
* Rotation system: `KMSW/StageRotation.lean` (378 lines): `abbrev StageDart (k) := Fin k × Bool` (false=west dart, true=east dart), `edgeFlip`, `StageRotation.step` (l.233) with five
  branches via `PlanarMap/PermutationSplice.lean` (399 lines, generic `insertAfter/insertBefore/optionExtend` on `Equiv.Perm`), `stageRot` (recursion), `kmswMap w n : CombinatorialMap (StageDart (kmswStage w n).nextEdge)` (l.360).
* Directed map with missing edges: `KMSW/StageDirectedMap.lean:170 kmswDirectedMap`, `KMSW/StageOuterCycle.lean:36 kmswStageDirectedMap w n : DirectedMapWithMissing (StageDart ..)`,
  `kmswStageDirectedMap_isAcyclic`, `kmswMap_isPlanar` (l.~52 of StageOuterCycle).
* Planarity/invariants: outer-face word `stageOuterWord` with `faceSucc d = (stageOuterWord w n).formPerm d` (`StageOuterWord.lean` 280, `StageOuterWordSucc.lean` 871, `StageOuterWordSuccAlloc.lean` 1437 lines), triangle faces `stageTriangle_isFace` (`FaceSucc3Cycle`), triangle dart tables `StageTriangleDarts.lean` 467, `StageTriangle*` ~1.6k, `StagePlanar.lean` 122.
  All 46 `KMSW/Stage*.lean` files: 17,719 lines.
* Statement of the whole thing: `Paper/Section3/KMSWDefinition.lean` `def_kmsw (w : ℕ → Fin 3) (n : ℕ)` (167 lines, lists the 5 update cases and the stage invariants).

### 1.2 Fin 3 / triangle dependence
* `State` fields: `triangles` is the only triangle-specific field; `UL/UR/LL/LR/west/east/present/active` are step-agnostic. `State.addEdge`, `kmswInit` generic.
* Hard-wired: `Step` (3 ctors), `kmswStepOfStep` (3 arms; `left` and `up` hard-code one face edge per step), `kmswStep`/`kmswStage` take `Fin 3`, `StageRotation.step`, every file in `Stage*`, `Monotone*`, `Infinite*`, `WholePlane*` is parameterised by `w : ℕ → Fin 3`.
* There is **no step-type parameter or generic face list**: no `Step := ℕ × ℕ`-style abstraction. For the BGW steps (−x,y) one needs: a stack pop of x UL-edges (or s<x then x−s fresh missing LL edges),
  a new left chain of y+1 edges (y missing, pushed onto UR), faces recorded as (left,right) boundary darts of length y+1, x+1. The existing `State` can be reused as a pattern; new `step`, new rotation splice (a face with 2 chains is a generalisation of `leftExisting/leftFresh/up/pendant` in StageRotation), new invariants.
* Genuinely reusable pattern pieces: `PermutationSplice` (generic perm surgery), the "disjoint-summand + `allocation` transport to creation-order ids" trick (StageRotation l.~40), `resize` casts.

### 1.3 How a stage becomes a plane map
Three levels, all stage-indexed:
1. combinatorial: `kmswMap` (above), `DirectedMapWithMissing` `kmswStageDirectedMap`; face = `faceSucc`-orbit; outer face = word `UL ++ UR ++ LR.reverse ++ LL.reverse` (checked by `kmsw_bdy`).
2. geometric: `KMSW/KMSWStageDrawing.lean` (167): `StageDrawing w n := PLDrawing (StageDart ..) (Fin nextVertex) (edgeFlip _) (stageRot w n) (stageVertex w n)`; `PLDrawing` is a polyline drawing record
   (`PlanarMap/PlaneRealization.lean:121`, 252 lines, generic over `D V flip rot vert`). **Caveat**: `PlaneRealization` imports `KMSW.LimitExternalFace`, so its closure is 133 modules / 33k lines incl. `RandomWalk.PitmanCodes`: not a clean import.
   `StageExtends` (l.55), geometry induction `KMSWStageGeometryInduction.lean` 274, limit drawing `monotoneFamilyDrawing` (`KMSW/MonotoneStageFamily.lean:83`; whole `Monotone*` 44 files 22,536 lines; closure of `MonotoneStepAll` 376 modules/137k).
3. abstract plane map: `PlanarMap/GeneralPlaneMap.lean` (`PlaneGraphDrawing`, `DirectedPlaneMap`, `DirectedPlaneMapWithMissing`; closure 3 modules/851 lines, imports only Mathlib + `FiniteAcyclicPoles`). Generic over faces; `sideDegree`, `faceDegree` exist; `IsBipolar` there has no degree condition, triangulation is the add-on `IsBipolarTriangulationBySides` (`Paper/Section1/BipolarDefinition.lean`).

Size of the layer that would be replaced: `BoundaryDynamics` + `Stage*` (+ boundary-records `BoundaryRecordsUL/Missing` 1.3k, `StageStackInvariantUL/UR`) ≈ 20k lines, closure of `StageOuterCycle` = 49 modules / 15.6k lines
(KMSW 22 mods/10.8k, PlanarMap 3/1.1k, RandomWalk 23/3.5k, Probability 1/0.3k). The drawing/limit layer on top is another ~45k+ lines (not needed if BGW works combinatorially, but the infinite plane map in the paper is topological).

## 2. KMSW bijection (BG25 Thm 3.5, Def 3.7)

* Statement: `Paper/Section3/KMSW.lean` `theorem kmsw (ℓ r n : ℕ) (_hℓ : 1 ≤ ℓ) (_hr : 1 ≤ r) (hn : 1 ≤ n) : Function.Bijective (@kmswToMapIsoClass ℓ r n hn)`, provider `PaperProofs/SourceResults/KMSW.lean` → `KMSW/KMSWProcedureReading.lean:34 thm_kmsw_procedureReading` (62 lines).
* Domain: `KMSWWalkClass ℓ r n := {c : Fin (n-1) → Fin 3 // KMSWWalkAdmissible ℓ r n c}` (`KMSW/FiniteWalkClass.lean:37-55`): endpoint (ℓ-1, -r+1), quadrant `[0,∞) × [-r+1,∞)` at all times. Same shape as the new Thm 2.5 once `Fin 3` is replaced by words over I.
* Codomain: `KMSWMapIsoClass ℓ r n := Quotient (KMSWMapRep.isoSetoid ℓ r n)` (`PlanarMap/KMSWMapIsoClass.lean:700`) with
```lean
structure KMSWMapRep (ℓ r n : ℕ) where            -- l.676
  dartCount : ℕ
  B : BipolarTriangulationWithBoundaryBase (Fin dartCount) ℓ r
  edges : B.map.toCombinatorialMap.numEdges = n
```
  Isomorphism: `BipolarBoundaryBaseIso B B'` (`PlanarMap/BipolarBoundaryBaseIso.lean:88`): dart bijection commuting with `rot`, `edgeInv`, preserving `tail`, `missing`, `IsOuter`, source/sink, and the **ordered** left/right dart lists; outer-face representative word forgotten. Unrooted, orientation-preserving. `KMSWMapIsoClass.finite` at l.1211. Edge-labelled, vertex-labelled data are NOT part of the class; classes are over dart types `Fin (2n)`.
  Face-degree genericity: **no** — `innerFacesDegreeThree` in the carrier; used (as hypothesis field) in 24 files, concentrated in `BipolarInnerFaceShape` (1047), `FiniteBipolarInnerSwitch`, `FiniteBipolarIncomingInterval`, `BipolarPeano*`, `PlanarPathCut*Faces/Outer`, `BdyReverse*`, `MirrorMap` (`mirror_innerFacesDegreeThree`).
* Forward map: `KMSW/KMSWForwardClass.lean:105 kmswToMapIsoClass` (via `kmswWalkClassRep`, built from `kmswWalkClassBase` `FiniteWalkClassCarrier.lean:883`, 923 lines, proves each stage is a `BipolarTriangulationWithBoundaryBase` with the right boundary lengths).
* Injectivity: `kmswWalkClassBase_iso_injective` (`KMSWForwardClass.lean:79`) by recovering the walk from the map: `PlanarMap/BipolarInverseWalk.lean:25 bipolarInverseWalk` (Def 3.7), based on canonical UL/LR trees (`BipolarCanonicalTrees` 648, `BipolarParentTrees` 393) and Peano contour order (`BipolarPeanoContour` 717, `FirstVisit` 437, `Increment` 453, `Configuration` 672). Key step lemma `bipolarInverseWalk_step_mem` (`KMSWInverseCode.lean`): step ∈ `{(-1,0),(0,1),(1,-1)}` – triangle-specific (derived from `BipolarInnerFaceShape`: an inner triangle has 2 edges on one side, 1 on the other).
* Surjectivity: `KMSWPeanoPrefixExistsFinal ℓ r n := ∀ R : KMSWMapRep ℓ r n, Nonempty (KMSWPeanoPrefixEmbedding R.B (kmswRepInverseWalkClass R) (n-1) _)` (`KMSW/KMSWProcedureBijection.lean`), discharged in `KMSWPeanoPrefixInduction.lean:96` (13 `KMSWPeano*` files, 7,550 lines: prefix induction with Climb/Descend/Rotate/Fresh cases = the 3 step shapes). Inverse class map `kmswClassInverseWalkClass` (`KMSWInverseClass.lean:24`).
* Size: closure of `thm_kmsw_procedureReading` = 307 modules / 106,202 lines: KMSW 157/61.7k, PlanarMap 48/22.6k, PaperProofs 7/3.3k, RandomWalk 80/16.5k (mostly pulled in by `FiniteWalkClass` for `integrateCodes`/lazy walk), Probability 8/1.1k, DirectedPath 7/1.0k.
  Map-only part (`PlanarMap.KMSWMapIsoClass` + `BipolarBoundaryBaseIso`): 24 modules/10.1k lines (clean: PlanarMap + DirectedPath only); `PlanarMap.GeneralBipolarBoundary` 6 modules/1.6k; `FiniteBipolarBoundary` 7/1.9k; `CombinatorialMap` 1 module/490 lines; `MirrorMap` 5/1.8k.
* Finite carrier for "all bipolar maps with boundary (ℓ,r)": `BipolarMapWithBoundaryBase D ℓ r` is face-degree generic (fields: `map : DirectedMapWithMissing D`, `noMissingDarts`, `planar`, `acyclic`, unique `source/sink` (+`_unique`), `left_length_pos/right_length_pos`, `outerWord`, `leftPath/rightPath : SimpleDirectedDartPath map source sink ℓ/r`, `outerSplit : FourArcsWitness ..`). But NO iso class, NO `BipolarBoundaryBaseIso`-analog, NO face-type statistics (`f_{a,b}`), and no proof that its inner faces have the two-directed-path shape. A BGW library would need: `BipolarMapWithBoundaryBase` iso, class quotient, inner-face (left a / right b) structure, then the bijection from scratch.
* Not triangle-specific and reusable as pattern: the overall proof architecture (forward = stage induction preserving invariants; injective = peel/recover; surjective = contour-order induction), `KMSWMapIsoClass.finite` (finiteness of classes).

## 3. Boundary lemma (BG25 Lemma 3.6) and infinite KMSW map (Lemma 3.10)

* Lemma 3.6: `Paper/Section3/KMSWBoundary.lean` `theorem kmsw_bdy (w : ℕ → Fin 3) (n : ℕ)` (168 lines): equalities of lists
  `(kmswStage w n).LL.reverse = ((List.range (n+1)).filter (fun m => decide (0 < m ∧ ∀ j < m, L w m < L w j))).map (kmswLLCreatedEdge w)`,
  `LR = ((range (n+1)).filter (∀ j<m, R w m < R w j)).map (act w)`, `UL = ((range (n+1)).filter (∀ j, m+1 ≤ j ≤ n → L w m + 1 ≤ L w j)).map (act w)`,
  `UR.reverse = ((range (n+1)).filter (0<m≤n ∧ ∀ j, m ≤ j ≤ n → R w (m-1)+1 ≤ R w j)).map (kmswURCreatedEdge w)`, plus outer-word, dart-finset and cardinalities `|UL| = L n − minL n + 1` etc.
  Proof files: `BoundaryRecordsUL` (553), `BoundaryRecordsMissing` (727), `BoundaryLabelling`, `BoundaryEnumeration` (828), `KMSWBoundaryPrefix*` (4 files ~1050), `StageStackInvariantUL/UR`, all by stage induction on the `State` lists (so they use only `State` + step case split; the list arithmetic is "pattern", rewrite per new step rule).
  `act w m` = active edge after m steps, `kmswLLCreatedEdge`, `kmswURCreatedEdge` = ids created by the m-th step.
* Infinite map: carrier is **not** a map structure but id-quotients over a bi-infinite code `W : ℤ → Fin 3`:
  `KMSW/KMSWWholePlaneColimit.lean` (286 lines; closure 82 mods/25k lines): `shiftedStream W N : ℕ → Fin 3 := fun i => W (i - N)`; transitions `wholePlaneEdgeTrans/VertexTrans W N N' h := kmswWindowEdgeMapInf (shiftedStream W N') (N'-N)` (embedding of the N-window's ids into the N'-window's, from `KMSWWindowInfiniteMaps`/`KMSWShift*` 4.1k lines);
  `WholePlaneEdge W := Quotient (wholePlaneEdgeSetoid W)` on `Σ _ : ℕ, ℕ`, `WholePlaneVertex W`, `wholePlaneEdgeι W N e`, `wholePlaneEdgeWest/East`. So an infinite edge = (window index, local id) modulo shifting; vertices likewise. Colimit of stage maps along time shifts N → N'.
  Rotation is a **hypothesis structure** `WholePlaneRotationHypothesis W` (`KMSW/KMSWWholePlaneRotation.lean`), a.e. proved by `WholePlaneRotationAE`. Present/missing: `wholePlaneEdgePresent`. Faces/drawings: `WholePlanePastGlueDrawing.glueDrawing` (`WholePlanePastGlue*` 8 files) gluing the future map and the time-reversed past map along a seam; `WholePlane*` 58 files/15.7k lines, `KMSWWholePlane*` 5 files/1.2k.
* Paths: infinite paths are compatible families of finite quiver paths: `structure InfinitePresentPath (w : ℕ → Fin 3) (start : PresentVertex w)` (`KMSW/InfiniteGeodesic.lean:989`; fields `edge : ℕ → ℕ`, `initial : (N : ℕ) → (v : PresentVertex w) × Path start v`, `prefix_length`, `prefix_edges`), `kmswRightmostPath` (`RightmostCoalescenceM0.lean:190`), `WholePlaneRightmostRay W H` / `M0CutLeftmostChain W H v`, with predicates `wholePlaneRightmostOutgoingAt W H v e`, `wholePlaneLeftmostIncomingAt W H v e` (rotation-based: first/last outgoing/incoming edge in cyclic order at v).
  Lemma 3.10 (`Paper/Section3/UIBOTBoundary.lean`, `lem_uibot_bdy`): ∀ᵐ W, ∀ n : ℤ, ∃ rotation hypothesis `H`, a `WholePlaneRightmostRay P` from `east λ`, a `M0CutLeftmostChain Q` into `west λ` with `incl '' kmswRunBoundaryEdges w = {lam} ∪ range P.edge ∪ range Q.edge`, present/missing characterisation, uniqueness of rays and coalescence of rightmost rays from boundary vertices. (BG25 3.10's "every boundary vertex has an outgoing edge" is false for BGW, cf. paper Remark 2.12, so this lemma statement must change.)
* Future-map / "left of a path": `Paper.Section1.defn_future_map` (`Paper/Section1/FutureMap.lean`, 72 lines) expresses `M_{0,∞}` as `M0CutData W H h hLL` (`KMSW/M0CutData.lean:16`: `betaR`, `betaL`, derived `seam`, `edges`, `darts`, `missing`, `tail`) = a *set* of whole-plane edges/darts cut out by `seam`, with `m0CutLeftVertices W H seam`. Everything is encoded by predicates on `WholePlaneEdge W`, not by a standalone map type.
  Finite analogue (cut a finite bipolar triangulation along a geodesic): `PlanarMap/PlanarPathCut*` (39 files, 21.5k lines) / `PlanarPathGlue*` (carrier = triangulation base).
* Generic vs not: `DirectedPath/*` quiver `sdp/ldp/Reachable`, Mathlib `Quiver.Path` are generic. The `State`-list stack discipline is a pattern. Whole-plane colimit construction is parametric in "kmswWindowEdgeMapInf" (the per-window id embedding), so the *colimit-over-shifts idea* ports; the instance does not.

## 4. Boltzmann law + conditional independence (BG25 Def 3.14 / Lemma 3.11 / Lemma 3.15)

* Carrier (`PlanarMap/FiniteBoltzmannMapLaw.lean`, 327 lines; closure 30 modules/13.2k lines, PlanarMap only, clean of KMSW/RandomWalk):
  `@[expose] noncomputable def BoltzmannSpace (ℓ r : ℕ) := Σ n : ℕ, KMSWMapIsoClass ℓ r n` (l.22), `MeasurableSpace := ⊤`, `Encodable`, `boltzmannWeight ω = (1/3)^ω.1`, `boltzmannPartition`, `boltzmannLaw ℓ r (h0 : _ ≠ 0) (htop : _ ≠ ⊤)` (l.74), `boltzmannFiber x s`.
  Weight is the triangle special case (every inner face weight 1/3 per edge); BGW weights are Π ω_{a,b}^{f_{a,b}(m)} so need face-type counting functions on classes.
* Cut/glue (Lemma 3.15, `Paper/Section3/LRInd.lean` → `PlanarMap/LRIndConcrete.lean:25 lem_lr_ind`; `LRIndClassEquiv.lean:24 structure LRCutGlueRepData (x : XDP) (ℓ s r : ℕ)` with fields `glue`, `glue_edges` (a+b−s+s=a+b), `glue_iso`, `glue_len`, `cutL`, `cutR`, `cut_iso`, `cutL_ML`, `cutR_MR`, `cut_edges` (cutL + cutR = n+s), `cut_glue`, `glue_cut`; concrete data `LRIndConcreteData.lean:69 lrCutGlueRepData x ℓ s r`; classes `IsMLRepresentative/IsMRRepresentative x` (`LRIndClassPredicates.lean:34,42`): "right boundary is the unique XDP geodesic" / "left boundary is an XDP geodesic"; Boltzmann-space predicates `IsML x ω`, `IsMR x ω` (l.282,287), `lrCutLeftClass/lrCutRightClass` (`LRIndFinal.lean:43,53`).
  Actual cut/glue geometry = `PlanarPathCut*/PlanarPathGlue*` (≈21.5k lines): cut the map along the leftmost XDP geodesic into two halves (`PlanarPathCutHalves`, `…LeftBase`, `…RightBase`, `…Separation` 1554, `…LeftmostRegion` 1246, `PlanarPathGlueBase` 2060).
* Faces-degree genericity: the data lives on `KMSWMapRep`/`BipolarTriangulationWithBoundaryBase`; the cut/glue arguments are mostly topological (paths, seams, rotation systems); the triangle hypothesis appears in ~12 of the 39 PlanarPathCut/Glue files (preserve `innerFacesDegreeThree` for the halves, `PlanarPathGlueBase` 4 hits). A port to `BipolarMapWithBoundaryBase` is conceptually small per file, but mechanically touches every carrier-typed signature (carrier names appear ~500 times in these files). Not importable as is.
* **Directly reusable generic piece**: `PlanarMap/LRIndFactorization.lean` (538 lines), `normalizedWeightLaw (w : A → ℝ≥0∞) : Measure A` (l.36), `normalizedWeightLaw_equiv_prod (wA wB wF) (e : A × B ≃ F) (c) … (hweight : ∀ a b, wF (e (a,b)) = c * wA a * wB b) : normalizedWeightLaw wF = ((normalizedWeightLaw wA).prod (normalizedWeightLaw wB)).map e` (l.43), `normalizedWeightLaw_subtype_map_cond` (l.196), `boltzmannLaw_cond_fiber_IndepFun` (l.404). The first three are carrier-free (countable types, ENNReal weights) but file closure is 32 modules/14.0k lines (imports the triangulation carriers). Verdict: copy the ~150-line abstract lemma, don't import.
* Lemma 3.11 (`Paper/Section3/KMSWBoltzmann.lean`, `kmsw_boltzmann r hr : (iidCodeMeasure[|boltzmannEvent r]).map (stoppedMap r hr) = (rightBoltzmannLaw r _ _).map some`): stopped-walk law, `KMSW/Stopped*` 7 files 2.2k lines, `Boltzmann*` 8 files 1.4k lines (`BoltzmannRightLaw`, `BoltzmannPartitionLR`, `BoltzmannMarkedRightLaw`). Closure 315 modules/108k lines. Uses the weight/walk dictionary (1/3)^n vs uniform steps; for BGW the dictionary is eq. (2.4)-(2.6) of the paper (product of ν over steps = c^{n-1} Π ω^{f}), i.e. new proof, same shape.

## 5. Local limit (BG25 Def 3.8 / Prop 3.9) and reflection (Prop 5.9)

### 5.1 Topology / generic tools
* `Probability/BSLocalCriterion.lean` (436 lines, imports Mathlib only; closure 1 module). Setting: `variable {X : Type*} {C : ℕ → Type*} (b : ∀ r, X → C r)`; `localClassTopology b` (generated by cylinders `b r ⁻¹' {c}`), `isTopologicalBasis_localCylinders`, `borel_localClassTopology`, `secondCountable_localClassTopology`, `continuous_localClass`, `tendsto_localCylinder_of_tendsto`, and
```lean
theorem tendsto_iff_localCylinder [∀ r, Countable (C r)] (hcompat : ∀ r x y, b (r+1) x = b (r+1) y → b r x = b r y) :
  letI := localClassTopology b; letI := borel X; letI : BorelSpace X := ⟨rfl⟩
  ∀ {ι} {L : Filter ι} [L.IsCountablyGenerated] {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto μs L (𝓝 μ) ↔ ∀ r c, Tendsto (fun i => μs i (b r ⁻¹' {c})) L (𝓝 (μ (b r ⁻¹' {c})))
```
  plus `tendsto_localClass_uniform` (TV at fixed radius), `localClassEDist` ultrametric. `BSLocalCriterionSubspace.lean` (136; `tendsto_of_localCylinder_subspace`), `BSLocalCylinderMeasurable.lean` (66; `measurable_to_localClass_iff`, `measurable_of_localClass_comp_eq`: measurability of g into X ⇔ measurability of each ball-class fiber). All clean; IMPORT these.
* `Probability/LawInvarianceLimit.lean:` `map_eq_of_tendsto_of_map_eq (hm : Continuous m) (hT2 : T2Space (ProbabilityMeasure X)) (hlim : Tendsto μs atTop (𝓝 μ)) (hinv : ∀ n, (μs n).map m = μs n) : μ.map m = μ` (generic, 10 lines) but the FILE's closure is 524 modules/171k lines. Copy the lemma.
* Geometric carrier of BG25 Def 3.8: `D39GeomRootedMapClass := Quotient d39DomainSetoid` (`PaperProofs/Section3/D39GeometricClassSpace.lean:52`), pseudo-emetric ultrametric; 130 `PlanarMap/D39*` files (50.8k lines); 53 files declare `local instance … := borel D39GeomRootedMapClass.{0}`. Combinatorial carrier `RootedLocallyFiniteMap` / `RootedLocallyFinitePlanarMap` (`PlanarMap/RootedLocallyFiniteMap.lean`, fields `D : Type, countableD, rot, edgeInv, edgeInv_invol, edgeInv_ne, missing, tail, root …`, no degree condition; 7 modules/2.1k lines) with faced-ball topology `bsLocalDistanceTopologyGeneric rootedLocallyFiniteFacedBallSystem` (`PaperProofs/Section3/BSTopologyGeneric*.lean`) – generic but `RootedLocallyFiniteBall` imports `KMSWStageFramedBall` so closure = 381 modules/127k lines. For maps without missing edges (as in new Prop 2.11) the combinatorial route avoids PL drawings.

### 5.2 How BG25 Prop 3.9 was proved (finite→infinite)
Statement `Paper/Section3/UIBOTLocalLimit.lean` `prop_kmsw_uibot`: ∃ measurable `F : (ℤ → Fin 3) → D39GeomRootedMapClass` and `μ = wholePlaneIIDCodeMeasure.map F` such that for fixed ℓ,ρ>0 and any `ns → ∞` with nonempty classes `uibotFiniteSourceEdgeProbabilityLaw ℓ ρ (ns k) → μ`, and any weak limit equals μ. Fixed boundary lengths, uniform edge root.
Proof ingredients (all in `PaperProofs/Section3/UIBOT*`, closure of the provider 1783 modules/586k lines):
1. exact bijection (Thm 3.5) turns the uniform finite map into the uniform admissible word `uibotFiniteIIDWordLaw n [| KMSWWalkAdmissible ℓ ρ n]`;
2. **subexponential admissibility** `uibotFiniteIIDWordLaw_admissible_subexponential` (`UIBOTSubexponentialConditioning.lean:230`): `∀ ε>0, ∀ᶠ n, n+ℓ+ρ ≡ 0 [MOD 3] → exp(-ε n) ≤ P[admissible]`, proved by an explicit padding embedding (`RandomWalk/QuadrantBridge{GoodMiddle,Padding,PaddingEmbedding}`: deterministic prefix/suffix that steers the walk into the cone and to the target) plus a Gaussian maximal estimate (`RandomWalk/IIDWalkMaximal*`) for the middle part. No local CLT, no large-deviation theory, no conditioned-walk limit theorem (Mathlib lacks them).
3. **Hoeffding/concentration**: `Probability/FiniteAlphabetHoeffding.lean:28 finiteAlphabetHoeffding (hX) (hind : iIndepFun X μ) (hlaw) (L) (hL) (δ) : μ.real {ω | ∃ a, δ < |L⁻¹ Σ_{s<L} 1[X s ω = a] - ν.real {a}|} ≤ 2·card α·exp(-2δ²L)` (generic, `Fintype α`, ~190 lines, own closure small) ⇒ `uibotFiniteIIDWordLaw_cond_rootWindow_tendsto_zero` (`UIBOTLocalLimitIdentification2.lean:43`): empirical frequencies of every window pattern converge to 3^{-2m} under the conditioned law (conditioning costs ≤ exp(-εn) by step 2);
4. window law of the uniformly rooted finite map = mean empirical frequency (`uibotFiniteRootWindowLaw_pattern_mass_real`, l.86), → iid window law of the whole-plane walk (`…_pattern_tendsto` l.123, `…_capture_tendsto` l.297);
5. deterministic comparison "ball of radius r around the root is determined by a window of the walk with high probability" (`UIBOTDeterministicComparison`, `UIBOTD39BallStabilization*` 21 files, `KMSWWindow*Capture*`), so ball laws converge; `UIBOTLocalLimitLaw`/`Final` assemble; uniqueness of limit by the D39 metric Portmanteau.
Differences to the new paper: BGW has I infinite (steps (−x,y), x,y unbounded) with only (2+η)-moment, and the lower bound is `c₁exp(−c₂ n^α)` only along a subsequence; the Hoeffding step needs a finite coarse-graining of I (patterns in a truncated alphabet plus an "other" symbol); nothing in the padding/bridge counting transfers (it counts words over {0,1,2} with unit steps). Step 3/4/5 are structurally reusable as a PATTERN only.
There is no exact counting of maps; `ConeProbLowerCorrected`/`ConeClosedFormLower` (closed form for the 3-step quadrant return probability) serve Lemma 5.17 (cone lower bound), not 3.9.

### 5.3 Reflection symmetry (BG25 Prop 5.9) — answers the "mirror" question
* Statement `Paper/Section5/UIHBOTSym.lean` `prop_uihbot_sym : uibhbotSourceGeometricClassLaw.map prop59GeometricClassMirror = uibhbotSourceGeometricClassLaw` (law on `D39GeomRootedMapClass`; provider chain `Prop59*` 50 files ~8k lines). It is invariance of the **half-plane** UIHBOT under reflection (root edge kept, endpoints reversed), not the map-level exchange Ω↔Ω*. Proved through the local limit exactly as in the new Lemma 2.14:
  finite: `PaperProofs/Section5/Prop59FiniteReflectionGrade*.lean` (mirror is a bijection of finite classes ⇒ uniform law invariant; `prop59FiniteReflectionClassEquiv n ell hell`, `prop59FiniteReflectionMarkedUniform`) using `kmswMirrorClassEquiv` and boundary reversal `BdyReverse*` (Lemma 3.18, needed only to normalise right boundary length to 1);
  limit: `Prop59LocalLimitPassage.lean` `uibhbotRootedPlanarMapLaw_map_eq_of_finite_disk_mirror_invariant` (finite laws invariant + `continuous_mirrorRootedLocallyFinitePlanarMap` ⇒ limit invariant) with `Probability/LawInvarianceLimit.lean map_eq_of_tendsto_of_map_eq`.
* Mirror operations that exist (all `PlanarMap/MirrorMap.lean`, 752 lines; closure 5 modules/1.8k, clean): `CombinatorialMap.mirror (M) := {edgeInv := M.edgeInv, …, rot := M.rot⁻¹}` (l.20), `mirror_mirror`, `mirror_faceSucc`, `isPlanar_mirror_iff`, `numFaces_mirror`, `DirectedMapWithMissing.mirror` (l.158), `mirror_isAcyclic_iff`, `mirror_ul_lrDarts_iff`, `mirror_fourArcsWitness`, `mirror_innerFacesDegreeThree`, `BipolarTriangulationWithBoundary.mirror (B) : … D r ℓ` (l.633: swaps left/right paths, keeps arrows), `mirror_mirror_map`. Also `KMSWMapMirrorClass.lean` (257): `kmswMirrorClassEquiv ℓ r N : {q : KMSWMapIsoClass ℓ r N // q.IsChanneled ∧ q.IsSimpleOuterBoundary} ≃ {q : KMSWMapIsoClass r ℓ N // …}` — only on a restricted subclass, because BG25 needed only (ℓ,1)-channeled; infinite: `RootedLocallyFiniteMirror*` (4 files ~1.8k lines, `continuous_mirrorRootedLocallyFinitePlanarMap` `RootedLocallyFiniteMirrorContinuity.lean:863`), `FacedBallMirror` (180), `Prop59D39MirrorContinuity`.
  For BGW: `CombinatorialMap.mirror`, `DirectedMapWithMissing.mirror` and their lemmas are face-degree free and importable (MirrorMap closure is tiny). The class-level equivalence (mirror sends a face of type (a,b) to type (b,a), so Ω ↦ Ω*) and the infinite continuity statements must be redone.
* The new Lemma 2.14 additionally needs `C_{n,ℓ,r}(Ω) = C_{n,r,ℓ}(Ω*)` = weighted bijection of finite classes, and Cor 2.6 for ν* — no DLQG1 analogue (BG25's symmetric weights are all 1/3).

## 6. Quadrant map, cut vertices, first quadrant, Prop 5.1, Lemmas 5.2–5.7, Thm 1.4/1.7

Representation convention for everything infinite: a.e. over `iidCodeMeasure : Measure (ℕ → Fin 3)` (`RandomWalk/IIDVectorWalk.lean:34`) / `wholePlaneIIDCodeMeasure : Measure (ℤ → Fin 3)` (`TwoSidedIIDCodeMeasure.lean:24`) there exist `H : WholePlaneRotationHypothesis W`, `h : BoundaryHitWitnesses (shiftedStream W 0)`, … and predicates on `WholePlaneEdge W`/`kmswStage w n` ids.

| BG25 item | Lean | representation / how proved | carries to general steps? |
|---|---|---|---|
| Def 4.1 UIQBOT | `Paper/Section4/UIQBOTDefinition.lean` `def_uiqbot` | law `conditionedVectorPathLaw 0 0` on `ℕ → ℤ×ℤ` (`RandomWalk/ConditionedVectorTrajectory.lean:28`, Markov chain by `Probability.markovTrajectory` kernel of explicit h-transform with U(x)=x+1), equal to Pitman image of iid code; map = infinite KMSW of the code word + PL drawing `P : PLDrawing …` | NO: U(x)=x+1 explicit; new paper needs generic renewal function U; code `Fin 3` |
| Def 4.2 cut vertex / Lem 4.8 | `Paper/Section4/CutVertex.lean`, `CutEquiv.lean`; `KMSW/CutVertexIff, CutEquivalence*, MapCutVertices` | `sourceCutVertex w v`, `DeletingDisconnects w v`; equivalence with walk records `(p n).2 ≤ (p j).2−1 ∀j<n ∧ (p n).1 ≤ (p j).1 ∀j≥n` | PATTERN: deletion/connectivity argument is map combinatorics, but uses triangle adjacency to see which edges are present (13 `Cut*` files 5.5k lines) |
| Prop 4.3 infinitely many cut vertices | `Paper/Section4/CutVertexInfinite.lean` | via renewal times (`Renewal*` 20 files in RandomWalk), walk estimates | walk part must be redone; map part pattern |
| Def 4.5 / Lem 4.6 infinite geodesics | `Paper/Section4/InfiniteGeo.lean`, `GeoExist.lean`, `GeoExistBothModes.lean`; `KMSW/InfiniteGeodesic*` (`InfinitePresentPath w ⟨x⟩` + `HasLongestSegments/HasShortestSegments`, sandwiched in `closedBetween` of rightmost path in the drawing) | stated against PL drawing `monotoneFamilyDrawing` (geometry) | PATTERN only (statements parametrised by `w : ℕ → Fin 3`, `kmswStage`) |
| Prop 4.7 thin independence | `Paper/Section4/ThinIndependence.lean` `thin_ind x : IndepFun (thinSideCode x … .left) (thinSideCode x … .right) (conditionedVectorPathLaw 0 0)` | walk-level (code of left/right thin parts after renewal time) | needs redo (new Prop 3.7), ideas same |
| Lem 4.13 / 5.12–5.13 | `Paper/Section4/PastMap.lean` `past_map` (conditional law of walk prefix and map at k-th cut = `selectedCutFirstHitWalkLaw ℓ r`, `boltzmannLaw ℓ r`), `Paper/Section5/FlowLineTimes.lean`, `QuadKMSW.lean` | uses Boltzmann law on `BoltzmannSpace` + first-hit walk kernel (`condDistrib`) | Boltzmann part: needs new weights; flow-line simulation: no |
| Prop 5.1 | `Paper/Section5/FutureMapLaw.lean` `future_map_law` | (i) `(hatLawCodes ∘ futureMapShiftedCodePath n) ⟂ᵢ[wholePlaneIIDCodeMeasure] (hatLawPrimedCodes ∘ futureMapShiftedCodePath n)`; (ii) `map (hatLawCodes ∘ …) = iidCodeMeasure.map (fun w => pitmanCode (fun i => w (i+1)))`; (iii) a.e. the first-quadrant and primed maps are the infinite KMSW maps of `hatCodes u h` and `primedCode (primedSimInput u) h` (`hatRootedMapClause`, `primedRootedMapClause`). Independence is **at code level**: the iid code stream is split deterministically into two interleaved streams (`RandomWalk/QuadrantSplit.lean` 1903 lines, `QuadrantSplitIndependence` 116, `QuadrantPrimedIdentity` 244) and the hat stream is the Pitman flip (`PitmanCodes.lean:19 pitmanCode`, `Paper/Section5/Pitman.lean pitman_transform_conditioned_prefix_law` for the lazy ±1,0 walk: law of `φ(L)` = law of L reweighted by `(p_n.toNat+1) 1_{p≥0}`). Map level: simulate KMSW(w) by hat/primed KMSW on derived codes: `HatTriangleSim`, `QuadKMSWHatPhaseSim`, `PrimedSim*` | NO. Uses `Fin 3` lazy code alphabet and the 3-step Pitman identity; ≈41.5k lines (`Hat*`, `Primed*`, `QuadKMSW*`, `Mhat*`, `FlowLine*`, `ShiftedHatCodes`, `RawHat*`, `ZHat*`, `FutureMapHatLaw*`). The new paper explicitly drops this and uses reflection (Lem 2.14) instead |
| Lem 5.2 directed containment | `Paper/Section5/DirectedContain.lean` | same hat/primed identifications at boundary-hit times + `M0CutShiftContainment` | NO (statement uses `hatLawCodes`) |
| Lem 5.3 `infty_cut`, 5.4 `geo_infty`, 5.5 `lem_geo_infty_ind`, 5.6 `lem_geo_slice`, 5.7 `busemann_cls` | `Paper/Section5/*.lean` (72–116 lines each; all prefaced by the same 40-line `M0CutData` unpacking) | `M0CutData`-based statements (set of whole-plane edges with `seam`), geodesic-slice classes `GeometricSideClass`; independence via `CutIndependence`, two-sided independence | PATTERN: the *shape* (a.s. existence of unique leftmost XDP geodesic from each cut vertex + independence of the left/right side classes + coalescence) carries; each statement is stated over `W : ℤ → Fin 3` |
| Thm 1.4 Busemann existence | `Paper/Section1/BusemannM0.lean` `thm_busemann`; `PaperProofs/Section1/BusemannM0Identified.lean:30 IsIdentifiedM0BusemannSDP D X` | `∃! X : ℤ → ℤ`, X 0 = 0, ∀ injective y sequences with common reachability, ∃ N, ∀ j ≥ N, X k' − X k = sdp(x_k',y_j) − sdp(x_k,y_j) (`DirectedPath/Separator.lean sdp_difference_eq_of_common_separator` is generic) | definition shape = pattern; generic quiver lemma importable |
| Thm 1.7 properties | `Paper/Section1/BusemannProperty.lean` | `iIndepFun` of increments under `wholePlaneIIDCodeMeasure`, ident. distribution k≥1 / k≤0, `X(k−1)−X k` reflection identity | NO (new Thm 1.7 differs: reflection route) |

Map-level combinatorics that would survive in a general-face setting: (i) quiver-level `sdp/ldp` with Busemann/separator lemma (`DirectedPath/*`, 9 files 1.3k lines); (ii) `CombinatorialMap`/`DirectedMapWithMissing`/mirror; (iii) generic probability tools (cut independence, renewal-type lemmas — see survey B); (iv) the *architecture* of "a.s. existence of cut vertices ⇒ unique geodesic ⇒ coalescence ⇒ Busemann" (≈8.9k lines in `Cut*`, `UIQBOT*`, `InftyCut*`, `Busemann*`, ~5k in `Infinite*`+`RightmostCoalescence`).

## 7. Bottom line

### 7.1 Table: new-paper item → DLQG1

Legend: IMPORT = usable as is (narrow closure, generic statement). PATTERN = copy structure / adapt statement, new proofs. NONE = no usable counterpart.

| New paper item | DLQG1 declarations | Verdict |
|---|---|---|
| Def 2.1/2.2 planar map with missing edges, four boundaries | `PlanarMap.CombinatorialMap` (490 l), `DirectedMapWithMissing` (`CombinatorialMap.lean:~228`), `ulDarts/lrDarts`, `IsOuter`; `PlaneGraphDrawing`/`PlaneMapWithMissing` (`GeneralPlaneMap.lean`, 851 l) | IMPORT (both carriers are face-degree free; 1–3 module closures) |
| Def 2.3 KMSW procedure (general (−x,y), missing edges) | `State`, `kmswStepOfStep` (`BoundaryDynamics.lean`), `StageRotation.step`, `PermutationSplice` | PATTERN (State record + splice lemmas can be copied; 3-arm step, tables, `triangles` field must be replaced). `PermutationSplice.lean` (399 l; verified closure = 1 module, no other DLQG1 imports) can be IMPORTed |
| Planarity/acyclicity of every stage (needed for Thm 2.5, Lem 2.7) | `StageOuterWord*`, `kmswMap_isPlanar`, `kmswStageDirectedMap_isAcyclic`, `StagePlanar` | PATTERN (outer-word invariant `UL++UR++LR.rev++LL.rev` generalises; ~5k lines of case work to redo) |
| Thm 2.5 KMSW bijection (cited from KMSW19 in paper) | `kmsw`, `kmswToMapIsoClass`, `KMSWMapIsoClass`, `BipolarBoundaryBaseIso`, `bipolarInverseWalk`, `KMSWPeano*` | PATTERN. Carrier = triangulations. Only `BipolarMapWithBoundaryBase` (carrier) and `CombinatorialMap.numEdges`/`Euler` pieces are importable. Fresh general-step bijection ≈ most of: KMSWMapIsoClass 1.3k + inverse/Peano 11k + forward 3k lines at BG25's density |
| Cor 2.6 weighted law identity | `boltzmannLaw`, `BoltzmannSpace` (weights 1/3^n only) | PATTERN; the `normalizedWeightLaw_equiv_prod` abstract lemma: copy (150 l) |
| Lem 2.7 boundary records | `kmsw_bdy` + `BoundaryRecords*`, `KMSWBoundaryPrefix*` (~4.3k l) | PATTERN (statement form with `filter … range (n+1)` lists is a good template; UR/LL multiplicities change) |
| Def 2.9 infinite KMSW, Lem 2.13 | `KMSWWholePlaneColimit`, `KMSWWindowInfiniteMaps`, `KMSWShift*`, `WholePlane*`, `lem_uibot_bdy` | PATTERN (id-quotient colimit over window shifts, `WholePlaneRotationHypothesis` as a hypothesis structure; 3-step proofs not reusable; Rmk 2.12 changes statement) |
| Prop 2.11 local limit | `prop_kmsw_uibot`; `BSLocalCriterion*`; `finiteAlphabetHoeffding`; `uibotFiniteIIDWordLaw_admissible_subexponential` | `BSLocalCriterion*` + `BSLocalCylinderMeasurable` IMPORT; `finiteAlphabetHoeffding` IMPORT (after coarse-graining I to a finite alphabet); remainder PATTERN/NONE (3-step padding bound; the new paper needs exp(-c n^α) along a subsequence, which Appendix A of the paper proves with LDP/Cramér estimates not in DLQG1) |
| Lem 2.14 reflection | `CombinatorialMap.mirror`, `DirectedMapWithMissing.mirror` + lemmas (`MirrorMap.lean`), `map_eq_of_tendsto_of_map_eq`, architecture of `Prop59LocalLimitPassage`, `continuous_mirrorRootedLocallyFinitePlanarMap` | `MirrorMap` IMPORT; limit-invariance lemma copy (10 l); continuity of mirror in local topology PATTERN (closure 423 modules to import); weighted finite symmetry NONE (new, weights Ω↔Ω*) |
| Lem 2.15 | – | NONE |
| Def 2.16 / Lem 2.18 / Lem 2.19 (Boltzmann law, cut/glue, cond. independence) | `BoltzmannSpace`, `boltzmannLaw`, `LRCutGlueRepData`, `IsML/IsMR`, `lem_lr_ind`, `normalizedWeightLaw*`, `PlanarPathCut*/Glue*` | PATTERN (restate on a general-face carrier; generic `normalizedWeightLaw_equiv_prod` copy) |
| Def 3.1 quadrant map (h-transform with U) | `conditionedVectorPathLaw` (U = x+1), `Probability.markovTrajectory` | PATTERN; `Probability/CountableMarkovTrajectory` possibly IMPORT (survey B) |
| Def 3.2 / Prop 3.3 / Lem 3.8 cut vertices | `CutVertex*`, `CutEquivalence*`, `MapCutVertices`, `CutVerticesInfinite` | PATTERN |
| Lem 3.6, Prop 3.7 (thin independence, renewal) | `thin_ind`, `Renewal*` | PATTERN |
| Def 3.5 infinite geodesics / Lem 4.2.. | `InfinitePresentPath`, `infinite_geo`, `geo_exist`, `kmswRightmostPath` | PATTERN |
| Lem 3.14 law of first bead | – | NONE |
| Prop 4.1 independence of hat/primed | `future_map_law`, `Quadrant*`, `Hat*`, `Primed*` (~41k l) | NONE (paper uses a different argument) |
| Lem 4.4–4.8 | `geo_infty`, `lem_geo_infty_ind`, `lem_geo_slice`, `busemann_cls` | PATTERN |
| Lem 4.13 | `past_map` | PATTERN (Boltzmann-law part) |
| Thm 1.6/1.7 Busemann function | `IsIdentifiedM0BusemannSDP`, `thm_busemann`, `thm_busemann_property`; `DirectedPath/Separator` | `DirectedPath/*` IMPORT; rest PATTERN |
| Prop 1.8 | – | NONE |
| Distances sdp/ldp/geodesics | `DirectedPath/{Distance,LongestDistance,Extremal,Acyclic,Maps,Separator}`; `PlanarMap/GeneralEndpointGeodesic` (`MapQuiver`, `mapQuiver`, `IsXDPGeodesic` for any finite acyclic `DirectedMapWithMissing`, 10 modules/1.9k l, PlanarMap-only) | IMPORT |

### 7.2 Estimate: import vs rewrite
* Import-worthy (clean, narrow, all `module`, no local-instance hazards): `DirectedPath/*` (9 files 1.3k), `PlanarMap.CombinatorialMap` (490), `PlanarMap.MirrorMap` (5 mod/1.8k), `PlanarMap.GeneralEndpointGeodesic` (10 mod/1.9k), `PlanarMap.GeneralPlaneMap` (3 mod/851), `PlanarMap.FiniteBipolarBoundary`/`GeneralBipolarBoundary` as *carrier definitions* (7 mod/1.9k), `Probability.BSLocalCriterion*`, `FiniteAlphabetHoeffding` (small). Total ≈ 8–10k lines of closure. This is <1.2% of DLQG1.
* Pattern-only: everything named `kmsw*`, `Stage*`, `Hat*`, `Primed*`, `Monotone*`, `WholePlane*`, `UIBOT*`, `Boltzmann*`, `PlanarPathCut*` — roughly 800k lines. A general-step KMSW library must be rewritten: the finite KMSW layer incl. bijection ≈ 60–100k lines at BG25's density (BG25 needs ≈106k closure lines for Thm 3.5 incl. 17k RandomWalk that need not be repeated; the planar-map-only part is ≈ 61.7k KMSW + 22.6k PlanarMap). My estimate for a lean re-do: finite stage + planarity/acyclicity + boundary records ≈ 15–25k, bijection ≈ 15–25k, cut/glue + Boltzmann class laws ≈ 10–20k; infinite map + local-limit comparison + mirror continuity ≈ 40k+ if a topological local topology is insisted on (BG25's was 50k in D39 alone). These are guesses scaled from BG25 file sizes; nothing here was tested.
* Practical note: because the carrier-level `State` is generic, one could in principle make a *general-step* `kmswStageOf (σ : ℕ → I)` reusing `State` fields, but every theorem in BG25 would then be a copy.

### 7.3 Dangers when importing DLQG1 modules
1. **Closures are enormous and non-modular**: 1783 modules/586k lines for `UIBOTLocalLimitProvider`; `Probability.LawInvarianceLimit` (a 97-line file with a 10-line generic lemma) pulls 524 modules/171k; `PlanarMap.PlaneRealization` (generic `PLDrawing`) pulls `KMSW.LimitExternalFace` → 133 modules/33k incl. `RandomWalk.PitmanCodes`; `PlanarMap.RootedLocallyFiniteBall` 381 modules/127k; `FiniteBoltzmannMapLaw` 30/13k; `KMSW.StageOuterCycle` 49/15.6k. Check closures with `tools/closure/cl2.py` before any `import`.
2. **`import all`** appears in 127 import lines; **per-file `local instance … := borel D39GeomRootedMapClass.{0}`** in 53 files (and equivalents for `RootedLocallyFinitePlanarMap`: `letI` topologies in every statement). Downstream files must re-declare them; statements about `ProbabilityMeasure D39GeomRootedMapClass` are only meaningful under these local instances (the exported `Paper.*` theorems are stated under `local instance` and the instance does not leak: a downstream restatement with a different `MeasurableSpace` would be a different type-class path).
3. **Universe**: `D39GeomRootedMapClass.{0}` (314 uses) forces `V E : Type 0`; `KMSWMapRep` uses `Fin dartCount : Type`, fine; `PlaneGraphDrawing (V E : Type*)` universe-polymorphic. `RootedLocallyFiniteMap.D : Type` (universe 0).
4. **Module system**: all files start with `module`; defs are visible downstream only if `@[expose]` (the DLQG1 code consistently marks them). Downstream files must themselves be `module`/use `public import` to see bodies. Project options in DLQG1 `lakefile.toml`: `relaxedAutoImplicit=false`, `weak.linter.mathlibStandardSet=true`, `maxSynthPendingDepth=3` (copied code needs the same). Toolchain `v4.36.0-rc2`, Mathlib `v4.36.0-rc2`; BGW lakefile pins the same (`~/directed-distance-ust/lakefile.toml`).
5. Statements are **triangulation-typed in the carrier**, so even "generic-looking" theorems about `KMSWMapIsoClass`, `BoltzmannSpace`, `IsML` cannot be instantiated for general faces. Do not plan to prove a general-face theorem by transporting to these.
6. Mathlib-version coupling: any copy/import freezes BGW to this Mathlib rev; fine since already pinned.
7. Deviation notes: `docs/ERRATA-AND-DEVIATIONS.md` (3 lines) and `CORRESPONDENCE.md` record that BG25 Thm 3.5's printed step (1,0) is (0,1) in the Lean (and in the new paper `(−x,y)` with x=0,y=1); `def_boltzmann_lr`, Lemma 3.8, boundary-degree of Lemma 3.10 differ from print; BGW Remark 2.12 removes the "every boundary vertex has an outgoing edge" claim.

### 7.4 Things I could not verify
* (Checked later: `PermutationSplice` closure = 1 module/399 l; `FiniteAlphabetHoeffding` = 1 module/218 l; `GeneralEndpointGeodesic` = 10 modules/1.9k l.)
* That the 24-file `innerFacesDegreeThree` usage list is complete for *indirect* triangle dependence (e.g. proofs that unfold `faceSucc³ = id` without naming the field).
* Line-by-line correctness of the claim that `kmswMirrorClassEquiv`'s restriction to channeled/simple boundary classes is essential (it is what is stated; a full-class mirror is `private mirrorClassMap`).
* All import closures are estimates from textual `import` lines (module-system `import all`, `meta import` treated as ordinary edges).
