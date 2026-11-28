# Interface for discharging `hreg` (GEOm resume): packets S1 and S2

Status: design only. Every Lean block below was elaborated in one probe file (`.lake/probes/geom/Interface.lean`, deleted afterwards)
importing `GeoMeasMain`, `PlaneRotMain`, `PlaneRotBall`, `MirrorSets`; all statements compile with only `sorry` warnings, and the last
block (`geo_functional := geo_functional_of_stage W stD stX stρ (ae_hreg W)`) typechecks. Names live in `BipolarBusemann.Interface` in the
probe; the real files should use `GeoMeasStage*.lean` and project namespaces. Preamble of the probe:

```lean
import BipolarBusemann.Internal.Section4.GeoMeasMain
import BipolarBusemann.Internal.Section4.PlaneRotMain
import BipolarBusemann.Internal.Section4.PlaneRotBall
import BipolarBusemann.Internal.Transport.MirrorSets

open BipolarBusemann BipolarBusemann.KState BipolarBusemann.Internal.Section4
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

namespace BipolarBusemann.Interface
```

## 0. Why a new relation (EmbV does not apply)

`Emb`/`EmbV` (`Infinite/EmbDef.lean:Emb`, `Section4/HalfPlaneInj.lean:EmbV`) require `S.UL = P ++ s.UL.map π`, `S.UR = s.UR.map π ++ Q`,
`S.faces = F ++ s.faces.map …`: they are for a stage of an EARLIER START with the same end. For the same start and later end:
`stepEast` with `UR = e :: UR'` moves `e` from the head of `UR` to the end of `UL`; `stepFace` truncates `UL` (`take … ++ [lam]`),
prepends new stubs to `UR`, prepends to `LL`, and appends a face (`Frozen/KMSW/KState_stepEast.lean`, `KState_stepFace.lean`). So `s` is
neither a prefix nor a suffix in the `Emb` sense. Facts that do hold and that S1 should use: the edge list only grows (`stepFace`:
`E := s.E ++ nRecs ++ [lamRec] ++ mRecs`; `stepEast` case (a) only flips `missing` of the UR head to `false`, case (b) appends one edge);
old edges keep `tail`/`head` (vertex ids are only appended); `faces` is append-only; `phiInv?` is list manipulation on
`outerCycle = UL.map (2*·) ++ UR.map (2*·) ++ LR.reverse.map (2*·+1) ++ LL.reverse.map (2*·+1)` and `faces.map faceCycle`
(`Frozen/KMSW/KState_cycles.lean`, `KState_outerCycle.lean`, `KState_phiInv_opt.lean`; `leftNb d = (phiInv? d).map (· ^^^ 1)` in
`KState_leftNb.lean`; `leftNb_eq_rot : leftNb = rot of kmapCM` in `Internal/KMSW/KMap.lean`). For `stepEast` case (a) the outer cycle
is literally unchanged (`UL ++ [e] ++ UR'` has the same dart list as `UL ++ (e :: UR')`), so `leftNb` is unchanged.

## 1. S1: same-start extension and ball engine (about 900-1300 lines)

```lean
/-! ## S1 -/

/-- same-start extension -/
structure SameStart (s S : KState) : Prop where
  lt : s.E.length ≤ S.E.length
  nv : s.nv ≤ S.nv
  tail : ∀ e < s.E.length, (S.edge e).tail = (s.edge e).tail
  head : ∀ e < s.E.length, (S.edge e).head = (s.edge e).head
  pres : ∀ e < s.E.length, (s.edge e).missing = false → (S.edge e).missing = false
  faces : s.faces <+: S.faces

theorem SameStart.refl (s : KState) : SameStart s s := by sorry
theorem SameStart.trans {s S T : KState} (h : SameStart s S) (h' : SameStart S T) : SameStart s T := by sorry
theorem SameStart.stepEast {s : KState} (hs : Good s) : SameStart s s.stepEast := by sorry
theorem SameStart.stepFace {s : KState} (hs : Good s) (x y : ℕ) : SameStart s (s.stepFace x y) := by sorry
theorem SameStart.step {s : KState} (hs : Good s) (t : Step) : SameStart s (s.step t) := by sorry
theorem sameStart_stageN (ζ : ℕ → Step) (K j : ℕ) : SameStart (stageN ζ K) (stageN ζ (K + j)) := by sorry

/-- first return of the rotation of `S` to the old darts of `s` is the rotation of `s` -/
def SameStart.FirstRet (s S : KState) : Prop :=
  ∀ d, d < 2 * s.E.length → ∃ m, 0 < m ∧ S.rotIter? m d = s.leftNb d ∧
    ∀ j, 0 < j → j < m → ∀ z, S.rotIter? j d = some z → ¬ z < 2 * s.E.length

theorem SameStart.firstRet_step {s : KState} (hs : Good s) (t : Step) : SameStart.FirstRet s (s.step t) := by sorry
theorem SameStart.firstRet_trans {s S T : KState} (h : SameStart.FirstRet s S) (h' : SameStart.FirstRet S T)
    (hs : s.E.length ≤ S.E.length) : SameStart.FirstRet s T := by sorry
theorem firstRet_stageN {ζ : ℕ → Step} (K j : ℕ) : SameStart.FirstRet (stageN ζ K) (stageN ζ (K + j)) := by sorry

theorem ballCls_ksub_eq_of_sameStart {s S : KState} (hs : Good s) (hS : Good S) (hq : QExtra s)
    (h : SameStart s S) (hf : SameStart.FirstRet s S) {D X D' X' : Set ℕ} {r0 N N' : ℕ}
    {A : RFMap N} {A' : RFMap N'} (K : KSub s D X r0 A) (K' : KSub S D' X' r0 A') (r : ℕ)
    (V : ℕ → Prop) (hV : ∀ x ∈ A.Reach r, V (s.vt (K.e x).1))
    (hD : ∀ e, e < s.E.length → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) → (e ∈ D ↔ e ∈ D'))
    (hD2 : ∀ e', e' < S.E.length → e' ∈ D' → (∃ d', d' < 2 * S.E.length ∧ d' / 2 = e' ∧ V (S.vt d')) →
      e' < s.E.length)
    (hflag : ∀ e, e < s.E.length → e ∈ D → (∃ d, d < 2 * s.E.length ∧ d / 2 = e ∧ V (s.vt d)) →
      ((e ∈ X ∨ (s.E[e]?.map ERec.missing) = some true) ↔ (e ∈ X' ∨ (S.E[e]?.map ERec.missing) = some true))) :
    ballCls A' r = ballCls A r := by sorry
```

Notes.
* `SameStart.stepEast`/`.stepFace`/`.step` are the cheap bookkeeping fields (use `stepEast_cons_fields`, `stepEast_cons_edge`,
  `stepEast_nil_fields` as in `Infinite/EmbEast.lean:Emb.stepEast`; `Section4/HalfPlaneInjFace.lean`/`Infinite/EmbFace.lean` for the face
  step field computations; `FaceFields.lean:stepFace_UR`). `sameStart_stageN` is induction on `j` with `stageN ζ (K+j+1) = (stageN ζ (K+j)).step (ζ (K+j))`
  (`stageN_succ`/the `e1` pattern in `Section4/HalfPlaneVertex.lean:EmbV.run`).
* `FirstRet` is the hard lemma (`firstRet_step`): the analogue of `EmbV.rot_firstRet` (`Section4/PlaneRotMain.lean`) with `π = id`, but the
  proof is different and easier in one respect (inserted darts never reorder old darts: only gaps of the outer face receive new darts) and
  harder in another (no `Emb.ul/ur`). Plan: for `stepEast` (b) the new edge `e` contributes dart `2e` between `UL` and `UR` in the outer cycle and `2e+1`
  at the front of the `LR` block; for `stepFace` the new face cycle is `faceCycle (nEdges ++ consumed, lam :: mEdges)`, `UL`/`UR`/`LL` change as above.
  Compute `S.phiInv?` on old darts (case analysis on position in the outer cycle / faces), then iterate `rot = α ∘ φ⁻¹` through the (at most
  two or three) new darts until an old dart. Needs `Good s → Good (s.step t)` (`Internal/KMSW/KMap.lean`, `KMapStep.lean`) and `kmapCM`/`leftNb_eq_rot`
  (`PlaneRotMain.lean:rotIter_eq_pow_bh3`).
* `ballCls_ksub_eq_of_sameStart` is `Section4/PlaneRotBall.lean:ballCls_ksub_eq_of_embV` with `π = ψ = id` and `hroot : r0' = r0`; the proof there only
  uses `EmbV.rot_firstRet`, `h.emb.lt`, `h.einj` and `pres`, `QExtra` (for the rotation at outer corners); replace `rot_firstRet` by `hf`. The
  injectivity `einj` is trivial for `id`. Use `ballCls_eq_of_embed` as in the original.
* The predicate `V` is abstract on purpose; S2 chooses it (see 3). The parameter `hD2` says: a `D'`-edge at a `V`-vertex of `S` is an old edge.

## 2. S2: region and identification (about 1500-2500 lines)

Stage-level data at `m_{a,0} = stage η a (-a).toNat` (the stage reads `η (a+1) … η 0` only, so `GeoMeasPast.measurable_G1pre` applies to any such data):

```lean
/-! ## S2 -/

/-- edge ids of the rightmost in-path to the head of the active edge, followed in the stage -/
def stRightIn (s : KState) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => match s.rightIn v with
      | none => []
      | some e => e :: stRightIn s n (s.edge e).tail

def stP (s : KState) : Set ℕ :=
  {e | e ∈ stRightIn s s.E.length (s.edge s.active).head} ∪ {e | e ∈ s.UR}

def stFaceAdj (s : KState) (P : Set ℕ) (f f' : ℕ) : Prop :=
  ∃ e, e < s.E.length ∧ e ∉ P ∧ faceIdOfDart s (2 * e) = some f ∧ faceIdOfDart s (2 * e + 1) = some f'

def stRightFaces (s : KState) (P : Set ℕ) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f0, faceIdOfDart s (2 * e + 1) = some f0 ∧
    Relation.ReflTransGen (fun x y => stFaceAdj s P x y ∨ stFaceAdj s P y x) f0 f}

def stD (s : KState) : Set ℕ :=
  stP s ∪ {e | e < s.E.length ∧ ∃ f ∈ stRightFaces s (stP s),
    faceIdOfDart s (2 * e) = some f ∨ faceIdOfDart s (2 * e + 1) = some f}
def stX (s : KState) : Set ℕ := stP s
def stρ (s : KState) : ℕ := s.UR.headD 0

/-- the plane region -/
def pastRegion (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | t ∈ betaRLSet η m ∪ betaRVSet η m ∨ (t ≤ 0 ∧ ∃ j ∈ RightFacesPlane η (betaRLSet η m ∪ betaRVSet η m),
    faceLeftOf η t = some j ∨ faceRightOf η t = some j)}

theorem ae_region_eq (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ))
    (_ : Nonempty (MirrorFaceMap I)),
    I.tm '' hatEdges' ξ (tau1Z ξ) = pastRegion (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∧
    I.tm '' hatMissing' ξ (tau1Z ξ) = betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) := by sorry

theorem ae_future_containment (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)),
    RightFacesPlane (Transport.Psi ξ) (betaRLSet (Transport.Psi ξ) (I.tm (tau1Z ξ)) ∪ betaRVSet (Transport.Psi ξ) (I.tm (tau1Z ξ))) ⊆
    RightFacesPlane (Transport.Psi ξ) (pathTimesM (Transport.Psi ξ) (I.tm (tau1Z ξ))) := by sorry

theorem ae_stage_UR (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ k : ℕ, ∀ᶠ a in Filter.atBot,
    ∃ e, (stage η a (-a).toNat).UR[k]? = some e ∧
      evLim (fun k' => planeEdgeTime η a k' e) = betaR η 0 (Nat.succPNat k) := by sorry

theorem ae_stage_rightIn (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ k : ℕ, ∀ᶠ a in Filter.atBot,
    ∃ e, (stRightIn (stage η a (-a).toNat) (stage η a (-a).toNat).E.length
        (stage η a (-a).toNat |>.edge (stage η a (-a).toNat).active).head)[k]? = some e ∧
      planeEdgeTime η a (-a).toNat e = rightInPathPlane η k (0, true) := by sorry

theorem ae_stage_face (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ (t : ℤ) (b : Bool) (j : ℤ), j ≤ 0 →
    faceSidePlane η t b = some j → ∀ᶠ a in Filter.atBot,
      faceIdOfDart (stage η a (-a).toNat) (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) =
        some (lamId (shiftSeq η a) (j - a).toNat) := by sorry

theorem ae_stage_face_conv (W : Weights) : ∀ᵐ η ∂W.lawZ, ∀ (t : ℤ) (b : Bool), ∀ᶠ a in Filter.atBot,
    ∀ f, faceIdOfDart (stage η a (-a).toNat) (2 * lamId (shiftSeq η a) (t - a).toNat + if b then 1 else 0) = some f →
      ∃ j, j ≤ 0 ∧ faceSidePlane η t b = some j ∧ f = lamId (shiftSeq η a) (j - a).toNat := by sorry

theorem ae_stage_region (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ))
    (_ : Nonempty (MirrorFaceMap I)) (t : ℤ), t ≤ 0 → ∀ᶠ a in Filter.atBot,
    (lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∈ stD (stage (Transport.Psi ξ) a (-a).toNat) ↔
      t ∈ I.tm '' hatEdges' ξ (tau1Z ξ)) := by sorry
```

Plane statement of `ι(M̂')` (`ae_region_eq`): `⊆` of the first equation follows from committed lemmas (`GeoPast.hatEdges'_mirror_border`, `GeoFinal.ae_geo_past`,
`MirrorFaceMap.image_hatFaces'`, `MirrorPlaneIso.image_betaLSet/image_betaVSet`); `⊇` is the NEW geometric claim (risk R1).

### Sub-lemmas and the committed lemmas they would use

| id | statement (above) | uses |
|---|---|---|
| S2a `ae_region_eq` | plane region = `pastRegion` | `GeoPast.lean:hatEdges'_mirror_border`; `GeoFinal.lean:geo_past, jordan_mirror`; `GeoCmp.lean:geoCmp_of_jordan`; `Transport/MirrorSets.lean:image_betaLSet/image_betaVSet/image_future/futureM`; `Section4/BetaMain.lean:hatEdges'`; `ContainPlane`/`GeoD.lean:in_block` |
| S2b `ae_future_containment` | `Right(P_η) ⊆ Right(P₂)`, `P₂ = pathTimesM` | `Lemma42Ring.lean:FClosed, rightFaces_closed, ring_const, ring_out`; `GeoD.lean:in_block`; `GeoLocal.lean:ring_out_face_mono, ring_bottom`; closure induction as in `GeoCmp.lean` |
| S2c `ae_stage_UR` | `UR[k]` of the stage is the stub that becomes `betaR η 0 (k+1)`, positionally | `Frozen/Anchors/lemma_2_13_boundaries` (only set-level `urTimes`, plus `∀ e ∈ UR, ∃ t`); `Internal/LocalLimit/ExhaustRun.lean:tail_UR_head_eq_active, edge_lt_of_mem_UR`; `ExhaustDet.lean:UR_ne_nil`; `Inv.ur_head_tail` (`Infinite/EmbEast.lean`) |
| S2d `ae_stage_rightIn` | stage `stRightIn` = plane `rightInPathPlane η k (0,true)` | `Section4/GeoVtx.lean:rightInPlane_vtx, rightInPath_head`; `Infinite/LocalOut.lean`, `Infinite/LocalInt.lean` (interior vertices read the plane); `Section4/BetaLPath.lean` pattern; `GeoLocal.lean:rightIn_faces_le` |
| S2e `ae_stage_face`, `ae_stage_face_conv` | stage faces = plane faces of index `≤ 0` (F1) | `Frozen/Infinite/faceSidePlane.lean`, `faceIdOfDart.lean`; `Section4/BetaRingStage.lean:faceIdOfDart_phiInv, stageDart_spec`; `KMSW/InvFace.lean`, `KMSW/FaceFields.lean` (faces list append-only: `s.faces` prefix of `S.faces` is a field of `SameStart`) |
| S2f `ae_stage_region` | membership `λ_t ∈ stD` iff `t ∈ ι(M̂')`, `t ≤ 0`, eventually in `a` | S2a, S2c-S2e; finite certificate: soundness = stage face adjacency across `e ∉ stP` is plane `FaceAdjPlane` across `t ∉ P` (S2c-S2e, plus every plane edge of a stage face with index `≤ 0` and time `≤ 0` is in the stage); completeness = a plane chain of faces from `RightFacesPlane` has finitely many faces/edges, all in `[a₀, 0]`, hence for `a ≤ a₀` is a chain of the stage; `Lemma42Ring.lean:FClosed` |
| S2g (ball stability, prose) | for every `r`, eventually in `a`, the radius-`r` reach of the restriction in the plane stage `(a,k)` meets no `D'`-edge outside the old edges (no new `β̄_0^R` edge within distance `r`): follows from `|UR_a| → ∞` (S2c) and from finiteness of the ball (`PlaneSubExists.lean:planeSubBall_exists`, `planeSub_class_stable`) | `Section4/PlaneSubExists.lean`, `PlaneSubEngine.lean`, `PlaneSubInterior.lean` |

## 3. How S1 and S2 combine to discharge `hreg`

Fix `ξ` in the a.s. set of `ae_mirrorWindows`, `ae_region_eq`, `ae_stage_*`, `η = Ψ ξ`, `E'' = I.tm '' hatEdges' ξ τ₁`, `X'' = I.tm '' hatMissing' ξ τ₁`,
root `I.tm (β_{τ₁}(1)) = tau1Z η` (`GeoMeasMain.lean:ae_mirror_root`). For `r : ℕ`:
1. By `planeSubBall_exists` and `planeSub_class_stable` (`PlaneSubMain.lean`, `PlaneSubExists.lean`) the class `c_r` of the radius-`r` ball of `planeSubBall η E'' X'' root` is
   the value of `IsBallAtSub r (stage η a k) D'_{a,k} X'_{a,k} (2 * lamId (shiftSeq η a) (root - a).toNat)` for all `a ≤ a_r`, `k ≥ k_r(a)`;
   here `D'_{a,k} = {e | ∃ t ∈ E'', planeEdgeTime η a k e = some t}` and likewise `X'`.
2. For `a ≤ a_r` put `s = stage η a (-a).toNat`, `S = stage η a k` (`k ≥ max k_r (-a).toNat`), `D = stD s`, `X = stX s`, `r0 = 2 * stρ s`. `S2c` and `lamId`
   bookkeeping give `2 * stρ s = 2 * lamId (shiftSeq η a) (root - a).toNat` (the root edge id is the first UR stub).
   `GeoMeasPast.ballPastSub` unfolds to the `s`-side readings.
3. Apply `ballCls_ksub_eq_of_sameStart` (S1) with `V v := ∀ d' < 2 * S.E.length, S.vt d' = v → d'/2 ∈ D' → d'/2 < s.E.length`
   (so `hD2` is by definition); `hV` is S2g; `hD`: for `e < s.E.length` present, `e = lamId (shiftSeq η a) i` with `a + i ≤ 0` and S2f gives `e ∈ stD s ↔ a + i ∈ E''`
   (and `planeEdgeTime_lamId`, `Section4/PlaneSubDef.lean`); for `e` a UR stub: `e ∈ stD s` and, once the stub is active in `S` (S2c, `k` large), its time is in `βRV ⊆ E''`;
   other missing edges of `s` at `V`-vertices are not at reached vertices (frozen; same device as `p41Fz`/`hk0` in `PlaneRotHat.lean:hat_ball_pair`);
   `hflag`: flags are `P`-membership on both sides: `X'' = P_η` (`ae_region_eq`) and `stX s = stP s`, equal on old edges by S2c-S2d, and on stubs both sides are flagged (`e ∈ X ∨ missing`).
4. Hence the class of `ballPastSub η stD stX stρ` at radius `r` is `c_r` for all `r`, i.e. `planeSubBall … = ballPastSub …` (`Meas`/`localOfRel` uniqueness as in the end of
   `PlaneSubMain.lean:planeSubBall_exists`). This is `ae_hreg`, and `geo_functional := geo_functional_of_stage W stD stX stρ (ae_hreg W)`
   (checked in the probe).

Full statement of `hreg` (copied from `GeoMeasMain.lean:geo_functional_of_stage`):

```lean
(hreg : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I)),
  planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
      (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) = ballPastSub (Transport.Psi ξ) D X ρ)
```

The glue statement and the final theorem (probe):

```lean
/-! ## S1 + S2 -/

theorem ae_hreg (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ))
    (_ : Nonempty (MirrorFaceMap I)),
    planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
        (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) =
      ballPastSub (Transport.Psi ξ) stD stX stρ := by sorry

theorem geo_functional (W : Weights) :
    ∃ (G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap) (G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ᵐ ξ ∂W.lawZ, hatMap' (shiftSeq ξ (tau1Z ξ)) = G₁ (fun j : Set.Iic (0 : ℤ) => Transport.Psi ξ j) ∧
        hatMap (shiftSeq ξ (tau1Z ξ)) = G₂ (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) :=
  geo_functional_of_stage W stD stX stρ (ae_hreg W)
```

## 4. Estimates and risks

| item | lines | note |
|---|---|---|
| `SameStart` + `step*` + `stageN` | 250 | bookkeeping, like `EmbEast`/`EmbFace` (929 lines for the cross-start analogue with more fields) |
| `FirstRet` (`stepEast`, `stepFace`, trans) | 500-700 | the real S1 risk: `phiInv?` on lists |
| `ballCls_ksub_eq_of_sameStart` | 300 | copy of `PlaneRotBall.lean` (about 330 lines) |
| S2a `ae_region_eq` (⊇) | 400-700 | R1 |
| S2b containment | 300-500 | closure induction like `GeoCmp.lean` (143 lines) plus Jordan |
| S2c UR positional | 300 | R2 |
| S2d rightIn path | 250 | |
| S2e faces F1 | 400 | R3 |
| S2f certificate | 400-600 | |
| S2g stability + assembly | 300-500 | |
| total | about 3500-5000 | above the 1400 of the design; two or three workers |

Statements I am not sure are true:
* **R1 (`ae_region_eq`, `⊇`).** Whether every past edge bordering a right face of `P_η` is the image of a ξ-edge of time `≥ τ₁` (so that the `n ≤ t` clause of
  `hatEdges'` is invisible in the past). If false, the correct form keeps the cut: `pastRegion` must be intersected with `futureM η (I.tm τ₁)`
  (`Transport/MirrorSets.lean:futureM`), whose defining path `P₂` includes future edges `βLR`, and then the stage-level `stD` needs another closure
  (right of `P₂` is invisible at `m_{a,0}`; one would need `Right(P_η) ⊆ Right(P₂)` to drop it, i.e. S2b). A finite oracle (`tools/ref/oracles/geo_oracle.py`) can test R1 before Lean work.
* **R2 (`ae_stage_UR`).** Positional identification of the UR stack with `β̄_0^R`. `lemma_2_13_boundaries` gives only the set equality and "every UR edge becomes active".
  Positionality should follow from `UR[0]` being the rightmost out-edge of `x̄₁` and the stack discipline (face steps prepend, east steps pop the head) but I have not checked
  that UR stubs are consumed in `β̄_0^R` order (stubs prepended by face steps hang off later active heads, not off `x̄₁`).
* **R3 (`ae_stage_face_conv`).** That a face recorded in `m_{a,0}` is a plane face of index `≤ 0` with the same dart set. Plausible (faces are append-only and faces of `faceSidePlane` are read from stages), but the second conjunct `f = lamId … (j-a)` relies on the identification id ↔ time of the face-creating edge.
* **R4 (`stD` is determined by `s` alone).** `stP`/`stD` use only `s`, which is what measurability needs. If R1 forces extra data (for example the index `a`), generalise `D X ρ` in `geo_functional_of_stage`/`ballPastSub` to take `a` and `s` (measurability is unaffected).
* **R5 (first return at outer corners).** `FirstRet` as stated uses `s.leftNb d` (the rotation of `kmapCM s`, which wraps at outer corners). I believe the wrap-around dart is again the first old dart after the inserted ones (only outer-face gaps receive darts), but this is the content of the lemma and has not been checked.
* **R6 (`hD` at UR stubs).** For `k` small some stubs in `UR_a` are not yet active in `S`, so `e ∈ stD s` but `e ∉ D'`: `hD` is false at such stubs; hence `k_r` must be large enough that the first `r+1` stubs are active, and `V` must exclude later stubs. Check `V` excludes them (it does by definition only when the stub is not at a reached vertex; S2g covers it).
