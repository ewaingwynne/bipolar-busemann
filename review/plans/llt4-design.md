# D-LLT4: design of LL-T4 (II-1 rigidity, II-2 mirror equivariance) and the Q-D4 probe

Status: design only (no Lean under `BipolarBusemann/`). Every Lean statement below was elaborated against the
committed code in a read-only probe (`.lake/probes/dllt4/`, deleted afterwards); the proofs are `sorry`-free only in
the sense that they are not given here. Line estimates are +-40%.

## 0. Results in one screen

1. **Q-D4: the dependency is spurious.** The printed proof of Lemma 4.2 (`paper.txt` L2191-2236) never cites
   Lemma 2.15. It uses Lemma 2.13, Definition 2.9 and "uniqueness of the leftmost directed path" for the leftmost
   path **into** a vertex (`β^L`, in Lean `leftInPathPlane`), which is determinism of an iterated selector and
   holds by `rfl`-level unfolding. The only other thing it needs is that `β_m^L` and `β_n^L` differ by finitely many
   edges. That is a deterministic stage-list fact for `UL` (the mirror of the committed `ur_split` / MG-a of IN7),
   not a statement about merging of forward leftmost paths. Replacement: `betaL_segment` (§2.3). It needs no coupling,
   no II-1/II-2, no IN8, and not even Lemma 2.15 right. The DEPGRAPH edges `lem:4.2#left-boundary-segment ->
   lem:2.15.left` and `def:betaV -> lem:2.15.left` are mislabelled (§2.5). So **B2 and everything after it in §4 does
   not wait for LL-T4/IN8.** The one genuinely needed piece of 2.15-left, existence of `β_n` (`leftPathPlane isSome`),
   is also deterministic (`leftPathPlane_isSome`, ≈ 450 lines).
2. **`lemma_2_15_left` has no consumer except itself**: the anchor is a root; the only other DEPGRAPH in-edges
   (`def:betaV`: existence, `lem:4.2#left-boundary-segment`) are replaced by the two deterministic helpers above.
   LL-T4/IN8 are needed to close the anchor, and (II-1, II-2, plus the face part) for LL-T5/T6 (GEO, Prop 4.1
   independence, Arg 4.9, Prop 1.8).
3. **LL-T4 (II-1 + II-2) is larger than planned**: ≈ 6.5k lines in 8 packets (≤ 1000 each), against 1.6k in
   `local-limit-design.md` §4.6 (700 + 900). The old figure treated "a rooted isomorphism of the full structure" as
   if the infinite plane map were a carrier. It is not: a `LocalMap` point is a sequence of ball classes, and the
   times, vertices, selectors and faces of the plane map are limits of stage data. The isomorphism has to be built
   from window isomorphisms (§1.4). The part needed for IN8 (`lemma_2_15_left`) is ≈ 4.5k; the face part (≈ 1.6k)
   is only needed by LL-T5 and can be postponed.
4. **No frozen definition looks wrong** for the transport (§1.7). Checked: `RFMapOn`, `RFMapOn.mirror`, `RFIso`,
   `ballOfPlane`, `LocalMap.mirror` conventions, `KState.isLeftOut/isRightOut/isLeftIn/isRightIn`, `planeLim`,
   `faceSidePlane`, `Glue`, `instQuiverVtx`, `LeftFacesPlane/RightFacesPlane`, `betaL/betaR/betaV`.

## 1. LL-T4 Lean targets

### 1.1 What is committed and used

| area | declarations (all committed) | role |
|---|---|---|
| coupling | `Transport.Psi`, `coup_law`, `coup_iso`, `aemeasurable_Psi` (`Internal/Transport/Coupling.lean`), `exists_measurable_plane` | the hypothesis `ballOfPlane (Psi ξ) 0 = (ballOfPlane ξ 0).map mirror` and the a.e. transfer |
| mirror (local) | `ballCls_mirror`, `LocalMap.ball_mirror`, `LocalMap.mirror_mirror`, `BallClass.mirror_mirror`, `RFMapOn.mirror_mirror`, `RFIso.mirror` (`Mirror/Local.lean`, `Frozen/Local/RFIso_mirror`) | `ballCls A.mirror r = mirror (ballCls A r)`; its proof contains an inline `RFIso (A.mirror.ball r) (A.ball r).mirror` and the lemmas `Reach (mirror) = Reach`, `Keep (mirror) = Keep` that must be extracted (§1.5, T4a) |
| mirror (finite) | `Mirror/Finite`, `Mirror/Class` (`faceType_mirror`, `faceEquiv`, `mirror_faceSucc_sameCycle`, `dIso_mirror`) | the face-type swap (T4e) |
| ball machinery | `ballCls_eq_of_embed`, `Reach_image`, `sameCycle_image_iff`, `Reach_mono`, `Reach_rot_pow`, `cls_eq_of_iso` (`BallEmbed`); `kRF`, `kRF_leftNb`, `keep_present`, `locDart`, `reach_image_of_loc`, `gs_of_loc`, `ballCls_kRF_eq_of_loc` (`BallRF`); `GEv`, `BFun`, `rootFin`, `exists_loc_embed`, `ball_stage_of_interior`, `dc_stage`, `BS_stage_eq` (`BallWindow`); `ballOfPlane_ball_eq`, `eventually_iff_of_GEv`, `gev_mono` (`BallPlane`); `exists_GEv_of_vertexExh`, `VertexExh.large`, `intV_stage_mono`, `exists_loc_embed_end` (`BallExhaust`) | window balls of the plane map and their stability |
| selectors | `Loc.leftOut_eq`, `Loc.rightOut_eq`, `Loc.sel_eq`, `pick_transport`, `selTime`, `selTime_embed`, `planeLim_eq_of_interior`, `leftOutPlane_eq_of_interior`, `rightOutPlane_eq_of_interior` (`Infinite/LocalOut`, `StageSel`, `PlaneConst`) | plane selectors = stage selectors at interior vertices |
| KState bridge | `Good.vt_eq_iff`, `kmapCM`, `leftNb_eq_rot`, `phiInv?_eq`, `phi?_eq` (`KMSW/KMap`), `IntV.not_outer`, `IntV.xor1_not_outer`, `IntV.present`, `Loc.orbit`, `vt_pD`, `endId_dart`, `edgeTime_present`, `edgeTime_lamId` | stage selectors at interior vertices = rotation-system selectors |
| faces | `faceLeftOf_exists`, `faceRightOf_exists` (`Boundary/FaceEx`), `faceSide_of_stage`, `Loc.faceId_transport` (`FaceExTransport`), `faceIdx_of_faceT`, `straddle_iff` (`Straddle`), `Inv.wf` (`faces`, `cycles`) | face labels |
| times | `planeEdgeTime_of_some`, `emb_lamId_eq`, `emb_run_coherent` (`Boundary/TimesEmb`), `evLim_planeEdgeTime_lamId` | edge times across starting points |

`KState` has no mirror: the mirror of a stage is not a stage (KMSW is not mirror-symmetric stepwise; that is the
content of Lemma 2.14). II-2 is therefore stated for `RFMapOn` and bridged to `KState` selectors at interior
vertices (§1.3 B). There is no `KState.mirror` and none should be defined.

### 1.2 What "the full structure" means, per consumer

DEPGRAPH in-edges read for `lem:2.15.left`, `lem:4.2` (and its sub-nodes), `prop:4.1#IS-*`, `arg:4.9#*`.

| consumer | frozen objects that must be transported by `I : MirrorPlaneIso ξ (Psi ξ)` | where |
|---|---|---|
| IN8 `lemma_2_15_left` (`lem:2.15#mirror-paths`; deps `def:LocalMap.mirror`, `lem:2.14`, `lem:2.15.right`, `claim:2.13#dual-properties`) | `leftOutPlane`, `rightOutPlane` (hence `leftPathPlane ↔ rightPathPlane` by induction); the time bijection `tm`. Nothing else: the statement quantifies over labels `p q : ℤ × Bool`, not over `Vtx`. | T4a-T4d1 |
| B2 `lem:4.2` and sub-nodes | **nothing** (Q-D4, §2) | - |
| `prop:4.1#IS-3-equivariance` (`betaL`, `betaR`, `betaV`, `tauK`, `xk`, `lem:4.3`) | `leftInPlane ↔ rightInPlane` (and the new `rightInPathPlane`), `betaR ξ n ↔ betaV η (tm n)`, `betaV ξ n ↔ betaR η (tm n)`, root `tm 0 = 0`, `pathTimes`; `tauK`, `xk` are half-plane objects and belong to II-3 | T4d1 (+ II-3) |
| `prop:4.1#IS-2`, `#hatprime-left-boundary`, `#hat-right-boundary`, `arg:4.9#reflection-identity`, `#reflect-dictionary`, `#q-flip`, C3 | `Glue`, `Vtx`, `instQuiverVtx` (vertex bijection and hom-bijection), `faceLeftOf ↔ faceRightOf`, `LeftFacesPlane ↔ RightFacesPlane`, `pathTimes`-sided submaps (Lemma 2.13 submap on both sides) | T4d2, T4e; the half-plane objects (`edgeEnd`, `ballOfSub`, `hatMap`, `SideEdgesHalf`, `IsBallAtSub` restrictions, `qGeod`, slices, `IsBusemann`) are II-3/II-4, **not** in this deliverable |

`planeEdgeTime` is the dictionary that *defines* `tm` (the time of the image dart, §1.4) and is intertwined by
construction. `edgeEnd` (half-plane, `ζ : ℕ → Step`) is not a plane object. Its transport is II-3: restrict the plane
isomorphism along `Lemma 2.13 submap` (`LeftFacesPlane (pathTimes n)`), which needs T4e.

### 1.3 Exact Lean statements (all elaborate)

Namespace placement is the packet's choice; none of these names is used in the project (rule 12: check before writing).

**A. II-2 on `RFMapOn` (finite, T4a).**
```lean
def RFMapOn.isLeftOut  (A : RFMapOn D) (d : D) : Bool := A.tail d && (A.rot d == d || !A.tail (A.rot d))
def RFMapOn.isRightOut (A : RFMapOn D) (d : D) : Bool := A.tail d && (A.rot⁻¹ d == d || !A.tail (A.rot⁻¹ d))
def RFMapOn.isLeftIn   (A : RFMapOn D) (d : D) : Bool :=
  A.tail (A.edgeInv d) && (A.rot⁻¹ d == d || !A.tail (A.edgeInv (A.rot⁻¹ d)))
def RFMapOn.isRightIn  (A : RFMapOn D) (d : D) : Bool :=
  A.tail (A.edgeInv d) && (A.rot d == d || !A.tail (A.edgeInv (A.rot d)))
/-- `d` is the unique selected dart in the rotation orbit (the vertex) of `d0`. -/
def RFMapOn.IsSel (A : RFMapOn D) (p : RFMapOn D → D → Bool) (d0 d : D) : Prop :=
  A.rot.SameCycle d0 d ∧ p A d = true ∧ ∀ d', A.rot.SameCycle d0 d' → p A d' = true → d' = d

theorem RFMapOn.isLeftOut_mirror  (A : RFMapOn D) : A.mirror.isLeftOut = A.isRightOut
theorem RFMapOn.isRightOut_mirror (A : RFMapOn D) : A.mirror.isRightOut = A.isLeftOut
theorem RFMapOn.isLeftIn_mirror   (A : RFMapOn D) : A.mirror.isLeftIn = A.isRightIn
theorem RFMapOn.isRightIn_mirror  (A : RFMapOn D) : A.mirror.isRightIn = A.isLeftIn
theorem RFMapOn.isSel_mirror (A : RFMapOn D) (d0 d : D) :
    A.mirror.IsSel RFMapOn.isLeftOut d0 d ↔ A.IsSel RFMapOn.isRightOut d0 d   -- and the three others
theorem RFIso.isSel_iff (h : RFIso A B) {p q} (hpq : ∀ d, q B (h.e d) = p A d) (d0 d : D) :
    A.IsSel p d0 d ↔ B.IsSel q (h.e d0) (h.e d)
```
(`mirror` keeps `edgeInv`, flags and root and inverts `rot`, so the four `isX_mirror` are `simp [RFMapOn.mirror]`;
`isLeftOut_mirror` and `isRightOut_mirror` were checked to elaborate and close by `simp`.)

**A'. Partial isomorphisms (rigidity, T4a).** This is the hypothesis package of the committed `ballCls_eq_of_embed`,
made a structure so that it can be composed, restricted and compared:
```lean
structure PartIso (A : RFMapOn D) (B : RFMapOn D') (r : ℕ) (ι : D → D') : Prop where
  inj : Set.InjOn ι (A.Keep r)
  rot : ∀ d ∈ A.Reach r, ι (A.rot d) = B.rot (ι d)
  inv : ∀ d ∈ A.Reach r, ι (A.edgeInv d) = B.edgeInv (ι d)
  miss : ∀ d ∈ A.Keep r, B.missing (ι d) = A.missing d
  tail : ∀ d ∈ A.Keep r, B.tail (ι d) = A.tail d
  root : ι A.root = B.root
theorem PartIso.ballCls_eq (h : PartIso A B r ι) : ballCls B r = ballCls A r     -- = ballCls_eq_of_embed
theorem exists_partIso_of_ballCls_eq (h : ballCls B r = ballCls A r) : ∃ ι, PartIso A B r ι
theorem PartIso.unique (h h' : PartIso A B r ι/ι') : ∀ d ∈ A.Keep r, ι d = ι' d        -- RIGIDITY
theorem PartIso.mono (h : PartIso A B r ι) (hr : r' ≤ r) : PartIso A B r' ι
theorem PartIso.comp, PartIso.mirror_both : PartIso A B r ι → PartIso A.mirror B.mirror r ι,
  PartIso.reach_image : ∀ j ≤ r, B.Reach j = ι '' A.Reach j
theorem PartIso.isSel_iff (h : PartIso A B r ι) {p q} (hpq : ∀ d ∈ A.Reach r, q B (ι d) = p A d)
    {d0 d} (hd0 : d0 ∈ A.Reach r) (hd : A.rot.SameCycle d0 d) :
    A.IsSel p d0 d ↔ B.IsSel q (ι d0) (ι d)
```
Rigidity proof: induction on the levels of `Reach` (`Reach 0` = `rot`-orbit of the root, `Reach (s+1)` = `rot`-orbits of
`edgeInv` of `Reach s`), using `Reach_rot_pow` and the `inv`/`rot` clauses of both maps; `Keep` is `Reach ∪ edgeInv ''
Reach`. `exists_partIso_of_ballCls_eq`: `Quotient.exact` gives `RFIso` of the `Fintype.equivFin`-transported balls
(`cls_eq_of_iso` reversed, with `mapIso`), extended off `Keep r` by the root; the `rot` clause needs
`(A.ball r).Reach j = ↑⁻¹' A.Reach j` for `j ≤ r` and iso-invariance of `Reach` (new, ≈ 120 lines).

**B. II-2 bridge: stage selectors = rotation-system selectors at interior vertices (T4b).**
```lean
theorem KState.leftOut_iff_isSel {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length))
    {d0 : Fin (2 * s.E.length)} (hv : IntV s (s.vt d0.1)) (e : ℕ) :
    s.leftOut (s.vt d0.1) = some e ↔
      ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel RFMapOn.isLeftOut d0 d ∧ d.1 / 2 = e
-- same shape: KState.rightOut_iff_isSel (isRightOut), KState.leftIn_iff_isSel (isLeftIn), KState.rightIn_iff_isSel (isRightIn)
```
Route: `s.leftOut v` is `pickE` of `(s.outDarts v).filter s.isLeftOut`; `outDarts v` = darts with `presentFwd` at
vertex `v`; `vt x = vt y ↔ rot.SameCycle x y` is `Good.vt_eq_iff`; `presentFwd d = tail d` and `presentBwd d = tail (edgeInv
d)` for `kRF` (flags of `kRF`, `edge_missing_iff`); `leftNb d = some (rot d)` is `leftNb_eq_rot`; `rightNb d = phi? (d xor 1) =
some (rot⁻¹ d)` is the dual of `leftNb_eq_rot` (needs the committed `phi?_eq`; new, ≈ 60 lines); the `outerCycle` clauses of
the four `isX` are false at an interior vertex by `IntV.not_outer` (`isLeftOut`, `isRightIn`) and `IntV.xor1_not_outer`
(`isRightOut`, `isLeftIn`; the reverse dart of an edge at `v` has its successor on the face at `v`). Uniqueness of the
filtered list is `IsSel`'s `∀ d'`.

**C. Window isomorphisms and the time bijection (T4c).**
```lean
def dartLab (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (d : ℕ) : Option (ℤ × Bool) :=
  (planeEdgeTime ξ a k (d / 2)).map fun t => (t, d % 2 == 1)
abbrev winRF (ξ : ℤ → Step) (K : ℕ) :=
  kRF (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _) (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega))

theorem exists_window_partIso {ξ η} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {K K' r : ℕ} (hK : ξ ∈ GEv K r) (hK' : η ∈ GEv K' r) :
    ∃ ι, PartIso (winRF ξ K).mirror (winRF η K') r ι

theorem exists_tm {ξ η} (hξ : VertexExh ξ) (hη : VertexExh η) {x : LocalMap}
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ tm : ℤ ≃ ℤ, tm 0 = 0 ∧ ∀ (j : ℤ) (σ : Bool), ∃ K K' r : ℕ, ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
      ∃ ι, PartIso (winRF ξ K).mirror (winRF η K') r ι ∧
        ∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) ∧
          dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (tm j, σ)
```
The orientation `PartIso A.mirror B` is the convenient one: `ι (rot_A⁻¹ d) = rot_B (ι d)`; and
`ballCls B r = ballCls A.mirror r` follows from `ballOfPlane_ball_eq` twice (for `ξ` with `x`, for `η` with
`x.mirror`), `LocalMap.ball_mirror` and the committed `ballCls_mirror`.

**D. The plane isomorphism (T4d1, T4d2).**
```lean
def rightInPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ        -- mirror of the frozen leftInPathPlane
  | 0, p => rightInPlane ξ p.1 p.2
  | n + 1, p => (rightInPlane ξ p.1 p.2).bind fun t => rightInPathPlane ξ n (t, false)

structure MirrorPlaneIso (ξ η : ℤ → Step) where
  tm : ℤ ≃ ℤ
  tm_zero : tm 0 = 0
  glue_iff : ∀ p q : ℤ × Bool, Glue ξ p q ↔ Glue η (tm p.1, p.2) (tm q.1, q.2)
  leftOut  : ∀ j σ, (leftOutPlane  ξ j σ).map tm = rightOutPlane η (tm j) σ
  rightOut : ∀ j σ, (rightOutPlane ξ j σ).map tm = leftOutPlane  η (tm j) σ
  leftIn   : ∀ j σ, (leftInPlane   ξ j σ).map tm = rightInPlane  η (tm j) σ
  rightIn  : ∀ j σ, (rightInPlane  ξ j σ).map tm = leftInPlane   η (tm j) σ

theorem mirrorPlaneIso_of_ballOfPlane_eq {ξ η} (hξ : VertexExh ξ) (hη : VertexExh η) {x : LocalMap}
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    Nonempty (MirrorPlaneIso ξ η)                                        -- II-1 (deterministic core)
theorem ae_mirrorPlaneIso (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, Nonempty (MirrorPlaneIso ξ (Transport.Psi ξ))          -- coup_iso, coup_law, ae_vertexExh W.dual

-- derived (T4d1)
theorem MirrorPlaneIso.leftPath  (I) (n : ℕ) (p : ℤ × Bool) :
    (leftPathPlane  ξ n p).map I.tm = rightPathPlane η n (I.tm p.1, p.2)
theorem MirrorPlaneIso.rightPath (I) (n : ℕ) (p : ℤ × Bool) :
    (rightPathPlane ξ n p).map I.tm = leftPathPlane  η n (I.tm p.1, p.2)
theorem MirrorPlaneIso.leftInPath (I) (n : ℕ) (p : ℤ × Bool) :
    (leftInPathPlane ξ n p).map I.tm = rightInPathPlane η n (I.tm p.1, p.2)
theorem MirrorPlaneIso.betaR_betaV (I) (n : ℤ) (k : ℕ+) : (betaR ξ n k).map I.tm = betaV η (I.tm n) k
theorem MirrorPlaneIso.betaV_betaR (I) (n : ℤ) (k : ℕ+) : (betaV ξ n k).map I.tm = betaR η (I.tm n) k
-- vertices and quiver (T4d2)
def MirrorPlaneIso.vtx (I) : Vtx ξ → Vtx η :=
  Quot.map (fun p : ℤ × Bool => (I.tm p.1, p.2)) (fun p q h => (I.glue_iff p q).1 h)
def MirrorPlaneIso.vtxHom (I) {v w : Vtx ξ} (j : v ⟶ w) : I.vtx v ⟶ I.vtx w :=
  ⟨I.tm j.1, congrArg I.vtx j.2.1, congrArg I.vtx j.2.2⟩
-- plus: I.vtx is a bijection (symmetric statement, below) and vtxHom is bijective on homs
```
`ae_mirrorPlaneIso` uses `ae_of_ae_map (aemeasurable_Psi W)` with `coup_law` to transfer `ae_vertexExh W.dual` to
`Psi ξ` (the equality `ballOfPlane (Psi ξ) 0 = some x.mirror` is `coup_iso` with `exists_measurable_plane`).
Symmetry: `MirrorPlaneIso η ξ` follows from the same theorem applied to `(η, ξ, x.mirror)` (`mirror_mirror`) and
rigidity gives `tm' = tm.symm`; do not prove `symm` abstractly, prove it as `tm' (tm j) = j` in T4c2.

**E. Faces (T4e1, T4e2).**
```lean
def faceTimes (ξ : ℤ → Step) : Set ℤ := {j | ∃ t, faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j}
structure MirrorFaceMap {ξ η} (I : MirrorPlaneIso ξ η) where
  fm : ℤ → ℤ
  fm_bij : Set.BijOn fm (faceTimes ξ) (faceTimes η)
  faceLeft  : ∀ t j, faceLeftOf  ξ t = some j → faceRightOf η (I.tm t) = some (fm j)
  faceRight : ∀ t j, faceRightOf ξ t = some j → faceLeftOf  η (I.tm t) = some (fm j)
theorem exists_mirrorFaceMap (hξ : VertexExh ξ) (hη : VertexExh η) (I : MirrorPlaneIso ξ η) :
    Nonempty (MirrorFaceMap I)                       -- from the same window data, not from I alone
theorem MirrorFaceMap.leftFaces  (hξ hη) (P : Set ℤ) : F.fm '' LeftFacesPlane  ξ P = RightFacesPlane η (I.tm '' P)
theorem MirrorFaceMap.rightFaces (hξ hη) (P : Set ℤ) : F.fm '' RightFacesPlane ξ P = LeftFacesPlane  η (I.tm '' P)
-- optional (needed by GEO): ξ j = face x y ↔ η (fm j) = face y x for j ∈ faceTimes ξ   (Mirror.faceType_mirror)
```
The face part is a separate structure so that IN8 does not depend on it. `exists_mirrorFaceMap` has to be proved from the
window data (`PartIso`), not from `I` (selectors and `glue_iff` do not determine faces); hence its proof re-enters
T4c's windows (T4e1 exports a "face-labelled" corollary of `exists_tm`).

### 1.4 Proof route

*Why no "gluing of ball isomorphisms".* The brief suggests gluing the compatible ball isomorphisms. The compatible
family is indexed by (window `K`, `K'`, radius `r`), and its limit is only needed pointwise on dart labels, so the proof
defines `tm j` as the time of the image of the dart labelled `(j, false)` for **any** admissible `(K, K', r, ι)` and
shows independence by rigidity. This avoids constructing an infinite carrier.

1. **Window isomorphisms** (T4c1). For `r`, `exists_GEv_of_vertexExh` gives `K_r` with `ξ ∈ GEv K r` for all `K ≥ K_r`
   (same for `η`). `ballOfPlane_ball_eq` gives `x.ball r = BFun K r ξ = ballCls (winRF ξ K) r`
   (`BS_stage_eq`), similarly `x.mirror.ball r = ballCls (winRF η K') r`; `ballCls_mirror` gives
   `ballCls (winRF η K') r = ballCls (winRF ξ K).mirror r`; `exists_partIso_of_ballCls_eq` produces `ι`.
2. **Compatibility** (T4c1). (i) radius: `PartIso.mono`. (ii) windows `K ≤ K1`: `exists_loc_embed` gives `Loc` with
   `lamId`-compatibility; `locDart` is a `PartIso (winRF ξ K) (winRF ξ K1) r` (the proof of `ballCls_kRF_eq_of_loc`
   already verifies each clause: refactor into `partIso_of_loc`, ≈ 110 lines; it needs `reach_image_of_loc` and `gs_of_loc`),
   and `PartIso.mirror_both`. Then `ι1 ∘ π_ξ` and `π_η ∘ ι` are two `PartIso`s with the same source and target, hence
   equal on `Keep r` by rigidity; labels are preserved by `π` (`emb_lamId_eq`, `evLim_planeEdgeTime_lamId`).
3. **Labels** (T4c1). Present darts of `winRF ξ K` correspond bijectively to labels `(t, σ)`, `-K ≤ t ≤ K`
   (`edgeTime_present`, `edgeTime_lamId`; `lamId` strictly increasing). `PartIso` preserves `tail` and `edgeInv`, hence
   the parity `σ` and the edge: `tm` is well defined on edges.
4. **Existence of a window containing the dart** (T4c1). Every label `(j, σ)` lies in `Reach r` of `winRF ξ K` for some
   admissible `(K, r)`: take `K1 ≥ |j|` and `r := 2 K1 + 2`; stage graphs are connected (`Good.conn`) with at most
   `2 K1 + 1` edges, so the dart is within distance `r`; choose `K ≥ K1` with `GEv K r` and push through the
   embedding (an edge-path maps to an edge-path; `Reach` is measured on vertices, `Good.vt_eq_iff`). New, ≈ 200 lines.
5. **`tm`** (T4c2). Define `tm j := the time of ι (dart (j,false))` by choice over admissible data; well defined by
   step 2; `tm 0 = 0` since `PartIso.root` and `rootFin` is the dart of `λ_0`; injective (labels injective +
   `ι` injective on `Keep`); surjective via the swapped data `(η, ξ, x.mirror)` and `tm' ∘ tm = id` by rigidity of
   `ι'' ∘ ι : PartIso A.mirror A.mirror r` against the identity (`PartIso.comp`, `mirror_both`, `symm`).
6. **Selectors** (T4d1). For `(j, σ)`: `VertexExh.large` plus `GEv K r` with the orbit of `d0` in `Reach r` gives interior
   vertices (`GPat` says every dart of `Reach r` is interior); `leftOutPlane_eq_of_interior` reduces
   `leftOutPlane ξ j σ` to `selTime KState.leftOut ξ (-K) (2K) j σ`; B turns it into `IsSel isLeftOut`; A
   (`isSel_mirror`) into `IsSel (kRF …).mirror isRightOut`; `PartIso.isSel_iff` into `IsSel (kRF η) isRightOut` at
   `ι d0`, whose label is `(tm j, σ)`; B for `η` and `rightOutPlane_eq_of_interior` finish; the selected edge's time is
   mapped by `tm` because `ι` preserves labels' edge part. The `none` case is the failure of `IsSel`.
7. **`glue_iff`** (T4d2). `Glue ξ p q` unfolds to equality of `endId` at some `a ≤ min`; by `GlueMono` it holds for all
   smaller `a`; `endId` equality is `rot.SameCycle` of the two dart labels (`Good.vt_eq_iff`, `endId_dart`); transport by
   `sameCycle_image_iff` (orbits of `Reach r` darts) and `Loc.orbit`/`exists_loc_embed` to pass between windows; the
   converse is the swapped statement.
8. **Faces** (T4e1/e2). `faceIdOfDart s d` is `rl.2.head?` for the recorded face with `d` on its cycle; recorded faces are
   `phi`-cycles of non-outer darts. With `e := ι ∘ edgeInv`, a mirror `PartIso` satisfies `e (φ_A d) = φ_B⁻¹ (e d)`
   (computed: `φ = rot⁻¹ ∘ edgeInv`), so left face of `d` in `ξ` ↔ face of `ι (d xor 1)` in `η`, i.e. the right face of the
   image edge. The face of a dart is within `Reach r` for `r ≥ dist + cycle length` (cycle length = `x + y + 2` of the
   creating step, independent of the stage by `Loc.faceId_transport`). `fm j :=` the time of the face of the image dart;
   well defined and injective by "same cycle iff same recorded face" on both sides. `LeftFacesPlane` images follow from
   `FaceAdjPlane ξ P x y ↔ FaceAdjPlane η (tm '' P) (fm y) (fm x)` (left and right faces swap) and the symmetric closure in the
   definition; surjectivity of `fm` and the existence of both faces use `faceLeftOf_exists`.

### 1.5 Packet split (Sonnet-sized, ≤ 1000 lines each; lines ±40%)

| id | content | new lemmas (main) | uses | lines | needs |
|---|---|---|---|---|---|
| **T4a** | §A, §A': selectors, `IsSel`, `PartIso` calculus, rigidity, `exists_partIso_of_ballCls_eq`, extraction of `RFMapOn.Reach_mirror/Keep_mirror` and the ball-mirror iso from `ballCls_mirror` (new file; do not edit `Mirror/Local`) | `isX_mirror`, `isSel_mirror`, `RFIso.isSel_iff`, `PartIso.{ballCls_eq, unique, mono, comp, mirror_both, symm, reach_image, isSel_iff}`, `exists_partIso_of_ballCls_eq` | `BallEmbed`, `RFIso*`, `ballCls_mirror` | 950 | frozen only |
| **T4b** | §B: four stage selector bridges (II-2 proper) | `rightNb_eq_rot_inv`, `presentFwd_eq_tail`, `presentBwd_eq`, `isX_eq_of_interior` ×4, `KState.{leftOut,rightOut,leftIn,rightIn}_iff_isSel` | `Good.vt_eq_iff`, `leftNb_eq_rot`, `phi?_eq`, `IntV.*` | 900 | T4a (defs) |
| **T4c1** | labels, `dartLab`, window `PartIso`, `partIso_of_loc`, compatibility in `K` and `r`, existence of windows containing a dart | `exists_window_partIso`, `partIso_of_loc`, `window_label_agree`, `exists_window_for_label` | `BallPlane`, `BallWindow`, `BallExhaust`, `BallRF`, `TimesEmb` | 1000 | T4a |
| **T4c2** | `exists_tm`: definition and functionality of `tm`, injectivity, surjectivity (swapped data), `tm 0 = 0` | `exists_tm`, `tm_symm` | T4c1 | 700 | T4c1 |
| **T4d1** | selectors, `MirrorPlaneIso` (without `glue_iff`: implement as `MirrorSel` structure and extend), path and `beta` corollaries, `rightInPathPlane`, `ae_mirrorPlaneIso` | `planeSel_transport`, `MirrorPlaneIso.{leftOut,…,leftPath,rightPath,leftInPath,betaR_betaV,betaV_betaR}`, `mirrorPlaneIso_of_ballOfPlane_eq`, `ae_mirrorPlaneIso` | T4b, T4c2, `PlaneConst`, `StageSel`, `coup_iso`, `coup_law` | 900 | T4b, T4c2 |
| **T4d2** | `glue_iff`, `vtx` bijection, quiver isomorphism | `glue_iff_of_partIso`, `MirrorPlaneIso.vtx_bijective`, `vtxHom_bijective` | `GlueMono`, `Good.vt_eq_iff`, `Loc.orbit` | 500 | T4c2 |
| **T4e1** | stage-level face correspondence | `partIso_phi`, `faceIdOfDart_iff_sameCycle`, `face_mem_Reach` (face of a dart is in `Reach r` for `r` large), face-type swap (optional) | `Loc.faceId_transport`, `faceIdx_of_faceT`, `faceType_mirror` | 900 | T4c1 |
| **T4e2** | `MirrorFaceMap`, `LeftFacesPlane/RightFacesPlane` images | `exists_mirrorFaceMap`, `leftFaces`, `rightFaces` | `FaceEx`, T4e1 | 700 | T4e1, T4d1 |
| *IN8* (not LL-T4) | assembly of `lemma_2_15_left` from `MirrorPlaneIso.leftPath/rightPath`, `lemma_2_15_right` for `W.dual`, `ae_of_ae_map` | `lemma_2_15_left_proof` | T4d1 | **500** (was 1500) | T4d1, IN7 |

Totals: IN8 path (T4a, T4b, T4c1, T4c2, T4d1) ≈ **4450**; plus T4d2 ≈ 4950; plus faces (T4e1, T4e2) ≈ **6550**. The old
estimate (II-1 700 + II-2 900) is superseded; II-3 (1500) and II-4 (1500) of `local-limit-design.md` §4.6 are unchanged and
are *not* covered here (II-3 needs T4e; both need the carriers of half-plane objects).
Parallelism (two agents): T4a ∥ nothing (start), then T4b ∥ T4c1, then T4c2 ∥ (T4d2 after T4c2), T4d1, then T4e1 ∥ IN8.
Fable candidate: T4c1 (window compatibility) only if a Sonnet attempt fails.

### 1.6 Risks

1. **T4c1 window-containment lemma** (step 4): edge-paths pushed through embeddings and `Reach` measured by vertices; the committed
   `reach_image_of_loc` needs the interior hypothesis, so use a path-length argument that does not (distance can only
   decrease). If it is awkward, replace "`dist ≤ 2K1+1`" by an `Nat.find` on the least `r` with the dart in `Reach r` for
   a fixed `K1` and monotonicity in `K`.
2. **`exists_partIso_of_ballCls_eq`**: class equality lives on `{d // d ∈ Keep r}` transported through `Fintype.equivFin`; the
   `(A.ball r).Reach j = ↑⁻¹' A.Reach j` bookkeeping is the unglamorous part.
3. **Face part (T4e1)**: the comparison "recorded face id" vs "φ-cycle" in a ball; the cycle must fit inside `Reach (r-1)`; the
   cycle length is fixed by the creating step, but this fact is not stated as a lemma in committed code (`faces`/`cycles`
   in `Inv.wf` give it; ≈ 150 lines of the 900).
4. The old estimates for the downstream II-3/II-4 should be re-examined once T4d2/T4e are available: they were calibrated
   on the same abstract "iso of the full structure".

### 1.7 Frozen-definition review (concerns: none against the transport)

* `RFMapOn.mirror` / `LocalMap.mirror`: inverts `rot`, keeps `edgeInv`, flags and root (so orientation is preserved:
  `tail` is not swapped). This is the reflection used in Lemma 2.15/2.14. It forces `tm` to preserve the parity
  `σ` of labels (checked above), `tm 0 = 0`, and `leftOut ↔ rightOut`, `leftIn ↔ rightIn`, `betaR ↔ betaV`, but
  **not** `betaL ↔ betaL`: the mirror of `β_n^L` (leftmost path *into* `λ_n^-`) is the *rightmost* in-path, for which there is
  no frozen name (hence the new `rightInPathPlane`). This matches `prop:4.1#IS-3-equivariance` (`φ(β̄_0^L)` is the rightmost
  path from `-∞`).
* `KState.isLeftOut/isRightOut/isLeftIn/isRightIn` are mutually mirror-symmetric on the interior (their `outerCycle` clauses
  are the only asymmetry and are false at interior vertices); `isLeftIn` uses `rightNb` and `isRightIn` uses `leftNb`, as the
  convention note requires. No change needed.
* `planeLim` takes `k → ∞` before `a → -∞` and reads the vertex `endId (shiftSeq ξ a) (j - a).toNat σ`: constant on
  interior windows by the committed `planeLim_eq_of_interior`; there is no issue.
* `faceSidePlane` labels a face by the time of the creating step (`faceIdOfDart` returns `rl.2.head?`, the new active edge); consistent
  with `stepFace` (`faces := … ++ [(nEdges ++ consumed, lam :: mEdges)]`). A mirror iso does **not** preserve this labelling
  (hence the extra bijection `fm`).
* `LeftFacesPlane`/`RightFacesPlane`: start from the left/right face of each path edge, closed under `FaceAdjPlane` in both
  directions across edges outside `P`; the sealed Lemma 2.13 submap pins them to `{j | n < j ∧ ξ j ≠ east}` etc. No issue.
* DEPGRAPH (not a frozen definition): the edges `lem:4.2#left-boundary-segment -> lem:2.15.left` and
  `def:betaV -> lem:2.15.left` over-state what the proofs use (§2.5). Reported for the orchestrator; I did not touch the graph.

## 2. Q-D4 probe: does Lemma 4.2 need Lemma 2.15 left?

### 2.1 Verdict

**No.** The printed proof of Lemma 4.2 cites only Lemma 2.13 and Definition 2.9 (`paper.txt` L2194-2212: "By Lemma 2.13 ...
by Definition 2.9 ... By the uniqueness of leftmost directed path ..."). The leftmost directed path in question is
`β_m^L`, the leftmost path **from `-∞` to** `x = λ_m^-` (Lemma 2.13's left boundary). This is `leftInPathPlane`, not the
forward `leftPathPlane` of Lemma 2.15 left. What the proof uses about `β_m^L` and `β_n^L` is:

* (F) they differ by finitely many edges ("`M_{n,∞}` is the union of `M_{n,m}` and `M_{m,∞}`, and `M_{n,m}` is finite"): a
  statement about the `UL` lists of the stages `m_{a,m}` and `m_{a,n}`;
* (U) once they share an edge they coincide from there on ("by the uniqueness of the leftmost directed path"): in the frozen
  language `betaL ξ n (k+1) = (betaL ξ n k).bind (leftInPlane ξ · false)`: the continuation is a function of the current
  edge, so it is determinism, not a theorem about merging of two paths from different starting points;
* (T) the edges of `β_m^L \ β_n^L` have times in `[n, m)` hence are non-missing edges of `M_{n,∞}`: from the sealed
  `lemma_2_13_submap`.

The rest (meeting point with `β_n`, concatenation, second claim) is Jordan-type planar argument inside `M̂_{n,∞}` plus the
leftmost property of `β_n` (a forward leftmost path stays weakly left of every other path from its vertices, i.e. the
selector property), none of which asks that two forward leftmost paths merge.

### 2.2 Why 2.15 left is *not* what is needed (and why not even 2.15 right)

Lemma 2.15 left says: for **any** two vertices the **forward** leftmost paths merge. Lemma 4.2 needs a relation between
two specific **backward** (into-`λ`) leftmost paths with one starting vertex `λ_m^-` after `λ_n^-`. The latter is the exact
mirror in time (`UL` list) of what IN7 proves for `UR` (`ur_split`, `rightTimes_finite_diff`), and it is derived from Lemma
2.13's identification `betaL ↔ UL` (committed: `betaL_eq`, `bdy_E3`, `ulT_prefix`, `ul_nodup`, `ulT_eventually`). Lemma 2.15 right is not
used (the brief allowed it; it is not necessary).

Also not needed for the *existence* of `β_n` (the other place where 2.15 left shows up in the graph): existence of the
forward leftmost path from a vertex is deterministic (every interior vertex has a unique leftmost out-dart: `exists_out` of
`PropsInOut` plus `FaceShape.vertex_shape`, already used in `Quadrant/InfGeodLocalLeft`), unlike the merging conjunct.

### 2.3 Replacement statements (all elaborate)

```lean
/-- (R-L1) `β^L_n(k+1)` is the leftmost in-edge at the tail of `β^L_n(k)`. -/
theorem betaL_succ (ξ : ℤ → Step) (n : ℤ) (k : ℕ+) :
    betaL ξ n (k + 1) = (betaL ξ n k).bind fun t => leftInPlane ξ t false
/-- (R-L2) determinism ("uniqueness of the leftmost path"): a common edge forces a common tail. -/
theorem betaL_tail_eq (ξ : ℤ → Step) {m n : ℤ} {j j' : ℕ+} {t : ℤ}
    (hm : betaL ξ m j = some t) (hn : betaL ξ n j' = some t) (i : ℕ+) :
    betaL ξ m (j + i) = betaL ξ n (j' + i)
/-- (R-L3) the specific pair: finite symmetric difference of the edge sets of `β_m^L` and `β_n^L`. -/
theorem betaL_symmDiff_finite {ξ : ℤ → Step} (hO : OscZ ξ) {n m : ℤ} (hnm : n ≤ m) :
    {t | (∃ k : ℕ+, betaL ξ n k = some t) ∧ ¬ ∃ k : ℕ+, betaL ξ m k = some t}.Finite ∧
    {t | (∃ k : ℕ+, betaL ξ m k = some t) ∧ ¬ ∃ k : ℕ+, betaL ξ n k = some t}.Finite
/-- (R-L4) the segment used by Lemma 4.2: `β^L_m \ β^L_n` is the initial segment `β^L_m[1, k]`, with times in `[n, m)`. -/
theorem betaL_segment {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {n m : ℤ} (hnm : n ≤ m) :
    ∃ k : ℕ, (∀ i : ℕ+, (∃ j : ℕ+, ∃ t, betaL ξ m i = some t ∧ betaL ξ n j = some t) ↔ k < (i : ℕ)) ∧
      (∀ i : ℕ+, (i : ℕ) ≤ k → ∃ t, betaL ξ m i = some t ∧ n ≤ t ∧ t < m)
/-- (R-L5) existence of the forward leftmost path (replaces the isSome conjuncts of `lemma_2_15_left`). -/
theorem leftPathPlane_isSome {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (n : ℕ) (p : ℤ × Bool) :
    (leftPathPlane ξ n p).isSome
```
(R-L5 is stated with `OscZ` only if the proof needs `bdy_*`; the stage argument needs only `VertexExh`; drop `hO` if
unused.)

### 2.4 Proof sketches

* **R-L1** is the second clause of the definition `leftInPathPlane ξ (n+1) p = (leftInPlane ξ p.1 p.2).bind fun t =>
  leftInPathPlane ξ n (t, false)` after `betaL ξ n k = leftInPathPlane ξ (k-1) (n, false)`: induction on `k`. ≈ 40 lines.
* **R-L2**: induction on `i` from R-L1. ≈ 30 lines.
* **R-L3** (≈ 350 lines, mirror of IN7 MG-a for `UL`). New `ul_split`: for `N, m`, `UL (stageN ζ (N+m)) = P ++ X` with
  `P` a prefix of `UL (stageN ζ N)` and `|X| ≤ m` (`stepEast`: `UL ++ [e]`; `stepFace`: `UL.take (k-1-sU) ++ [lam]`;
  induction exactly as `ur_split`, with `take` instead of `drop`). Reversed (position `k` counted from the active edge,
  as `ulT`): `UL_rev(m) = X_rev ++ P_rev` and `P_rev` is the suffix of `UL_rev(n)` after the `q ≤ Σ x_t` removed edges
  (`q` bounded by the total face width `Σ_{n<t≤m} x_t`). With `betaL_eq` (E3: `∀ᶠ a, ulT ξ n a k = some t`) at finitely many
  indices (`Filter.eventually_all_finset`) this gives: `β_m^L(k) ∈ β_n^L` for `k > |X|`, and `β_n^L(k) ∈ β_m^L` for `k > q`, so the
  two differences lie in the finite initial segments. No dependence on `a`: only membership is claimed, and `ul_nodup`
  is not needed.
* **R-L4**: let `S := {i | β_m^L(i) ∉ β_n^L}`. Finite by R-L3; downward closed (equivalently `[1,k]`) by R-L2: if `β_m^L(i) ∈ β_n^L` then
  all later ones are; `k := sup S`. Times in `[n, m)`: `t ∈ β_m^L` has `t < m` (`lemma_2_13_submap`, last two clauses);
  suppose `t < n`. `t` borders the left face `j0 := faceLeftOf ξ t` (exists: `faceLeftOf_exists`), and `j0 ∈
  LeftFacesPlane ξ (pathTimes ξ m)` by the definition, so `m < j0` and `ξ j0 ≠ east` by clause 1 of `lemma_2_13_submap` at
  `m`; hence `j0 ∈ LeftFacesPlane ξ (pathTimes ξ n)` by clause 1 at `n`; clause 3 at `n` read for `t < n`
  (`t ∉ {n ≤ ·}`) forces `∃ k, betaL ξ n k = some t`, i.e. `t ∈ β_n^L`, contradicting `i ∈ S`.
* **R-L5** (≈ 450 lines): at an interior vertex `v` of `Good s`, `s.outDarts v ≠ []` (`exists_out`/`IntV.present`) and the
  out-darts form one contiguous block of the rotation orbit with a non-out dart on both sides (`vertex_shape`, exactly two
  switch corners; both cannot be absent since interior vertices have in- and out-edges, `PropsInOut`), so exactly one out-dart
  `d` has `¬ tail (rot d)`; the `outerCycle` clause is vacuous. Then `leftOutPlane_eq_of_interior` identifies the plane
  selector with its time, `VertexExh` makes every `(t, σ)` interior in some stage, and induction on `n`. Same
  shape as `rightOutPlane_isSome` (IN7) but via the selector shape instead of the `UR` boundary (forward leftmost paths are
  not stage boundaries, `maps-side-design.md` §5.2).

### 2.5 Consequences for the plan

* **B2 (S41.2-S41.3)**: needs `lemma_2_13_boundaries` (sealed), `lemma_2_13_submap` (sealed), `prop_2_11_limit_properties`
  (sealed), and the new `betaL_*`/`leftPathPlane_isSome` helpers (≈ 870 lines in one packet, call it **B2-pre**). It does **not** need
  `lemma_2_15_left`, IN8, or any LL-T4 packet. `section34-design.md` §8.3's last bullet is confirmed: B2, B3, B4, B5a, B6,
  B7, B8 are no longer gated by LL-T1..T4/IN8 (note: LL-T1..T3 are committed anyway; the live gate was LL-T4 -> IN8).
  The critical path to `thm_1_6` drops by IN8 (500 after T4) and the whole LL-T4 elapsed time.
* **What still needs II-1/II-2** (`MirrorPlaneIso`): `lemma_2_15_left` (the anchor itself, IN8), and LL-T5 (GEO), LL-T6a
  (`prop_4_1` independence), LL-T6b (Arg 4.9, `prop_1_8_*`, H-iid of `lemma_4_12`), C3. For `thm_1_6` itself the common
  admissible sequence for `x_k` needs only 2.15 *right* (S16.5, IN7, sealed).
* **DEPGRAPH corrections for the orchestrator** (I did not edit): `lem:4.2#left-boundary-segment` DEPS should replace
  `lem:2.15.left` by the helper nodes R-L2/R-L3/R-L4 (the edge note "uniqueness of leftmost directed path" is determinism of
  `β^L`); `def:betaV` DEPS keep only the *existence* part of `lem:2.15.left` (R-L5), not the merging conjunct.
* **`section34-design.md` S41.2/S41.3 rows** list "Lemma 2.15 left (IN8) for `β_m^L` vs `β_n^L`": replace by "R-L2..R-L5
  (llt4-design §2)".

## 3. Summary of changes to the schedule

| item | before | after |
|---|---|---|
| B2 gate | LL-T4 + IN8 (4.6k + 1.5k) | B2-pre ≈ 870 (deterministic) |
| LL-T4 (II-1, II-2) | 1.6k (+ II-3, II-4 3.0k) | ≈ 4.5k to IN8, ≈ 6.5k with faces; II-3/II-4 unchanged |
| IN8 | 1.5k | ≈ 0.5k after T4d1 |
| Q-D4 | open | closed: Lemma 4.2 does not use Lemma 2.15 (any case) |
