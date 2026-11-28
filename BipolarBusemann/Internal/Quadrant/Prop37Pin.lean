/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Root
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab5
public import BipolarBusemann.Internal.Quadrant.BeadRestrictUnique

/-!
# Prop 3.7, the pinned finite sides have the root in `Qroot` position (packet G6b; G4)

* `rotIter_persist`: the rotation orbit of a dart at a non-sink bead vertex is the same in all later stages;
* `ksubdm_source`: the vertex `0` is a source of every restriction of a stage;
* `pinned_root_left`, `pinned_root_right`: for a `KSubDM` restriction `M0` of a late stage to an edge
  set `D1 ⊆ D` containing the first edge of the geodesic, rooted (marked dart) at the boundary dart of
  the root edge, the dart of `M0` of the first edge of the geodesic satisfies `Qroot`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod

variable {ζ : ℕ → Step}

theorem rotIter_persist (hg : BeadGood ζ) {m k : ℕ} (hc : IsCut ζ m) (hk : m ≤ k) {d : ℕ}
    (hd : d < 2 * (stageN ζ m).E.length) (hv : cutInt ζ m ((stageN ζ m).vt d)) :
    ∀ j, (stageN ζ k).rotIter? j d = (stageN ζ m).rotIter? j d := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [KState.rotIter?, ih]
    cases hj : (stageN ζ m).rotIter? j d with
    | none => rfl
    | some z =>
      obtain ⟨hzl, hzv⟩ := rotIter_vt (KState.good_stageN ζ m) j d hd z hj
      simp only [Option.bind_some]
      exact leftNb_persist hg hc hk hzl (by rw [hzv]; exact hv)

theorem head_ne_zero_stage (hg : BeadGood ζ) {k e : ℕ} (he : e < (stageN ζ k).E.length) :
    ((stageN ζ k).edge e).head ≠ 0 := by
  obtain ⟨m', hm', hc'⟩ := exists_cut_ge hg k
  have hel : e < (stageN ζ m').E.length := lt_of_lt_of_le he (KState.stageN_E_mono ζ hm')
  obtain ⟨-, -, -, -, -, hhead0, -⟩ := lemma_3_8_second hg.1 hc'.1
  obtain ⟨-, h2⟩ := KState.stageN_edge_ends ζ hm' he
  rw [← h2]
  exact hhead0 e hel

section KSubDMLemmas

variable {s : KState} {N : ℕ} {D Xm : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}

theorem ksubdm_rot_vt (hs : KState.Good s) (K : KSubDM s D Xm o M) (x : Fin N) :
    s.vt (K.e (M.rot x)).1 = s.vt (K.e x).1 := by
  obtain ⟨m, -, hm, -⟩ := K.rot x
  exact (rotIter_vt hs m _ (K.e x).2.1 _ hm).2

theorem ksubdm_sameCycle_vt (hs : KState.Good s) (K : KSubDM s D Xm o M) {x y : Fin N}
    (h : M.rot.SameCycle x y) : s.vt (K.e y).1 = s.vt (K.e x).1 := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  rw [← hi]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ksubdm_rot_vt hs K, ih]

end KSubDMLemmas

theorem ksubdm_source (hg : BeadGood ζ) {k : ℕ} {N : ℕ} {D Xm : Set ℕ} {o : ℕ}
    {M : DirectedMapWithMissing (Fin N)} (K : KSubDM (stageN ζ k) D Xm o M) {g0 : Fin N}
    (hv : (stageN ζ k).vt (K.e g0).1 = 0) : IsSourceV M (dartTailVertex M g0) := by
  have hs := KState.good_stageN ζ k
  rintro ⟨u, d, hm, ht, hu, hv'⟩
  have hsc : M.rot.SameCycle (M.edgeInv d) g0 := Quotient.exact hv'
  have h1 := ksubdm_sameCycle_vt hs K hsc
  have hd := (K.e d).2
  have htd := (K.tail d).mp ht
  rw [K.edgeInv, KState.vt_xor1] at h1
  have h2 : (stageN ζ k).en (K.e d).1 = ((stageN ζ k).edge ((K.e d).1 / 2)).head := by
    unfold KState.en; simp [htd.1]
  have := head_ne_zero_stage hg (show (K.e d).1 / 2 < (stageN ζ k).E.length by omega)
  rw [h2] at h1
  omega

namespace BeadPiece

variable {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)

/-- A rotation step of the piece is a first return of the stage rotation to the dart set of the piece. -/
theorem rot_stage (hg : BeadGood ζ) (hc : IsCut ζ m) (a b : Fin BP.Nl) (hab : BP.Ml.rot a = b) :
    ∃ t, 0 < t ∧ (stageN ζ m).rotIter? t (BP.K.e (BP.ι a)).1 = some (BP.K.e (BP.ι b)).1 ∧
      ∀ j, 0 < j → j < t → ∀ z, (stageN ζ m).rotIter? j (BP.K.e (BP.ι a)).1 = some z →
        z / 2 ∉ SideEdgesHalf ζ (Set.range BP.p) side := by
  obtain ⟨t, ht, hrot, hmin⟩ := BP.hR.2.1 a
  have hs := KState.good_stageN ζ m
  refine ⟨t, ht, ?_, ?_⟩
  · rw [rotIter_kiso hs BP.K t (BP.ι a), hrot, hab]
  · intro j hj hjt z hz
    rw [rotIter_kiso hs BP.K j (BP.ι a)] at hz
    have hz' := Option.some.inj hz
    intro hmem
    apply hmin j hj hjt
    have : eid BP.K ((BP.M.rot)^[j] (BP.ι a)) ∈ SideEdgesHalf ζ (Set.range BP.p) side := by
      unfold eid; rw [hz']; exact hmem
    exact (BP.eid_mem hg hc _).mp this

end BeadPiece

theorem ksubdm_rot_eq {s : KState} {N : ℕ} {D Xm : Set ℕ} {o : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KSubDM s D Xm o M) (x : Fin N) {t T : ℕ} (ht : 0 < t)
    (hT : s.rotIter? t (K.e x).1 = some T) (hTD : T < 2 * s.E.length ∧ T / 2 ∈ D)
    (hmin : ∀ j, 0 < j → j < t → ∀ z, s.rotIter? j (K.e x).1 = some z →
      ¬ (z < 2 * s.E.length ∧ z / 2 ∈ D)) : (K.e (M.rot x)).1 = T := by
  obtain ⟨t', ht', hr', hmin'⟩ := K.rot x
  rcases lt_trichotomy t' t with h | h | h
  · exact absurd ⟨(K.e (M.rot x)).2.1, (K.e (M.rot x)).2.2⟩ (hmin t' ht' h _ hr')
  · subst h
    rw [hT] at hr'
    exact (Option.some.inj hr').symm
  · exact absurd hTD (hmin' t ht h T hT)

theorem root_vt (hg : BeadGood ζ) {X : XDPKind} {q side : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q side m) (hc : IsCut ζ m) :
    (stageN ζ m).vt (2 * BP.p 0) = 0 := by
  obtain ⟨side', s, t, h⟩ := exists_cutSetup BP.hb BP.hSS
  obtain ⟨g0, hQ, hval⟩ := BP.exists_root hg hc
  rw [← hval]
  have hv : IsSourceV BP.M (dartTailVertex BP.M (BP.ι g0)) := by
    have := hQ.1
    rw [BP.hF3, vmap_tail BP.hR] at this
    exact this
  have := (isSourceV_iff_vid hg.1 hc.1 BP.K _).mp hv
  rw [vid_tail] at this
  exact this

theorem ul_pos (hg : BeadGood ζ) (m : ℕ) : 0 < (stageN ζ m).UL.length := by
  have := UL_length_stageN hg.1 m
  have := hg.1 m
  omega

/-- The first return structure at the vertex `0`, left side. -/
theorem pinned_root_left (hg : BeadGood ζ) {X : XDPKind} {q : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q true m) (hc : IsCut ζ m) (hcI : cutInt ζ m 0) {k : ℕ} (hk : m ≤ k)
    {D1 : Set ℕ} (hD1 : D1 ⊆ SideEdgesHalf ζ (Set.range BP.p) true) {N0 : ℕ}
    {M0 : DirectedMapWithMissing (Fin N0)}
    {o0 : ℕ} (ho0 : o0 = 2 * (stageN ζ m).UL[0]'(ul_pos hg m))
    (K3 : KSubDM (stageN ζ k) D1 ∅ o0 M0) (hp0 : BP.p 0 ∈ D1) :
    ∃ g0, (K3.e g0).1 = 2 * BP.p 0 ∧ Qroot true M0 g0 := by
  have hs := KState.good_stageN ζ m
  have hEm := E_length_at_cut hg.1 hc.1
  have hEk := KState.stageN_E_mono ζ hk
  obtain ⟨g0', hQ', hval'⟩ := BP.exists_root hg hc
  obtain ⟨y0, hrot, hy0K⟩ := BP.exists_rot_link_left hg hc hQ'
  obtain ⟨t, ht, hrt, hmint⟩ := BP.rot_stage hg hc y0 g0' hrot
  have hP0lt : 2 * BP.p 0 < 2 * (stageN ζ k).E.length := by
    have := (BP.K.e (BP.ι g0')).2
    omega
  have h2m : 2 * BP.p 0 < 2 * (stageN ζ m).E.length := by
    have := (BP.K.e (BP.ι g0')).2
    omega
  let g0 := K3.e.symm ⟨2 * BP.p 0, hP0lt, by simpa using hp0⟩
  have hg0 : (K3.e g0).1 = 2 * BP.p 0 := by simp [g0]
  have hS : (BP.K.e (BP.ι y0)).1 = 2 * (stageN ζ m).UL[0]'(ul_pos hg m) := hy0K
  have hSlt : (BP.K.e (BP.ι y0)).1 < 2 * (stageN ζ m).E.length := (BP.K.e (BP.ι y0)).2
  have hvS : cutInt ζ m ((stageN ζ m).vt (BP.K.e (BP.ι y0)).1) := by
    have h0 := ul_tail_eq hg hc (i := 0) (ul_pos hg m)
    rw [leftBdy_zero] at h0
    rw [hS, KState.vt_fwd]
    have := Option.some.inj h0
    rw [← this]; exact hcI
  have hper := rotIter_persist hg hc hk hSlt hvS
  have hrot0 : (K3.e M0.outer).1 = (BP.K.e (BP.ι y0)).1 := by rw [K3.outer, ho0, hS]
  have hrk : (K3.e (M0.rot M0.outer)).1 = 2 * BP.p 0 := by
    refine ksubdm_rot_eq K3 M0.outer ht ?_ ⟨hP0lt, by simpa using hp0⟩ ?_
    · rw [hrot0, hper t, hrt, hval']
    · intro j hj hjt z hz
      rw [hrot0, hper j] at hz
      rintro ⟨-, hzD⟩
      exact hmint j hj hjt z hz (hD1 hzD)
  have hroot : M0.rot M0.outer = g0 := by
    apply K3.e.injective
    apply Subtype.ext
    rw [hrk, hg0]
  refine ⟨g0, hg0, ksubdm_source hg K3 ?_, ?_⟩
  · rw [hg0, vt_stage_old hk h2m]
    exact root_vt hg BP hc
  · simp only [↓reduceIte]
    have hφ : M0.toCombinatorialMap.faceSucc (M0.edgeInv g0) = M0.outer := by
      change M0.rot.symm (M0.edgeInv (M0.edgeInv g0)) = M0.outer
      rw [M0.edgeInv_invol, ← hroot]; simp
    rw [← outer_faceSucc_iff, hφ]
    exact Equiv.Perm.SameCycle.refl _ _

/-- The first return structure at the vertex `0`, right side. -/
theorem pinned_root_right (hg : BeadGood ζ) {X : XDPKind} {q : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q false m) (hc : IsCut ζ m) (hcI : cutInt ζ m 0) {k : ℕ} (hk : m ≤ k)
    {D1 : Set ℕ} (hD1 : D1 ⊆ SideEdgesHalf ζ (Set.range BP.p) false) {N0 : ℕ}
    {M0 : DirectedMapWithMissing (Fin N0)}
    {o0 : ℕ} (ho0 : o0 = 2 * (stageN ζ m).LR[0]'(List.length_pos_iff.mpr (inv_stageN ζ m).lrne) + 1)
    (K3 : KSubDM (stageN ζ k) D1 ∅ o0 M0) (hp0 : BP.p 0 ∈ D1) :
    ∃ g0, (K3.e g0).1 = 2 * BP.p 0 ∧ Qroot false M0 g0 := by
  have hs := KState.good_stageN ζ m
  have hEm := E_length_at_cut hg.1 hc.1
  have hEk := KState.stageN_E_mono ζ hk
  obtain ⟨g0', hQ', hval'⟩ := BP.exists_root hg hc
  obtain ⟨z0, hrot, hz0K⟩ := BP.exists_rot_link_right hg hc hQ'
  obtain ⟨t, ht, hrt, hmint⟩ := BP.rot_stage hg hc g0' _ hrot
  have hP0lt : 2 * BP.p 0 < 2 * (stageN ζ k).E.length := by
    have := (BP.K.e (BP.ι g0')).2
    omega
  have h2m : 2 * BP.p 0 < 2 * (stageN ζ m).E.length := by
    have := (BP.K.e (BP.ι g0')).2
    omega
  let g0 := K3.e.symm ⟨2 * BP.p 0, hP0lt, by simpa using hp0⟩
  have hg0 : (K3.e g0).1 = 2 * BP.p 0 := by simp [g0]
  have hSlt : (BP.K.e (BP.ι g0')).1 < 2 * (stageN ζ m).E.length := (BP.K.e (BP.ι g0')).2
  have hvS : cutInt ζ m ((stageN ζ m).vt (BP.K.e (BP.ι g0')).1) := by
    rw [hval', root_vt hg BP hc]; exact hcI
  have hper := rotIter_persist hg hc hk hSlt hvS
  have hrot0 : (K3.e g0).1 = (BP.K.e (BP.ι g0')).1 := by rw [hg0, hval']
  have hout : (K3.e (M0.edgeInv M0.outer)).1 =
      2 * (stageN ζ m).LR[0]'(List.length_pos_iff.mpr (inv_stageN ζ m).lrne) := by
    rw [K3.edgeInv, K3.outer, ho0, KState.xor1_odd]
  have hTe : (BP.K.e (BP.ι (BP.Ml.edgeInv z0))).1 =
      2 * (stageN ζ m).LR[0]'(List.length_pos_iff.mpr (inv_stageN ζ m).lrne) := by
    rw [BP.hR.1, BP.K.edgeInv, hz0K, KState.xor1_odd]
  have hrk : (K3.e (M0.rot g0)).1 = (K3.e (M0.edgeInv M0.outer)).1 := by
    have hTD : (K3.e (M0.edgeInv M0.outer)).1 < 2 * (stageN ζ k).E.length ∧
        (K3.e (M0.edgeInv M0.outer)).1 / 2 ∈ D1 := ⟨(K3.e _).2.1, (K3.e _).2.2⟩
    refine ksubdm_rot_eq K3 g0 ht (T := (K3.e (M0.edgeInv M0.outer)).1) ?_ hTD ?_
    · rw [hrot0, hper t, hrt, hTe, hout]
    · intro j hj hjt z hz
      rw [hrot0, hper j] at hz
      rintro ⟨-, hzD⟩
      exact hmint j hj hjt z hz (hD1 hzD)
  have hroot : M0.rot g0 = M0.edgeInv M0.outer := by
    apply K3.e.injective
    apply Subtype.ext
    exact hrk
  refine ⟨g0, hg0, ksubdm_source hg K3 ?_, ?_⟩
  · rw [hg0, vt_stage_old hk h2m]
    exact root_vt hg BP hc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hφ : M0.toCombinatorialMap.faceSucc M0.outer = g0 := by
      change M0.rot.symm (M0.edgeInv M0.outer) = g0
      rw [← hroot]; simp
    rw [← hφ, outer_faceSucc_iff]
    exact Equiv.Perm.SameCycle.refl _ _

/-- The pinned root, both sides. -/
theorem pinned_root (hg : BeadGood ζ) {X : XDPKind} {q side : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q side m) (hc : IsCut ζ m) (hcI : cutInt ζ m 0) {k : ℕ} (hk : m ≤ k)
    {D1 : Set ℕ} (hD1 : D1 ⊆ SideEdgesHalf ζ (Set.range BP.p) side) {N0 : ℕ}
    {M0 : DirectedMapWithMissing (Fin N0)} {e0 : ℕ} (he0 : markEdgeZ ζ side = some e0) {o0 : ℕ}
    (ho0 : o0 = 2 * e0 + (if side then 0 else 1)) (K3 : KSubDM (stageN ζ k) D1 ∅ o0 M0)
    (hp0 : BP.p 0 ∈ D1) :
    ∃ g0, (K3.e g0).1 = 2 * BP.p 0 ∧ Qroot side M0 g0 := by
  cases side
  · have hLR : 0 < (stageN ζ m).LR.length := List.length_pos_iff.mpr (inv_stageN ζ m).lrne
    have h1 : e0 = (stageN ζ m).LR[0] := by
      unfold markEdgeZ at he0
      simp only [Bool.false_eq_true, ↓reduceIte] at he0
      rw [lrEntry_eq ζ hLR] at he0
      exact (Option.some.inj he0).symm
    exact pinned_root_right hg BP hc hcI hk hD1 (by rw [ho0, h1]; simp) K3 hp0
  · have h1 : e0 = (stageN ζ m).UL[0]'(ul_pos hg m) := by
      unfold markEdgeZ at he0
      simp only [↓reduceIte] at he0
      rw [ulEntry_at_cut hg.1 hc.1 hc.2 (ul_pos hg m)] at he0
      rw [List.getElem?_eq_getElem (ul_pos hg m)] at he0
      exact (Option.some.inj he0).symm
    exact pinned_root_left hg BP hc hcI hk hD1 (by rw [ho0, h1]; simp) K3 hp0

theorem BeadPiece.p0_lt (hg : BeadGood ζ) {X : XDPKind} {q side : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q side m) (hc : IsCut ζ m) : BP.p 0 < m + 1 := by
  obtain ⟨g0, -, hval⟩ := BP.exists_root hg hc
  have := (BP.K.e (BP.ι g0)).2
  have hE := E_length_at_cut hg.1 hc.1
  omega

theorem BeadPiece.edgeEnd_p0 (hg : BeadGood ζ) {X : XDPKind} {q side : Bool} {m : ℕ}
    (BP : BeadPiece ζ X q side m) (hc : IsCut ζ m) : edgeEnd ζ (BP.p 0) false = some 0 := by
  have hE := E_length_at_cut hg.1 hc.1
  have h1 := root_vt hg BP hc
  have h2 := BP.p0_lt hg hc
  rw [KState.vt_fwd] at h1
  rw [edgeEnd_tail_eq ζ (show BP.p 0 < (stageN ζ m).E.length by omega), h1]

end BipolarBusemann.Internal.Quadrant

end
