module

public import Mathlib
public import BipolarBusemann.Internal.Transport.TimeMap
public import BipolarBusemann.Internal.Transport.SelBridgeSel
public import BipolarBusemann.Internal.Transport.MirrorSelIn

/-!
# Selectors are transported by the time bijection (packet LL-T4d1, part 2)

* `PartIso.isLeftOut_eq`, ...: the four dart predicates are invariant under partial isomorphisms;
* `vt_of_label`: the vertex id of a labelled dart is the `endId` of its label;
* `planeSel_transport`: generic transport of a plane selector `planeLim f ξ` to `planeLim g η` along a
  time map `tm` (a `TmData` family), for stage selectors `f`, `g` whose rotation-system forms are mirror
  partners;
* `leftOutPlane_transport`, `rightOutPlane_transport`, `leftInPlane_transport`, `rightInPlane_transport`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState Filter

variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-! ### Dart predicates are invariant under partial isomorphisms -/

theorem PartIso.beq_eq {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'} (h : PartIso A B r ι)
    {x y : D} (hx : x ∈ A.Keep r) (hy : y ∈ A.Keep r) : (ι x == ι y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun e => h.inj hx hy e, fun e => by rw [e]⟩

theorem PartIso.rot_inv_mem {A : RFMapOn D} {r : ℕ} {d : D} (hd : d ∈ A.Reach r) :
    A.rot⁻¹ d ∈ A.Reach r := (Reach_rot_iff A r _).2 (by simpa using hd)

theorem PartIso.rot_inv_apply {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}
    (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : ι (A.rot⁻¹ d) = B.rot⁻¹ (ι d) := by
  have := h.rot _ (PartIso.rot_inv_mem hd)
  have e : A.rot (A.rot⁻¹ d) = d := by simp
  rw [e] at this
  rw [this]; simp

theorem PartIso.isLeftOut_eq {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}
    (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : B.isLeftOut (ι d) = A.isLeftOut d := by
  have hk : d ∈ A.Keep r := Or.inl hd
  have hrk : A.rot d ∈ A.Keep r := Or.inl ((Reach_rot_iff A r d).1 hd)
  unfold RFMapOn.isLeftOut
  rw [← h.rot d hd, h.tail _ hk, h.tail _ hrk, h.beq_eq hrk hk]

theorem PartIso.isRightOut_eq {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}
    (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : B.isRightOut (ι d) = A.isRightOut d := by
  have hk : d ∈ A.Keep r := Or.inl hd
  have hrk : A.rot⁻¹ d ∈ A.Keep r := Or.inl (PartIso.rot_inv_mem hd)
  unfold RFMapOn.isRightOut
  rw [← h.rot_inv_apply hd, h.tail _ hk, h.tail _ hrk, h.beq_eq hrk hk]

theorem PartIso.isLeftIn_eq {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}
    (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : B.isLeftIn (ι d) = A.isLeftIn d := by
  have hk : d ∈ A.Keep r := Or.inl hd
  have hr : A.rot⁻¹ d ∈ A.Reach r := PartIso.rot_inv_mem hd
  have hrk : A.rot⁻¹ d ∈ A.Keep r := Or.inl hr
  unfold RFMapOn.isLeftIn
  rw [← h.rot_inv_apply hd, ← h.inv d hd, ← h.inv _ hr, h.tail _ (PartIso.edgeInv_mem_keep A hd),
    h.tail _ (PartIso.edgeInv_mem_keep A hr), h.beq_eq hrk hk]

theorem PartIso.isRightIn_eq {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}
    (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : B.isRightIn (ι d) = A.isRightIn d := by
  have hk : d ∈ A.Keep r := Or.inl hd
  have hr : A.rot d ∈ A.Reach r := (Reach_rot_iff A r d).1 hd
  have hrk : A.rot d ∈ A.Keep r := Or.inl hr
  unfold RFMapOn.isRightIn
  rw [← h.rot d hd, ← h.inv d hd, ← h.inv _ hr, h.tail _ (PartIso.edgeInv_mem_keep A hd),
    h.tail _ (PartIso.edgeInv_mem_keep A hr), h.beq_eq hrk hk]

theorem PartIso.reach_of_sameCycle {A : RFMapOn D} {r : ℕ} {d d' : D} (hd : d ∈ A.Reach r)
    (h : A.rot.SameCycle d d') : d' ∈ A.Reach r := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  exact Reach_rot_pow A r hd i

/-! ### Vertices of labelled darts -/

/-- The vertex id of a labelled dart of the window map is the `endId` of its label. -/
theorem vt_of_label (ξ : ℤ → Step) (K : ℕ) {d : ℕ} {j : ℤ} {σ : Bool}
    (hl : dartLab ξ (-(K : ℤ)) (2 * K) d = some (j, σ)) :
    (stage ξ (-(K : ℤ)) (2 * K)).vt d = endId (shiftSeq ξ (-(K : ℤ))) (j - -(K : ℤ)).toNat σ := by
  obtain ⟨i, hik, hlam, hj, hσ⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hl
  have e1 : (j - -(K : ℤ)).toNat = i := by omega
  rw [e1, endId_eq_edge_ends (shiftSeq ξ (-(K : ℤ))) hik σ]
  have hd2 : d = 2 * (d / 2) + d % 2 := by omega
  cases hm : decide (d % 2 = 1) with
  | false =>
    have h0 : d % 2 = 0 := by
      have := of_decide_eq_false hm; omega
    have : σ = false := by rw [hσ]; simp [h0]
    subst this
    have hd' : d = 2 * (d / 2) := by omega
    show (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).vt d = _
    rw [hd', vt_fwd, hlam]; simp
  | true =>
    have h1 : d % 2 = 1 := of_decide_eq_true hm
    have : σ = true := by rw [hσ]; simp [h1]
    subst this
    have hd' : d = 2 * (d / 2) + 1 := by omega
    show (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).vt d = _
    rw [hd', vt_bwd, hlam]; simp

/-! ### The generic transport -/

/-- **Generic selector transport.**  Let `tm` be a time map for the mirror windows (`TmData` for every
label).  If `f` and `g` are stage selectors whose rotation-system forms `p`, `q` are mirror partners,
and the plane limits are constant on interior windows, then `planeLim g η` is the `tm`-image of
`planeLim f ξ`. -/
theorem planeSel_transport {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j))
    (f g : KState → ℕ → Option ℕ)
    (p q : ∀ {D : Type} [Fintype D] [DecidableEq D], RFMapOn D → D → Bool)
    (hfB : ∀ {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) {d0 : Fin (2 * s.E.length)},
      IntV s (s.vt d0.1) → ∀ e : ℕ, f s (s.vt d0.1) = some e ↔
        ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel p d0 d ∧ d.1 / 2 = e)
    (hgB : ∀ {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) {d0 : Fin (2 * s.E.length)},
      IntV s (s.vt d0.1) → ∀ e : ℕ, g s (s.vt d0.1) = some e ↔
        ∃ d : Fin (2 * s.E.length), (kRF s hs r0).IsSel q d0 d ∧ d.1 / 2 = e)
    (hfC : ∀ (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}, a₀ ≤ j → (j - a₀).toNat ≤ k₀ →
      IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ) →
        planeLim f ξ j σ = selTime f ξ a₀ k₀ j σ)
    (hgC : ∀ (ξ : ℤ → Step) (j : ℤ) (σ : Bool) {a₀ : ℤ} {k₀ : ℕ}, a₀ ≤ j → (j - a₀).toNat ≤ k₀ →
      IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (j - a₀).toNat σ) →
        planeLim g ξ j σ = selTime g ξ a₀ k₀ j σ)
    (hM : ∀ {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (d0 d : D),
      A.IsSel p d0 d ↔ A.mirror.IsSel q d0 d)
    (hP : ∀ {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
      {A : RFMapOn D} {B : RFMapOn D'} {r : ℕ} {ι : D → D'}, PartIso A B r ι →
        ∀ d ∈ A.Reach r, q B (ι d) = q A d)
    (j : ℤ) (σ : Bool) :
    (planeLim f ξ j σ).map tm = planeLim g η (tm j) σ := by
  obtain ⟨K, K', r, hK, hK', ι, hι, d, hd, hl, hl'⟩ := htm j σ
  have hGS : ∀ y ∈ (winRF ξ K).Reach r, IntV (stage ξ (-(K : ℤ)) (2 * K)) ((stage ξ (-(K : ℤ)) (2 * K)).vt y.1) :=
    (GS_stage_iff ξ (-(K : ℤ)) K r).2 hK
  have hGS' : ∀ y ∈ (winRF η K').Reach r,
      IntV (stage η (-(K' : ℤ)) (2 * K')) ((stage η (-(K' : ℤ)) (2 * K')).vt y.1) :=
    (GS_stage_iff η (-(K' : ℤ)) K' r).2 hK'
  have hvd := vt_of_label ξ K hl
  have hvd' := vt_of_label η K' hl'
  obtain ⟨i0, hi0, -, hj0, -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hl
  obtain ⟨i1, hi1, -, hj1, -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hl'
  have hdm : d ∈ (winRF ξ K).mirror.Reach r := by rw [RFMapOn.Reach_mirror]; exact hd
  have hιd : ι d ∈ (winRF η K').Reach r := hι.maps_reach hdm
  rw [hfC ξ j σ (a₀ := -(K : ℤ)) (k₀ := 2 * K) (by omega) (by omega)
      (by rw [← hvd]; exact hGS d hd),
    hgC η (tm j) σ (a₀ := -(K' : ℤ)) (k₀ := 2 * K') (by omega) (by omega)
      (by rw [← hvd']; exact hGS' _ hιd)]
  unfold selTime
  rw [← hvd, ← hvd']
  have hpq : ∀ y ∈ (winRF ξ K).mirror.Reach r, q (winRF η K') (ι y) = q (winRF ξ K).mirror y :=
    fun y hy => hP hι y hy
  have hsame : ∀ y, (winRF ξ K).rot.SameCycle d y ↔ (winRF ξ K).mirror.rot.SameCycle d y :=
    fun y => ((winRF ξ K).mirror_rot_sameCycle d y).symm
  -- the stage selection at `ι d` is the image of the stage selection at `d`
  rcases hfe : f (stage ξ (-(K : ℤ)) (2 * K)) ((stage ξ (-(K : ℤ)) (2 * K)).vt d.1) with _ | e
  · -- `none`
    simp only [Option.bind_none, Option.map_none]
    rcases hge : g (stage η (-(K' : ℤ)) (2 * K')) ((stage η (-(K' : ℤ)) (2 * K')).vt (ι d).1) with _ | e''
    · rfl
    · exfalso
      obtain ⟨d'', hsel, -⟩ := (hgB (good_stage η _ _) _ (hGS' _ hιd) e'').1 hge
      have hd''R : d'' ∈ (winRF η K').Reach r := PartIso.reach_of_sameCycle hιd hsel.1
      rw [hι.reach_image r le_rfl] at hd''R
      obtain ⟨y, hy, rfl⟩ := hd''R
      have hcy : (winRF ξ K).mirror.rot.SameCycle d y := by
        have := (sameCycle_image_iff (winRF ξ K).mirror (winRF η K') r ι hι.rot hdm
          (x' := ι y)).1 hsel.1
        obtain ⟨y', hy', e⟩ := this
        have : y' = y := hι.inj (Or.inl (PartIso.reach_of_sameCycle hdm hy'))
          (Or.inl hy) e
        exact this ▸ hy'
      have hsel' := (hι.isSel_iff hpq hdm hcy).2 hsel
      have hA := (hM (winRF ξ K) d y).2 hsel'
      have := (hfB (good_stage ξ _ _) _ (hGS d hd) (y.1 / 2)).2 ⟨y, hA, rfl⟩
      rw [hfe] at this
      cases this
  · obtain ⟨d', hsel, rfl⟩ := (hfB (good_stage ξ _ _) _ (hGS d hd) e).1 hfe
    have hcy : (winRF ξ K).mirror.rot.SameCycle d d' := (hsame d').1 hsel.1
    have hsel' : (winRF η K').IsSel q (ι d) (ι d') := by
      have := (hM (winRF ξ K) d d').1 hsel
      exact (hι.isSel_iff hpq hdm hcy).1 this
    have hge := (hgB (good_stage η _ _) _ (hGS' _ hιd) ((ι d').1 / 2)).2 ⟨ι d', hsel', rfl⟩
    have hd'R : d' ∈ (winRF ξ K).Reach r := PartIso.reach_of_sameCycle hd hsel.1
    have hd'M : d' ∈ (winRF ξ K).mirror.Reach r := by rw [RFMapOn.Reach_mirror]; exact hd'R
    have hmiss : ((stage ξ (-(K : ℤ)) (2 * K)).edge (d'.1 / 2)).missing = false :=
      IntV.present (good_stage ξ _ _) (hGS d' hd'R) rfl d'.2
    have hlt : d'.1 / 2 < (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).E.length := by
      have := d'.2
      change d'.1 < 2 * (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).E.length at this
      omega
    obtain ⟨i, hik, hi⟩ := edgeTime_present (shiftSeq ξ (-(K : ℤ))) (2 * K) hlt hmiss
    have hlab : dartLab ξ (-(K : ℤ)) (2 * K) d'.1 = some (-(K : ℤ) + i, d'.1 % 2 == 1) :=
      (dartLab_eq_some _ _ _ _ _ _).2 ⟨i, hik, (edgeTime_some _ hi).2, rfl, rfl⟩
    obtain ⟨t', hlab'⟩ := partIso_dartLab hι (Or.inl hd'R) hlab
    have ht' : t' = tm (-(K : ℤ) + i) :=
      tmData_label_unique h1 h2 (htm _ _) hK hK' hι hd'R hlab hlab'
    obtain ⟨i', hi'k, hlam', ht'', -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 hlab'
    have hedge' : edgeTime (shiftSeq η (-(K' : ℤ))) (2 * K') ((ι d').1 / 2) = some i' := by
      rw [← hlam']; exact edgeTime_lamId _ hi'k
    rw [hge]
    simp only [Option.bind_some, hi, hedge']
    rw [ht'] at ht''
    simp [ht'']

end BipolarBusemann

end
