module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallEmbed
public import BipolarBusemann.Internal.Transport.Sel
public import BipolarBusemann.Internal.Transport.MirrorBall
public import BipolarBusemann.Frozen.Local.RFMapOn_mirror

/-!
# Partial isomorphisms of balls and rigidity (packet LL-T4a)

`PartIso A B r ι` is the hypothesis package of `ballCls_eq_of_embed`: a map `ι : D → D'` that is injective on
the darts of the radius-`r` ball of `A`, commutes with `rot` and `edgeInv` on the darts at vertices within
distance `r`, preserves the flags on the ball and the root.

* `PartIso.ballCls_eq`: it identifies the ball classes;
* `PartIso.unique`: **rigidity**, two partial isomorphisms agree on `A.Keep r`;
* `PartIso.mono`, `PartIso.comp`, `PartIso.mirror_both`, `PartIso.symm`, `PartIso.reach_image`;
* `PartIso.isSel_iff`: transport of the selectors `RFMapOn.IsSel`.
-/

@[expose] public section

namespace BipolarBusemann

open Internal.LocalLimit.Ball

variable {D D' D'' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
  [Fintype D''] [DecidableEq D'']

/-- A partial isomorphism of radius `r` from `A` to `B`. -/
structure PartIso (A : RFMapOn D) (B : RFMapOn D') (r : ℕ) (ι : D → D') : Prop where
  inj : Set.InjOn ι (A.Keep r)
  rot : ∀ d ∈ A.Reach r, ι (A.rot d) = B.rot (ι d)
  inv : ∀ d ∈ A.Reach r, ι (A.edgeInv d) = B.edgeInv (ι d)
  miss : ∀ d ∈ A.Keep r, B.missing (ι d) = A.missing d
  tail : ∀ d ∈ A.Keep r, B.tail (ι d) = A.tail d
  root : ι A.root = B.root

namespace PartIso

variable {A : RFMapOn D} {B : RFMapOn D'} {C : RFMapOn D''} {r r' : ℕ} {ι ι' : D → D'}

/-- Non-vacuity: the identity is a partial isomorphism of any map to itself. -/
theorem refl (A : RFMapOn D) (r : ℕ) : PartIso A A r id where
  inj := Set.injOn_id _
  rot _ _ := rfl
  inv _ _ := rfl
  miss _ _ := rfl
  tail _ _ := rfl
  root := rfl

theorem Keep_mono (A : RFMapOn D) {r r' : ℕ} (h : r' ≤ r) : A.Keep r' ⊆ A.Keep r := by
  rintro d (hd | ⟨e, he, rfl⟩)
  · exact Or.inl (Reach_mono A h hd)
  · exact Or.inr ⟨e, Reach_mono A h he, rfl⟩

theorem reach_subset_keep (A : RFMapOn D) (r : ℕ) : A.Reach r ⊆ A.Keep r := fun _ h => Or.inl h

theorem edgeInv_mem_keep (A : RFMapOn D) {r : ℕ} {d : D} (h : d ∈ A.Reach r) :
    A.edgeInv d ∈ A.Keep r := Or.inr ⟨d, h, rfl⟩

/-- The two-level induction principle for orbits inside `Reach r`. -/
theorem sameCycle_agree {f g : D → D'} (hf : ∀ d ∈ A.Reach r, f (A.rot d) = B.rot (f d))
    (hg : ∀ d ∈ A.Reach r, g (A.rot d) = B.rot (g d)) {x : D} (hx : x ∈ A.Reach r)
    (hfg : f x = g x) {d : D} (hd : A.rot.SameCycle x d) : f d = g d := by
  obtain ⟨i, -, rfl⟩ := hd.exists_pow_eq'
  clear hd
  induction i with
  | zero => simpa using hfg
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hf _ (Reach_rot_pow A r hx i),
      hg _ (Reach_rot_pow A r hx i), ih]

/-- Reaches correspond under a partial isomorphism. -/
theorem reach_image (h : PartIso A B r ι) : ∀ j ≤ r, B.Reach j = ι '' A.Reach j :=
  Reach_image A B r ι h.rot h.inv h.root

theorem keep_image (h : PartIso A B r ι) : B.Keep r = ι '' A.Keep r := by
  have hR : B.Reach r = ι '' A.Reach r := h.reach_image r le_rfl
  change B.Reach r ∪ B.edgeInv '' B.Reach r = ι '' (A.Reach r ∪ A.edgeInv '' A.Reach r)
  rw [hR, Set.image_union, ← Set.image_comp, ← Set.image_comp]
  congr 1
  refine Set.image_congr fun d hd => ?_
  simp only [Function.comp]
  exact (h.inv d hd).symm

theorem inv_keep (h : PartIso A B r ι) : ∀ d ∈ A.Keep r, ι (A.edgeInv d) = B.edgeInv (ι d) := by
  rintro d (hd | ⟨e, he, rfl⟩)
  · exact h.inv d hd
  · rw [A.inv_invol, h.inv e he, B.inv_invol]

theorem ballCls_eq (h : PartIso A B r ι) : ballCls B r = ballCls A r :=
  ballCls_eq_of_embed A B r ι h.inj h.rot h.inv h.miss h.tail h.root

/-- **Rigidity**: two partial isomorphisms between the same maps agree on the ball. -/
theorem unique (h : PartIso A B r ι) (h' : PartIso A B r ι') : ∀ d ∈ A.Keep r, ι d = ι' d := by
  have hR : ∀ j ≤ r, ∀ d ∈ A.Reach j, ι d = ι' d := by
    intro j
    induction j with
    | zero =>
      intro _ d hd
      exact sameCycle_agree h.rot h'.rot (root_mem_Reach A r) (by rw [h.root, h'.root]) hd
    | succ j ih =>
      intro hj d hd
      have ih' := ih (by omega)
      rcases hd with hd | ⟨e, he, hcyc⟩
      · exact ih' d hd
      · have heR : e ∈ A.Reach r := Reach_mono A (by omega) he
        have hed : A.edgeInv e ∈ A.Reach r := Reach_mono A hj (mem_Reach_succ_self A he)
        refine sameCycle_agree h.rot h'.rot hed ?_ hcyc
        rw [h.inv e heR, h'.inv e heR, ih' e he]
  rintro d (hd | ⟨e, he, rfl⟩)
  · exact hR r le_rfl d hd
  · rw [h.inv e he, h'.inv e he, hR r le_rfl e he]

theorem mono (h : PartIso A B r ι) (hr : r' ≤ r) : PartIso A B r' ι where
  inj := h.inj.mono (Keep_mono A hr)
  rot d hd := h.rot d (Reach_mono A hr hd)
  inv d hd := h.inv d (Reach_mono A hr hd)
  miss d hd := h.miss d (Keep_mono A hr hd)
  tail d hd := h.tail d (Keep_mono A hr hd)
  root := h.root

theorem maps_keep (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Keep r) : ι d ∈ B.Keep r := by
  rw [h.keep_image]; exact ⟨d, hd, rfl⟩

theorem maps_reach (h : PartIso A B r ι) {d : D} (hd : d ∈ A.Reach r) : ι d ∈ B.Reach r := by
  rw [h.reach_image r le_rfl]; exact ⟨d, hd, rfl⟩

theorem comp {κ : D' → D''} (h : PartIso A B r ι) (h' : PartIso B C r κ) :
    PartIso A C r (κ ∘ ι) where
  inj := h'.inj.comp h.inj (fun _ hd => h.maps_keep hd)
  rot d hd := by
    simp only [Function.comp]
    rw [h.rot d hd, h'.rot _ (h.maps_reach hd)]
  inv d hd := by
    simp only [Function.comp]
    rw [h.inv d hd, h'.inv _ (h.maps_reach hd)]
  miss d hd := by
    simp only [Function.comp]
    rw [h'.miss _ (h.maps_keep hd), h.miss d hd]
  tail d hd := by
    simp only [Function.comp]
    rw [h'.tail _ (h.maps_keep hd), h.tail d hd]
  root := by
    simp only [Function.comp]
    rw [h.root, h'.root]

theorem mirror_both (h : PartIso A B r ι) : PartIso A.mirror B.mirror r ι where
  inj := by rw [RFMapOn.Keep_mirror]; exact h.inj
  rot d hd := by
    rw [RFMapOn.Reach_mirror] at hd
    have hd' : A.rot⁻¹ d ∈ A.Reach r := (Reach_rot_iff A r _).2 (by simpa using hd)
    have := h.rot _ hd'
    change ι (A.rot⁻¹ d) = B.rot⁻¹ (ι d)
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← this]
    simp
  inv d hd := by rw [RFMapOn.Reach_mirror] at hd; exact h.inv d hd
  miss d hd := by rw [RFMapOn.Keep_mirror] at hd; exact h.miss d hd
  tail d hd := by rw [RFMapOn.Keep_mirror] at hd; exact h.tail d hd
  root := h.root

/-- A partial isomorphism has a partial inverse, which is a partial isomorphism the other way. -/
theorem symm (h : PartIso A B r ι) :
    ∃ κ : D' → D, PartIso B A r κ ∧ ∀ d ∈ A.Keep r, κ (ι d) = d := by
  have : Nonempty D := ⟨A.root⟩
  set κ : D' → D := Function.invFunOn ι (A.Keep r) with hκ
  have hl : ∀ d ∈ A.Keep r, κ (ι d) = d := fun d hd => h.inj.leftInvOn_invFunOn hd
  have hr : ∀ d' ∈ B.Keep r, ι (κ d') = d' := by
    intro d' hd'
    rw [h.keep_image] at hd'
    exact Function.invFunOn_eq hd'
  have hm : ∀ d' ∈ B.Keep r, κ d' ∈ A.Keep r := by
    intro d' hd'
    rw [h.keep_image] at hd'
    exact Function.invFunOn_mem hd'
  have hmR : ∀ d' ∈ B.Reach r, κ d' ∈ A.Reach r := by
    intro d' hd'
    rw [h.reach_image r le_rfl] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    rwa [hl d (Or.inl hd)]
  refine ⟨κ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hl⟩
  · intro x hx y hy hxy
    rw [← hr x hx, ← hr y hy, hxy]
  · intro d' hd'
    rw [h.reach_image r le_rfl] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    rw [← h.rot d hd, hl d (Or.inl hd), hl _ (Or.inl ((Reach_rot_iff A r d).1 hd))]
  · intro d' hd'
    rw [h.reach_image r le_rfl] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    rw [← h.inv d hd, hl d (Or.inl hd), hl _ (edgeInv_mem_keep A hd)]
  · intro d' hd'
    rw [h.keep_image] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    rw [hl d hd, h.miss d hd]
  · intro d' hd'
    rw [h.keep_image] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    rw [hl d hd, h.tail d hd]
  · rw [← h.root, hl _ (Or.inl (root_mem_Reach A r))]

/-- Transport of the selectors `RFMapOn.IsSel` along a partial isomorphism. -/
theorem isSel_iff (h : PartIso A B r ι) {p : RFMapOn D → D → Bool} {q : RFMapOn D' → D' → Bool}
    (hpq : ∀ d ∈ A.Reach r, q B (ι d) = p A d) {d0 d : D} (hd0 : d0 ∈ A.Reach r)
    (hd : A.rot.SameCycle d0 d) : A.IsSel p d0 d ↔ B.IsSel q (ι d0) (ι d) := by
  have hmem : ∀ y, A.rot.SameCycle d0 y → y ∈ A.Reach r := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := hy.exists_pow_eq'
    exact Reach_rot_pow A r hd0 i
  have hcyc := fun x' => sameCycle_image_iff A B r ι h.rot hd0 (x' := x')
  unfold RFMapOn.IsSel
  have h1 : B.rot.SameCycle (ι d0) (ι d) := (hcyc _).2 ⟨d, hd, rfl⟩
  have h2 : ∀ y, A.rot.SameCycle d0 y → q B (ι y) = p A y := fun y hy => hpq y (hmem y hy)
  constructor
  · rintro ⟨-, hp, hu⟩
    refine ⟨h1, by rw [h2 d hd]; exact hp, ?_⟩
    intro x' hx' hq
    obtain ⟨y, hy, rfl⟩ := (hcyc x').1 hx'
    rw [h2 y hy] at hq
    rw [hu y hy hq]
  · rintro ⟨-, hq, hu⟩
    refine ⟨hd, by rw [← h2 d hd]; exact hq, ?_⟩
    intro y hy hp
    have := hu (ι y) ((hcyc _).2 ⟨y, hy, rfl⟩) (by rw [h2 y hy]; exact hp)
    exact h.inj (Or.inl (hmem y hy)) (Or.inl (hmem d hd)) this

end PartIso

end BipolarBusemann

end
