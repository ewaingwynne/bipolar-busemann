module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import BipolarBusemann.Frozen.Geodesic.IsRestriction
public import BipolarBusemann.Internal.CutGlue.RestrictFirstReturn

/-!
# Basic consequences of `IsRestriction` (packet CG4, part 3)

For `IsRestriction M M' ι`:

* `restr_sameCycle_iff`: darts of `M'` are in one rotation cycle iff their images are in one
  rotation cycle of `M` (the vertices of `M'` are the vertices of `M` meeting the range);
* `restr_faceSucc`: if `φ (ι d)` lies in the range, then `ι (φ' d) = φ (ι d)`, so the face cycles of
  `M` that lie in the range are face cycles of `M'`;
* a generic count of cycles of a permutation restricted to an invariant set (`ncard_cyc_eq`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

theorem sameCycle_iterate' {α : Type*} [Finite α] (π : Equiv.Perm α) (x : α) (k : ℕ) :
    π.SameCycle x (π^[k] x) :=
  ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

section Restriction

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

theorem restr_step (h : IsRestriction M M' ι) (a : Fin N') :
    M.rot.SameCycle (ι a) (ι (M'.rot a)) := by
  obtain ⟨k, -, hk, -⟩ := h.2.1 a
  rw [← hk]
  exact sameCycle_iterate' _ _ _

theorem restr_sameCycle_pow (h : IsRestriction M M' ι) (n : ℕ) (a : Fin N') :
    M.rot.SameCycle (ι a) (ι ((M'.rot ^ n) a)) := by
  induction n generalizing a with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ]
    exact (restr_step h a).trans (ih (M'.rot a))

theorem restr_sameCycle_of (h : IsRestriction M M' ι) {a b : Fin N'}
    (hab : M'.rot.SameCycle a b) : M.rot.SameCycle (ι a) (ι b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  exact restr_sameCycle_pow h n a

theorem restr_iterate (h : IsRestriction M M' ι) (m : ℕ) :
    ∀ (a b : Fin N'), M.rot^[m] (ι a) = ι b → M'.rot.SameCycle a b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : a = b := ι.injective (by simpa using hm)
      subst this; exact Equiv.Perm.SameCycle.refl _ _
    · obtain ⟨k, hk0, hk, hmin⟩ := h.2.1 a
      have hkm : k ≤ m := by
        by_contra hlt
        exact hmin m hpos (by omega) ⟨b, hm.symm⟩
      have h2 : M.rot^[m - k] (ι (M'.rot a)) = ι b := by
        rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkm]; exact hm
      exact (Equiv.Perm.SameCycle.refl _ _ |>.apply_right).trans (ih (m - k) (by omega) _ _ h2)
        |> fun h' => by simpa using h'

/-- The converse: darts of `M'` in one rotation cycle of `M` are in one rotation cycle of `M'`. -/
theorem restr_sameCycle_of' (h : IsRestriction M M' ι) {a b : Fin N'}
    (hab : M.rot.SameCycle (ι a) (ι b)) : M'.rot.SameCycle a b := by
  obtain ⟨m, hm⟩ := hab.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hm
  exact restr_iterate h m a b hm

theorem restr_sameCycle_iff (h : IsRestriction M M' ι) (a b : Fin N') :
    M'.rot.SameCycle a b ↔ M.rot.SameCycle (ι a) (ι b) :=
  ⟨restr_sameCycle_of h, restr_sameCycle_of' h⟩

/-- If `φ (ι d)` lies in the range of `ι`, then the face successor in `M'` is the face successor
in `M`. -/
theorem restr_faceSucc (h : IsRestriction M M' ι) (d : Fin N')
    (hφ : M.toCombinatorialMap.faceSucc (ι d) ∈ Set.range ι) :
    ι (M'.toCombinatorialMap.faceSucc d) = M.toCombinatorialMap.faceSucc (ι d) := by
  obtain ⟨e, he⟩ := hφ
  obtain ⟨k, hk0, hk, hmin⟩ := h.2.1 e
  have hrot : M.rot (ι e) = ι (M'.edgeInv d) := by
    rw [he, h.1]
    change M.rot (M.rot.symm (M.edgeInv (ι d))) = _
    simp
  have hk1 : k = 1 := by
    by_contra hne
    exact hmin 1 one_pos (by omega) (by
      simp only [Function.iterate_one]; rw [hrot]; exact ⟨_, rfl⟩)
  subst hk1
  simp only [Function.iterate_one] at hk
  have : M'.rot e = M'.edgeInv d := ι.injective (by rw [← hk, hrot])
  have h2 : M'.toCombinatorialMap.faceSucc d = e := by
    change M'.rot.symm (M'.edgeInv d) = e
    rw [Equiv.symm_apply_eq]; exact this.symm
  rw [h2, he]

end Restriction


section CycleCount

variable {X Y : Type*} [Finite X] [Finite Y]

/-- The cycles of `σ` that meet `T`. -/
def cycMeet (σ : Equiv.Perm X) (T : Set X) : Set (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  {q | ∃ x ∈ T, Quotient.mk _ x = q}

omit [Finite X] in
theorem cyc_mk_eq_iff (σ : Equiv.Perm X) (a b : X) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = Quotient.mk _ b) ↔ σ.SameCycle a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable (σ : Equiv.Perm X) (τ : Equiv.Perm Y) (f : X → Y) (hf : Function.Injective f)
  (T : Set X) (T2 : Set Y) (hTinv : ∀ x ∈ T, σ x ∈ T) (hmap : ∀ x ∈ T, f (σ x) = τ (f x))
  (himg : f '' T = T2)

omit [Finite X] [Finite Y] in
include hTinv hmap in
theorem iter_map (n : ℕ) : ∀ x ∈ T, σ^[n] x ∈ T ∧ f (σ^[n] x) = τ^[n] (f x) := by
  induction n with
  | zero => intro x hx; exact ⟨hx, rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hTinv _ h1, by rw [hmap _ h1, h2]⟩

omit [Finite X] in
include hf hTinv hmap in
theorem sameCycle_of_map {x y : X} (hx : x ∈ T) (h : τ.SameCycle (f x) (f y)) :
    σ.SameCycle x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have := (iter_map σ τ f T hTinv hmap n x hx).2
  have hy : σ^[n] x = y := hf (this.trans hn)
  exact ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hy]⟩

include hTinv in
theorem mem_of_sameCycle_inv {x y : X} (hx : x ∈ T) (h : σ.SameCycle x y) : y ∈ T := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have : ∀ n : ℕ, σ^[n] x ∈ T := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hTinv _ ih
  rw [← hn]; exact this n

include hTinv in
theorem out_mem {x : X} (hx : x ∈ T) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out ∈ T ∧
      σ.SameCycle x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out := by
  have h : σ.SameCycle x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out :=
    ((cyc_mk_eq_iff σ _ _).mp (Quotient.out_eq _)).symm
  exact ⟨mem_of_sameCycle_inv σ T hTinv hx h, h⟩

include hf hTinv hmap himg in
/-- The number of cycles meeting an invariant set is preserved by an injective equivariant map. -/
theorem ncard_cycMeet_eq : (cycMeet σ T).ncard = (cycMeet τ T2).ncard := by
  refine Set.ncard_congr (fun q _ => Quotient.mk _ (f (Quotient.out q))) ?_ ?_ ?_
  · rintro q ⟨x, hx, rfl⟩
    exact ⟨_, himg ▸ ⟨_, (out_mem σ T hTinv hx).1, rfl⟩, rfl⟩
  · rintro q₁ q₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ h
    obtain ⟨ho₁, hc₁⟩ := out_mem σ T hTinv hx₁
    obtain ⟨ho₂, hc₂⟩ := out_mem σ T hTinv hx₂
    have h' := (cyc_mk_eq_iff τ _ _).mp h
    have := sameCycle_of_map σ τ f hf T hTinv hmap ho₁ h'
    exact (cyc_mk_eq_iff σ _ _).mpr (hc₁.trans (this.trans hc₂.symm))
  · rintro q' ⟨z, hz, rfl⟩
    rw [← himg] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨Quotient.mk _ x, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨ho, hc⟩ := out_mem σ T hTinv hx
    refine (cyc_mk_eq_iff τ _ _).mpr ?_
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    have := (iter_map σ τ f T hTinv hmap n x hx).2
    rw [hn] at this
    have h3 : τ.SameCycle (f x) (f (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out) :=
      ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← this]⟩
    exact h3.symm

end CycleCount

end CutGlue

end BipolarBusemann

end
