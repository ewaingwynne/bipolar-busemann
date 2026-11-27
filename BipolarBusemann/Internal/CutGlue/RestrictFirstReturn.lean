module

public import Mathlib

/-!
# First return of a permutation to a subset (packet CG4, part 1)

For a permutation `ρ` of a finite type and a subset `S`, the first return map `x ↦ ρ^[k] x` with
`k > 0` minimal and `ρ^[k] x ∈ S` is a bijection of `S`.  This is the combinatorial content of the
frozen `IsRestriction` (the rotation of a restricted map is the first return of the rotation).
The proofs are written from scratch; the idea follows DLQG1 `PermutationSplice` only in spirit.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann

namespace CutGlue

section FirstReturn

variable {α : Type*} [Finite α] (ρ : Equiv.Perm α) (S : Set α)

theorem exists_return {x : α} (hx : x ∈ S) : ∃ k, 0 < k ∧ ρ^[k] x ∈ S := by
  refine ⟨orderOf ρ, orderOf_pos ρ, ?_⟩
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  exact hx

/-- The first return time of `x` to `S` (junk value `0` when there is no return). -/
def retTime (x : α) : ℕ :=
  if h : ∃ k, 0 < k ∧ ρ^[k] x ∈ S then Nat.find h else 0

/-- The first return map. -/
def retMap (x : α) : α := ρ^[retTime ρ S x] x

theorem retTime_spec {x : α} (hx : x ∈ S) :
    0 < retTime ρ S x ∧ ρ^[retTime ρ S x] x ∈ S ∧
      ∀ j, 0 < j → j < retTime ρ S x → ρ^[j] x ∉ S := by
  have h := exists_return ρ S hx
  have e : retTime ρ S x = Nat.find h := by simp [retTime, h]
  rw [e]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hjk hmem => ?_⟩
  exact Nat.find_min h hjk ⟨hj, hmem⟩

theorem retMap_mem {x : α} (hx : x ∈ S) : retMap ρ S x ∈ S := (retTime_spec ρ S hx).2.1

theorem retMap_eq_of_min {x : α} (hx : x ∈ S) {k : ℕ} (hk : 0 < k) (hmem : ρ^[k] x ∈ S)
    (hmin : ∀ j, 0 < j → j < k → ρ^[j] x ∉ S) : retMap ρ S x = ρ^[k] x := by
  obtain ⟨h0, h1, h2⟩ := retTime_spec ρ S hx
  unfold retMap
  rcases lt_trichotomy (retTime ρ S x) k with h | h | h
  · exact absurd h1 (hmin _ h0 h)
  · rw [h]
  · exact absurd hmem (h2 _ hk h)

theorem retMap_injOn {x y : α} (hx : x ∈ S) (hy : y ∈ S) (h : retMap ρ S x = retMap ρ S y) :
    x = y := by
  obtain ⟨a0, a1, a2⟩ := retTime_spec ρ S hx
  obtain ⟨b0, b1, b2⟩ := retTime_spec ρ S hy
  unfold retMap at h
  have hinj : ∀ n, Function.Injective (ρ^[n]) := fun n => ρ.injective.iterate n
  rcases lt_trichotomy (retTime ρ S x) (retTime ρ S y) with hab | hab | hab
  · exfalso
    have : ρ^[retTime ρ S x] x = ρ^[retTime ρ S x] (ρ^[retTime ρ S y - retTime ρ S x] y) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact h
    have := hinj _ this
    exact b2 _ (by omega) (by omega) (this ▸ hx)
  · rw [hab] at h; exact hinj _ h
  · exfalso
    have : ρ^[retTime ρ S y] y = ρ^[retTime ρ S y] (ρ^[retTime ρ S x - retTime ρ S y] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]; exact h.symm
    have := hinj _ this
    exact a2 _ (by omega) (by omega) (this ▸ hy)

/-- The first return map as a permutation of the subtype `S`. -/
def retPerm : Equiv.Perm S :=
  Equiv.ofBijective (fun x => ⟨retMap ρ S x.1, retMap_mem ρ S x.2⟩) (by
    have hi : Function.Injective (fun x : S => (⟨retMap ρ S x.1, retMap_mem ρ S x.2⟩ : S)) :=
      fun x y h => Subtype.ext (retMap_injOn ρ S x.2 y.2 (congrArg Subtype.val h))
    exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩)

@[simp] theorem retPerm_apply (x : S) : ((retPerm ρ S x : S) : α) = retMap ρ S x.1 := rfl

end FirstReturn

end CutGlue

end BipolarBusemann

end
