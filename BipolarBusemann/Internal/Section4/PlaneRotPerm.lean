module

public import Mathlib

/-!
# First-return rotation clause, the permutation core (packet BH3)

`arrange_firstRet`: let `σ` be a permutation of a finite set `α`, `τ` a permutation of a finite set `β`, and
`ι : β → α` an injection with `σ (ι b) = ι (τ b)` except on a set `Out` of "outer corner" elements, such that
`ι` identifies the cycles (`σ.SameCycle (ι b) (ι b') ↔ τ.SameCycle b b'`).  If every cycle of `τ` meets `Out`
in at most two elements, then the first return of `σ` to the range of `ι`, started at `ι b`, is `ι (τ b)`.

The elements of `Out` are the darts of the outer cycle of a half-plane stage; the corners of the outer face at
a vertex are at most two (one on each boundary path), and a cycle with at most two defects cannot be
re-arranged: the swap of two successors splits the cycle.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open Equiv

theorem perm_pow_mod {α : Type*} (f : Perm α) {x : α} {p : ℕ} (hp : (f ^ p) x = x) (t : ℕ) :
    (f ^ t) x = (f ^ (t % p)) x := by
  have hper : Function.IsPeriodicPt (⇑f) p x := by
    have : (⇑f)^[p] x = x := by simpa [Equiv.Perm.coe_pow] using hp
    exact this
  have := hper.iterate_mod_apply t
  simpa [Equiv.Perm.coe_pow] using this.symm

theorem arrange_firstRet {α β : Type*} [Finite α] [Finite β] (σ : Perm α) (τ : Perm β) (ι : β → α)
    (hι : Function.Injective ι) (Out : Set β) (H1 : ∀ b, b ∉ Out → σ (ι b) = ι (τ b))
    (H2 : ∀ b b', σ.SameCycle (ι b) (ι b') ↔ τ.SameCycle b b')
    (H3 : ∀ b₁ ∈ Out, ∀ b₂ ∈ Out, ∀ b₃ ∈ Out, τ.SameCycle b₁ b₂ → τ.SameCycle b₁ b₃ →
      b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃) (b : β) :
    ∃ m, 0 < m ∧ (σ ^ m) (ι b) = ι (τ b) ∧ ∀ j, 0 < j → j < m → (σ ^ j) (ι b) ∉ Set.range ι := by
  classical
  by_cases hb : b ∈ Out
  swap
  · refine ⟨1, one_pos, by simpa using H1 b hb, fun j hj hj1 => by omega⟩
  -- the first return time to the range of `ι`
  have hex : ∃ m, 0 < m ∧ (σ ^ m) (ι b) ∈ Set.range ι :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact ⟨b, rfl⟩⟩
  set m := Nat.find hex with hmdef
  obtain ⟨hm0, z0, hz0'⟩ := Nat.find_spec hex
  have hz0 : (σ ^ m) (ι b) = ι z0 := hz0'.symm
  have hmin : ∀ j, 0 < j → j < m → (σ ^ j) (ι b) ∉ Set.range ι := by
    intro j hj hjm hr
    exact Nat.find_min hex hjm ⟨hj, hr⟩
  -- the entry point is the successor of an element of `Out`
  have hA : ∃ c ∈ Out, z0 = τ c := by
    by_contra hcon
    push Not at hcon
    set z' := τ.symm z0 with hz'
    have hz'out : z' ∉ Out := fun h => hcon z' h (by simp [hz'])
    have h1 : σ (ι z') = ι z0 := by rw [H1 z' hz'out]; simp [hz']
    have h2 : σ ((σ ^ (m - 1)) (ι b)) = ι z0 := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm0]; exact hz0
    have h3 : (σ ^ (m - 1)) (ι b) = ι z' := σ.injective (h2.trans h1.symm)
    by_cases hm1 : m - 1 = 0
    · rw [hm1] at h3
      simp only [pow_zero, Perm.coe_one, id_eq] at h3
      exact hz'out (hι h3 ▸ hb)
    · exact hmin (m - 1) (by omega) (by omega) ⟨z', h3.symm⟩
  obtain ⟨c, hcOut, hc⟩ := hA
  have hcb : c = b := by
    by_contra hne
    -- same cycle
    have hsc1 : σ.SameCycle (ι b) (ι z0) := ⟨(m : ℤ), by simpa using hz0⟩
    have hsc2 : τ.SameCycle b z0 := (H2 b z0).1 hsc1
    have hsc3 : τ.SameCycle b c := by
      rw [hc] at hsc2
      exact Perm.sameCycle_apply_right.mp hsc2
    have hOutcyc : ∀ e ∈ Out, τ.SameCycle b e → e = b ∨ e = c := by
      intro e he hbe
      rcases H3 b hb c hcOut e he hsc3 hbe with h | h | h
      · exact absurd h.symm hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    -- walk from `τ c` to `b`
    have hsc4 : τ.SameCycle (τ c) b := by
      have := hsc3.symm
      exact (Perm.sameCycle_apply_left.mpr this)
    have hkex : ∃ k, (τ ^ k) (τ c) = b := by
      obtain ⟨i, -, hi⟩ := hsc4.exists_pow_eq'
      exact ⟨i, hi⟩
    set k := Nat.find hkex with hkdef
    have hk : (τ ^ k) (τ c) = b := Nat.find_spec hkex
    have hkmin : ∀ i < k, (τ ^ i) (τ c) ≠ b := fun i hi h => Nat.find_min hkex hi h
    have hnotc : ∀ i < k, (τ ^ i) (τ c) ≠ c := by
      intro i hi hic
      have hper : (τ ^ (i + 1)) (τ c) = τ c := by
        rw [pow_succ', Perm.mul_apply, hic]
      have := perm_pow_mod τ hper k
      rw [hk] at this
      have hlt : k % (i + 1) < k := by
        have := Nat.mod_lt k (show 0 < i + 1 by omega)
        have h2 : k % (i + 1) ≤ k := Nat.mod_le _ _
        by_contra hge
        have : k % (i + 1) = k := by omega
        rw [Nat.mod_eq_iff_lt (by omega)] at this
        omega
      exact hkmin _ hlt this.symm
    have hnotout : ∀ i < k, (τ ^ i) (τ c) ∉ Out := by
      intro i hi hout
      have hsc : τ.SameCycle b ((τ ^ i) (τ c)) := by
        have h5 : τ.SameCycle (τ c) ((τ ^ i) (τ c)) := ⟨(i : ℤ), by simp⟩
        have h6 : τ.SameCycle c (τ c) := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl τ c)
        exact hsc3.trans (h6.trans h5)
      rcases hOutcyc _ hout hsc with h | h
      · exact hkmin i hi h
      · exact hnotc i hi h
    have hwalk : ∀ i ≤ k, (σ ^ i) (ι z0) = ι ((τ ^ i) z0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hz0' : z0 = τ c := hc
        have hnot : (τ ^ i) z0 ∉ Out := by rw [hz0']; exact hnotout i (by omega)
        rw [pow_succ', Perm.mul_apply, ih (by omega), H1 _ hnot, pow_succ', Perm.mul_apply]
    have hper : (σ ^ (m + k)) (ι b) = ι b := by
      rw [add_comm, pow_add, Perm.mul_apply, hz0, hwalk k le_rfl, hc, hk]
    have hsc5 : σ.SameCycle (ι b) (ι c) := (H2 b c).2 hsc3
    obtain ⟨t, -, ht⟩ := hsc5.exists_pow_eq'
    have ht' : (σ ^ (t % (m + k))) (ι b) = ι c := by
      rw [← perm_pow_mod σ hper t]; exact ht
    have hlt : t % (m + k) < m + k := Nat.mod_lt _ (by omega)
    set t' := t % (m + k) with ht'def
    by_cases h0 : t' = 0
    · rw [h0] at ht'
      simp only [pow_zero, Perm.coe_one, id_eq] at ht'
      exact hne (hι ht').symm
    · by_cases hlm : t' < m
      · exact hmin t' (by omega) hlm ⟨c, ht'.symm⟩
      · obtain ⟨i, hi⟩ : ∃ i, t' = m + i := ⟨t' - m, by omega⟩
        rw [hi, add_comm, pow_add, Perm.mul_apply, hz0] at ht'
        have hik : i < k := by omega
        have h6 := hwalk i hik.le
        rw [h6] at ht'
        have hh : (τ ^ i) z0 = c := hι ht'
        rw [hc] at hh
        exact hnotc i hik hh
  subst hcb
  refine ⟨m, hm0, ?_, hmin⟩
  rw [hz0, hc]

end BipolarBusemann.Internal.Section4

end
