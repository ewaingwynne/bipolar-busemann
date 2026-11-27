module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Cyl
public import BipolarBusemann.Frozen.KMSW.tauR
public import BipolarBusemann.Frozen.KMSW.eventR

/-!
# The event `E(r)` and the stopping time `τ_r` (packet K8, Lemma 2.18)

* `Lemma218.tauR_eq_coe_iff`: `τ_r = k` iff `k ≥ 1`, `R(k) = -r` and `R(m) ≠ -r` for `1 ≤ m < k`;
* `Lemma218.cone_of_tauR`: on `E(r) ∩ {τ_r = k}` the first `k - 1` steps form a cone walk of some
  `ConeWalk k ℓ r` (with `ℓ ≥ 1`) and step `k` is `east`: the stopping rule is exactly the cone condition;
* `Lemma218.tauR_of_cone`: conversely a cone walk of `ConeWalk k ℓ r` followed by an east step has
  `τ_r = k` and lies in `E(r)`;
* `Lemma218.measurableSet_eventR`.
-/

open scoped ENNReal NNReal
open MeasureTheory

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Lemma218

open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Cor26

theorem Zwalk_zero (ξ : ℤ → Step) : Zwalk ξ ((0 : ℕ) : ℤ) = 0 := by
  rw [Zwalk_twoToOne]; simp [ZwalkN]

theorem Zwalk_succ (ξ : ℤ → Step) (j : ℕ) :
    Zwalk ξ ((j + 1 : ℕ) : ℤ) = Zwalk ξ (j : ℤ) + (ξ ((j : ℤ) + 1)).vec := by
  rw [Zwalk_twoToOne, Zwalk_twoToOne]
  unfold ZwalkN
  rw [Finset.sum_range_succ]
  rfl

theorem step_snd_ge (s : Step) : -1 ≤ s.vec.2 := by cases s <;> simp [Step.vec]

theorem step_snd_eq (s : Step) (h : s.vec.2 = -1) : s = .east := by
  cases s with
  | east => rfl
  | face x y => simp [Step.vec] at h

theorem tauR_eq_coe_iff (r : ℕ) (ξ : ℤ → Step) (k : ℕ) :
    tauR r ξ = (k : ℕ∞) ↔ 1 ≤ k ∧ (Zwalk ξ (k : ℤ)).2 = -(r : ℤ) ∧
      ∀ m : ℕ, 1 ≤ m → m < k → (Zwalk ξ (m : ℤ)).2 ≠ -(r : ℤ) := by
  classical
  constructor
  · intro h
    have hne : ∃ n : ℕ, 1 ≤ n ∧ (Zwalk ξ (n : ℤ)).2 = -(r : ℤ) := by
      by_contra hno
      have : tauR r ξ = ⊤ := by
        unfold tauR
        refine iInf₂_eq_top.mpr fun n hn => absurd ⟨n, hn⟩ hno
      rw [this] at h
      exact ENat.natCast_ne_top k h.symm
    let m0 := Nat.find hne
    have hm0 : 1 ≤ m0 ∧ (Zwalk ξ (m0 : ℤ)).2 = -(r : ℤ) := Nat.find_spec hne
    have hmin : ∀ m : ℕ, 1 ≤ m → (Zwalk ξ (m : ℤ)).2 = -(r : ℤ) → m0 ≤ m :=
      fun m h1 h2 => Nat.find_min' hne ⟨h1, h2⟩
    have htau : tauR r ξ = (m0 : ℕ∞) := by
      apply le_antisymm
      · exact iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ (n : ℤ)).2 = -(r : ℤ)}) =>
          (n : ℕ∞)) m0 hm0
      · refine le_iInf₂ fun m hm => ?_
        exact Nat.cast_le.mpr (hmin m hm.1 hm.2)
    have hk : k = m0 := by rw [htau] at h; exact (Nat.cast_injective h).symm
    refine ⟨hk ▸ hm0.1, hk ▸ hm0.2, fun m h1 h2 h3 => ?_⟩
    have := hmin m h1 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    apply le_antisymm
    · exact iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ (n : ℤ)).2 = -(r : ℤ)}) =>
        (n : ℕ∞)) k ⟨h1, h2⟩
    · refine le_iInf₂ fun m hm => ?_
      refine Nat.cast_le.mpr ?_
      by_contra hlt
      exact h3 m hm.1 (by omega) hm.2

/-- On `E(r) ∩ {τ_r = k}` the first `k - 1` steps form a cone walk and step `k` is east. -/
theorem cone_of_tauR (r : ℕ) (hr : 1 ≤ r) {ξ : ℤ → Step} (hE : ξ ∈ eventR r) {k : ℕ}
    (hk : tauR r ξ = (k : ℕ∞)) :
    1 ≤ k ∧ ∃ ℓ' : ℕ, 1 ≤ ℓ' ∧ IsConeWalk k ℓ' r (walkPrefix ξ (k - 1)) ∧ ξ (k : ℤ) = Step.east := by
  obtain ⟨hk1, hRk, hmin⟩ := (tauR_eq_coe_iff r ξ k).mp hk
  have hL : ∀ n : ℕ, n ≤ k → 0 ≤ (Zwalk ξ (n : ℤ)).1 := fun n hn =>
    hE n (by rw [hk]; exact Nat.cast_le.mpr hn)
  have hlow : ∀ m : ℕ, m ≤ k - 1 → 1 - (r : ℤ) ≤ (Zwalk ξ (m : ℤ)).2 := by
    intro m
    induction m with
    | zero => intro _; rw [Zwalk_zero]; simp <;> omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := Zwalk_succ ξ m
      have h3 := step_snd_ge (ξ ((m : ℤ) + 1))
      have h4 := hmin (m + 1) (by omega) (by omega)
      rw [h2] at h4 ⊢
      simp only [Prod.snd_add] at h4 ⊢
      omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsucc := Zwalk_succ ξ k'
  have h3 := step_snd_ge (ξ ((k' : ℤ) + 1))
  have h1 := hlow k' (by omega)
  rw [hsucc] at hRk
  simp only [Prod.snd_add] at hRk
  have hstep : (ξ ((k' : ℤ) + 1)).vec.2 = -1 := by omega
  have heast := step_snd_eq _ hstep
  have hRk' : (Zwalk ξ (k' : ℤ)).2 = 1 - (r : ℤ) := by omega
  have hL' := hL k' (by omega)
  refine ⟨hk1, (Zwalk ξ (k' : ℤ)).1.toNat + 1, by omega, ?_, by push_cast; exact heast⟩
  have hlen := length_walkPrefix ξ (k' + 1 - 1)
  simp only [Nat.add_sub_cancel] at hlen ⊢
  refine ⟨by omega, ?_, fun j hj => ?_⟩
  · rw [hlen, ← Zwalk_eq_partSum ξ k' k' le_rfl]
    ext
    · simp; omega
    · simp [hRk']
  · rw [← Zwalk_eq_partSum ξ k' j (by omega)]
    exact ⟨hL j (by omega), hlow j (by omega)⟩

/-- A cone walk followed by an east step stops at `τ_r = k` and lies in `E(r)`. -/
theorem tauR_of_cone (r : ℕ) {ξ : ℤ → Step} {k ℓ' : ℕ} (hk1 : 1 ≤ k)
    (hc : IsConeWalk k ℓ' r (walkPrefix ξ (k - 1))) (he : ξ (k : ℤ) = Step.east) :
    tauR r ξ = (k : ℕ∞) ∧ ξ ∈ eventR r := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc
  obtain ⟨hlen, hend, hall⟩ := hc
  have hlen' := length_walkPrefix ξ k'
  have hZ : ∀ j : ℕ, j ≤ k' → 0 ≤ (Zwalk ξ (j : ℤ)).1 ∧ 1 - (r : ℤ) ≤ (Zwalk ξ (j : ℤ)).2 := by
    intro j hj
    rw [Zwalk_eq_partSum ξ k' j hj]
    exact hall j (by omega)
  have hend' : Zwalk ξ (k' : ℤ) = ((ℓ' : ℤ) - 1, 1 - (r : ℤ)) := by
    rw [Zwalk_eq_partSum ξ k' k' le_rfl]; rw [hlen'] at hend; exact hend
  have hsucc := Zwalk_succ ξ k'
  rw [show ((k' : ℤ) + 1) = ((k' + 1 : ℕ) : ℤ) by push_cast; ring, he] at hsucc
  have hRk : (Zwalk ξ ((k' + 1 : ℕ) : ℤ)).2 = -(r : ℤ) := by
    rw [hsucc, hend']; simp [Step.vec]; omega
  refine ⟨(tauR_eq_coe_iff r ξ (k' + 1)).mpr ⟨hk1, hRk, fun m h1 h2 => ?_⟩, ?_⟩
  · have := (hZ m (by omega)).2
    omega
  · intro n hn
    have hn' : n ≤ k' + 1 := by
      have : (n : ℕ∞) ≤ ((k' + 1 : ℕ) : ℕ∞) := by
        rwa [(tauR_eq_coe_iff r ξ (k' + 1)).mpr ⟨hk1, hRk, fun m h1 h2 => by
          have := (hZ m (by omega)).2; omega⟩] at hn
      exact_mod_cast this
    rcases Nat.lt_or_ge n (k' + 1) with hlt | hge
    · exact (hZ n (by omega)).1
    · obtain rfl : n = k' + 1 := by omega
      rw [hsucc, hend']; simp [Step.vec]

theorem measurable_ZwalkN' (m : ℕ) : Measurable (fun ζ : ℕ → Step => ZwalkN ζ m) := by
  unfold ZwalkN
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun s : Step => s.vec)).comp (measurable_pi_apply i)

theorem measurable_Zwalk (m : ℕ) : Measurable (fun ξ : ℤ → Step => Zwalk ξ (m : ℤ)) := by
  have : (fun ξ : ℤ → Step => Zwalk ξ (m : ℤ)) = (fun ζ : ℕ → Step => ZwalkN ζ m) ∘ twoToOne := by
    funext ξ; exact Zwalk_twoToOne ξ m
  rw [this]
  exact (measurable_ZwalkN' m).comp measurable_twoToOne

end Lemma218

end BipolarBusemann

end

end
