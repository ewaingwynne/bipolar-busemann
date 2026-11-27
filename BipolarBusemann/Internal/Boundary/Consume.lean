module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.ConsumeUR
public import BipolarBusemann.Internal.Boundary.Times
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc

/-!
# Lemma 2.13, boundaries: consumption and lengths (packet IN2)

The conjuncts (E1), (B3), (E2) of `lemma_2_13_boundaries`, on the oscillation event `OscZ ξ`
(forward minima of `L` and `R` unbounded below):

* (E1): every edge of `UR (stage ξ a (n-a))` is popped at a finite time, so its activation time has a
  limit (`ur_activated`);
* (B3): `|LL (stage ξ n j)| = L(n) - min_{[n,n+j]} L → ∞` (`lemma_2_7_lengths`);
* (E2): hence the `k`-th lower-left edge from the east exists for large `j`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- On a function with arbitrarily negative values on `ℕ`, arbitrarily negative values occur beyond
any point of `ℤ`. -/
theorem exists_ge_le (f : ℤ → ℤ) (h : ∀ x : ℤ, ∃ m : ℕ, f m ≤ x) (n x : ℤ) :
    ∃ j : ℤ, n ≤ j ∧ f j ≤ x := by
  set c : ℤ := -∑ j ∈ Finset.range (n.toNat + 1), |f (j : ℤ)| with hc
  obtain ⟨m, hm⟩ := h (min c x - 1)
  have hmn : n.toNat < m := by
    by_contra hcon
    have hmem : m ∈ Finset.range (n.toNat + 1) := by simp; omega
    have h1 : |f (m : ℤ)| ≤ ∑ j ∈ Finset.range (n.toNat + 1), |f (j : ℤ)| :=
      Finset.single_le_sum (f := fun j : ℕ => |f (j : ℤ)|) (fun _ _ => abs_nonneg _) hmem
    have h2 : -|f (m : ℤ)| ≤ f m := neg_abs_le _
    have h3 := min_le_left c x
    omega
  refine ⟨m, by omega, ?_⟩
  have := min_le_right c x
  omega

/-- (E1), after unfolding to the walk `Z` of the start `a`: the activation time of every edge of
`UR (stage ξ a (n-a))` converges. -/
theorem bdy_E1 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
      ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t := by
  intro a han e he
  set N := (n - a).toNat with hN
  obtain ⟨p, hp⟩ := List.getElem?_of_mem he
  obtain ⟨j, hnj, hj⟩ := exists_ge_le (fun j => (Zwalk ξ j).2) hO.infR_pos n
    ((Zwalk ξ n).2 - ((p : ℤ) + 1))
  have hZ : ∀ m : ℕ, (ZwalkN (shiftSeq ξ a) (N + m)).2 - (ZwalkN (shiftSeq ξ a) N).2 =
      (Zwalk ξ (n + m)).2 - (Zwalk ξ n).2 := by
    intro m
    rw [ZwalkN_shiftSeq, ZwalkN_shiftSeq,
      ← Zwalk_sub ξ (show a ≤ a + ((N + m : ℕ) : ℤ) by omega),
      ← Zwalk_sub ξ (show a ≤ a + (N : ℤ) by omega)]
    have h1 : a + ((N + m : ℕ) : ℤ) = n + m := by omega
    have h2 : a + (N : ℤ) = n := by omega
    rw [h1, h2]
    simp
  obtain ⟨k, hk⟩ := ur_activated (shiftSeq ξ a) N p e hp (j - n).toNat (by
    rw [hZ]
    have : n + (((j - n).toNat : ℕ) : ℤ) = j := by omega
    rw [this]
    omega)
  refine ⟨a + k, ?_⟩
  apply evLim_of_eventually
  rw [eventually_atTop]
  exact ⟨k, fun k' hk' => by
    rw [← hk]; exact planeEdgeTime_of_some (edgeTime_lamId _ hk')⟩

/-- (B3): `|∂^L M_{n,j}| → ∞` as `j → ∞`. -/
theorem bdy_B3 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length := by
  intro k
  obtain ⟨j', hnj, hj'⟩ := exists_ge_le (fun j => (Zwalk ξ j).1) hO.infL_pos n
    ((Zwalk ξ n).1 - k)
  rw [eventually_atTop]
  refine ⟨(j' - n).toNat, fun j hj => ?_⟩
  have hlen := (lemma_2_7_lengths ξ n j).1
  have hmem : j' ∈ Finset.Icc n (n + (j : ℤ)) := by
    rw [Finset.mem_Icc]; omega
  have hinf := Finset.inf'_le (fun j => (Zwalk ξ j).1) hmem
  omega

/-- (E2): the `k`-th lower-left edge from the east exists for large `j`. -/
theorem bdy_E2 (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) :
    ∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e := by
  intro k
  filter_upwards [bdy_B3 ξ hO n k] with j hj
  have hk : 0 < (k : ℕ) := k.pos
  refine ⟨(stage ξ n j).LL.reverse[(k : ℕ) - 1]'(by simp; omega), ?_⟩
  exact List.getElem?_eq_getElem _

end BipolarBusemann

end
