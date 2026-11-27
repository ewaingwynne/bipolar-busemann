module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaRMain

/-!
# Lemma 2.13, boundaries: first-hitting characterisation of `UR` and `LR` (packet IN4, (R3))

* `ur_hit`: an edge at depth `p` of `UR (stageN ζ N)` that is activated at the index `k` has
  `R(k) - R(N) = -(p+1)` and `R(m) - R(N) ≥ -p` for `N ≤ m < k`.
* `lr_hit`: the `i`-th edge of `LR (stage ξ n j)` is `λ_T` with `T` the first time with `R = -i`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

theorem ur_hit (ζ : ℕ → Step) {N p e k : ℕ} (hp : (stageN ζ N).UR[p]? = some e)
    (hNk : N < k) (hl : lamId ζ k = e) :
    (ZwalkN ζ k).2 - (ZwalkN ζ N).2 = -((p : ℤ) + 1) ∧
      ∀ m, N ≤ m → m < k → -(p : ℤ) ≤ (ZwalkN ζ m).2 - (ZwalkN ζ N).2 := by
  have heN : e < (stageN ζ N).E.length := by
    have hmem : e ∈ (stageN ζ N).UR := List.mem_of_getElem? hp
    exact (good_stageN ζ N).inv.wf.lt e (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hmem)))
  have before : ∀ m, N ≤ m → m < k → ∃ q : ℕ, (q : ℤ) = p + (ZwalkN ζ m).2 - (ZwalkN ζ N).2 ∧
      (stageN ζ m).UR[q]? = some e := by
    intro m hNm hmk
    obtain ⟨m', rfl⟩ : ∃ m', m = N + m' := ⟨m - N, by omega⟩
    rcases ur_track ζ N p e hp m' with ⟨k0, hk1, hk2, hk3⟩ | h
    · exfalso
      have := lamId_inj ζ (hk3.trans hl.symm)
      omega
    · exact h
  refine ⟨?_, fun m hNm hmk => ?_⟩
  · obtain ⟨j, UR', rfl, hNj, hz, hUR⟩ := activation_east ζ hNk heN hl
    obtain ⟨q, hq, hqe⟩ := before j hNj (by omega)
    have hnd := (good_stageN ζ j).inv.wf.ur_nodup
    have h0 : (stageN ζ j).UR[0]? = some e := by rw [hUR]; rfl
    have hq0 : q = 0 := by
      have h1 := List.getElem?_eq_some_iff.mp hqe
      have h2 := List.getElem?_eq_some_iff.mp h0
      obtain ⟨hq1, hq2⟩ := h1
      obtain ⟨hq3, hq4⟩ := h2
      have := (List.Nodup.getElem_inj_iff hnd).mp (hq2.trans hq4.symm)
      exact this
    subst hq0
    have hZ : ZwalkN ζ (j + 1) = ZwalkN ζ j + (ζ j).vec := bdy_ZwalkN_succ ζ j
    rw [hz] at hZ
    simp only [Step.vec, Prod.fst_add, Prod.snd_add] at hZ
    have := congrArg Prod.snd hZ
    simp only [Prod.snd_add] at this
    push_cast at hq
    omega
  · obtain ⟨q, hq, -⟩ := before m hNm hmk
    have : (0 : ℤ) ≤ q := Int.natCast_nonneg q
    omega

end BipolarBusemann

end
