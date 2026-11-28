module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RecoverCut
public import BipolarBusemann.Internal.Section4.RecoverReach

/-!
# Half-plane recovery (packet W1): completeness on cut stages

`condH_complete`: for `BeadGood ζ` and `n : ℕ` there are a radius `ρ` and a stage `M₀` such that for every cut
stage `m ≥ M₀` the chain of `n + 1` moves from `λ_0` followed by the step at `λ_{n+1}` is read inside the
radius-`ρ` ball of `halfA ζ m`, with value `ζ n`.  The radius `ρ` does not depend on `m`: the faces read are
those of non-external darts of a fixed cut stage `m₀`, which persist (`orbit_bound_half`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4.Recover

open BipolarBusemann BipolarBusemann.Rule BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Transport

variable {ζ : ℕ → Step}

theorem presentAll_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) :
    ∀ e, e < (stageN ζ m).E.length → ((stageN ζ m).edge e).missing = false :=
  fun e he => ((lemma_3_8_second hL hA).2.2.2.2.1 e he).1

theorem halfA_tail {m : ℕ} (hpres : ∀ e, e < (stageN ζ m).E.length →
    ((stageN ζ m).edge e).missing = false) (d : Fin (2 * (stageN ζ m).E.length)) :
    (halfA ζ m).tail d = decide (d.1 % 2 = 0) := by
  show decide (d.1 % 2 = 0 ∧ ((stageN ζ m).edge (d.1 / 2)).missing = false) = _
  have := hpres (d.1 / 2) (by have := d.2; omega)
  simp [this]

theorem halfA_phi_eq (m : ℕ) :
    (halfA ζ m).phiPerm = KState.phiOf (KState.good_stageN ζ m) := halfA_phiPerm _ _

theorem halfA_edgeInv_val {m : ℕ} (d : Fin (2 * (stageN ζ m).E.length)) :
    ((halfA ζ m).edgeInv d).1 = d.1 ^^^ 1 := rfl

theorem tail_phi_iff {m : ℕ} (hpres : ∀ e, e < (stageN ζ m).E.length →
    ((stageN ζ m).edge e).missing = false) (d : Fin (2 * (stageN ζ m).E.length)) :
    (halfA ζ m).tail ((halfA ζ m).phiPerm d) = decide
      (((stageN ζ m).phi? d.1).getD 0 % 2 = 0) := by
  rw [halfA_tail hpres, halfA_phi_eq, KState.phi?_eq (KState.good_stageN ζ m) d]
  rfl

theorem condH_complete (hg : BeadGood ζ) (n : ℕ) :
    ∃ ρ M₀ : ℕ, ∀ m, IsCut ζ m → M₀ ≤ m → CondH (halfA ζ m) ρ (n + 1) (ζ n) := by
  obtain ⟨m₀, hm₀, hc₀⟩ := exists_cut_ge hg (n + 3)
  have hL := hg.1
  have hE0 := E_length_at_cut hL hc₀.1
  set M := orderOf (KState.phiOf (KState.good_stageN ζ m₀)) with hMdef
  refine ⟨(n + 2) * (M + 2), m₀, fun m hc hm => ?_⟩
  have hpres := presentAll_cut hL hc.1
  have hEm := E_length_at_cut hL hc.1
  -- darts of the roots `λ_i`
  have hlt : ∀ i, i ≤ m₀ → 2 * lamId ζ i < 2 * (m₀ + 1) := fun i hi => by
    have := KState.rl_lamId_lt_stage ζ hi
    omega
  -- the orbit bound for R3
  have orbS : ∀ i (hi : i ≤ n), (halfA ζ m).tail ((halfA ζ m).phiPerm (halfDart ζ m i (by omega))) = false →
      ∀ y, (halfA ζ m).phiPerm.SameCycle (halfDart ζ m i (by omega)) y →
        ∃ j < M, y = (⇑(halfA ζ m).phiPerm)^[j] (halfDart ζ m i (by omega)) := by
    intro i hi hf y hy
    rw [tail_phi_iff hpres] at hf
    have hno : 2 * lamId ζ i ∉ (stageN ζ m).outerCycle := by
      intro hout
      have := phi_fwd_of_outer hL hc.1 (j := i) (by omega) hout
      have e := KState.phi?_eq (KState.good_stageN ζ m) (halfDart ζ m i (by omega))
      simp only [decide_eq_false_iff_not] at hf
      exact hf this
    have hno0 : 2 * lamId ζ i ∉ (stageN ζ m₀).outerCycle := fun h =>
      hno ((outer_persist hL hc₀.1 hc₀.2 hm (hlt i (by omega))).1 h)
    rw [halfA_phi_eq] at hy ⊢
    exact orbit_bound_half hL hc₀.1 hc₀.2 hm (d := halfDart ζ m i (by omega)) (hlt i (by omega)) hno0 hy
  -- the orbit bound for R1 at `λ_{n+1}`
  have hlt1 : n + 1 ≤ m₀ := by omega
  have hval : ((halfA ζ m).edgeInv (halfDart ζ m (n + 1) (by omega))).1 = 2 * lamId ζ (n + 1) + 1 := by
    rw [halfA_edgeInv_val]
    exact KState.xor1_even _
  have orbR : (halfA ζ m).tail ((halfA ζ m).phiPerm ((halfA ζ m).edgeInv
      (halfDart ζ m (n + 1) (by omega)))) = true →
      ∀ y, (halfA ζ m).phiPerm.SameCycle ((halfA ζ m).edgeInv (halfDart ζ m (n + 1) (by omega))) y →
        ∃ j < M, y = (⇑(halfA ζ m).phiPerm)^[j]
          ((halfA ζ m).edgeInv (halfDart ζ m (n + 1) (by omega))) := by
    intro ht y hy
    rw [tail_phi_iff hpres, hval] at ht
    have hno : 2 * lamId ζ (n + 1) + 1 ∉ (stageN ζ m).outerCycle := by
      intro hout
      have := phi_bwd_of_outer hL hc.1 (j := n + 1) (by omega) hout
      simp only [decide_eq_true_eq] at ht
      omega
    have hlt' : 2 * lamId ζ (n + 1) + 1 < 2 * (m₀ + 1) := by
      have := KState.rl_lamId_lt_stage ζ hlt1
      omega
    have hno0 : 2 * lamId ζ (n + 1) + 1 ∉ (stageN ζ m₀).outerCycle := fun h =>
      hno ((outer_persist hL hc₀.1 hc₀.2 hm hlt').1 h)
    rw [halfA_phi_eq] at hy ⊢
    exact orbit_bound_half hL hc₀.1 hc₀.2 hm
      (d := (halfA ζ m).edgeInv (halfDart ζ m (n + 1) (by omega))) (by rw [hval]; exact hlt')
      (by rw [hval]; exact hno0) hy
  -- the roots of the chain lie in the ball
  have hreach : ∀ i (hi : i ≤ n + 1), halfDart ζ m i (by omega) ∈ (halfA ζ m).Reach (i * (M + 2)) := by
    intro i
    induction i with
    | zero => intro _; exact root_mem_Reach _ _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hg : ReadGoodS (halfA ζ m) (i * (M + 2) + M + 2) (halfDart ζ m i (by omega)) :=
        readGoodS_of_orbit _ h1 (orbS i (by omega))
      have := hg.succ_mem (succ_halfA hpres (j := i) (by omega))
      have e : (i + 1) * (M + 2) = i * (M + 2) + M + 2 := by ring
      rw [e]
      exact this
  refine ⟨fun i hi => ⟨halfDart ζ m i (by omega), iter_halfA hpres (by omega), ?_⟩,
    ⟨halfDart ζ m (n + 1) (by omega), iter_halfA hpres (by omega), ?_⟩, ?_⟩
  · have hg : ReadGoodS (halfA ζ m) (i * (M + 2) + M + 2) (halfDart ζ m i (by omega)) :=
      readGoodS_of_orbit _ (hreach i (by omega)) (orbS i (by omega))
    refine hg.mono ?_
    calc i * (M + 2) + M + 2 = (i + 1) * (M + 2) := by ring
      _ ≤ (n + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
  · have hg : ReadGoodR (halfA ζ m) ((n + 1) * (M + 2) + M + 2) (halfDart ζ m (n + 1) (by omega)) :=
      readGoodR_of_orbit _ (hreach (n + 1) le_rfl) orbR
    have e : (n + 1) * (M + 2) + M + 2 = (n + 2) * (M + 2) := by ring
    rw [e] at hg
    exact hg
  · unfold Rule.stepOf
    rw [iter_halfA hpres (by omega)]
    have := step_halfA hpres (j := n + 1) (by omega) (by omega)
    simpa using this

end BipolarBusemann.Internal.Section4.Recover

end

end
