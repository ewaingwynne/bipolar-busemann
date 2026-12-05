module

public import BipolarBusemann.Internal.Section4.RestS1Glue
import BipolarBusemann.Internal.Section4.BallDetH1CShift

/-!
# Packet S-1, part 2: right-side determination of `G` and of the Busemann function along `{x_k}`

* `ae_sliceG_right_fn` (N4): `G_{d+1}` is a function of the right side of the quadrant geodesic at shift `0`
  (`slices_determined` at `m = 0` and `ae_qSide_right_eq_hat` at `k = 0`).
* `ae_busX_right_fn` (N2): any Busemann function along `{x_k}` is, on `ℕ`, a function of that right side.
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

theorem ae_sliceG_right_fn (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∃ ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦR d)) ∧ ∀ᵐ ξ ∂W.lawZ, ∀ d : ℕ,
      sliceG left xdp (shiftSeq ξ 0) (d + 1) = ΦR d (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0) := by
  obtain ⟨ΦL, ΦR, -, hΦR, h⟩ := slices_determined W xdp left
  refine ⟨ΦR, hΦR, ?_⟩
  filter_upwards [h, ae_qSide_right_eq_hat W xdp left, ae_oscZ W] with ξ hd hh hO
  have h0 : tauK (shiftSeq ξ 0) ((0 : ℕ) : ℤ) = some 0 := tauK_zero (hR_of_oscZ hO)
  have e := hh 0 0 h0
  intro d
  have := (hd 0).2 d
  rw [zero_add, add_comm] at this
  rw [this]
  simp only [Nat.cast_zero] at e ⊢
  rw [e]
  
theorem ae_busX_right_fn (W : Weights) (xdp : XDPKind) (left : Bool) :
    ∃ Θ : Option LocalMap → ℕ → ℤ, Measurable Θ ∧ ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℕ, U k = Θ (qSideMap left xdp false (Zhat (shiftSeq ξ 0)) 0) k := by
  obtain ⟨ΦR, hΦ, hG⟩ := ae_sliceG_right_fn W xdp left
  refine ⟨fun o k => ∑ i ∈ Finset.range k, sliceIncr ((i : ℤ) + 1) (ΦR i o), ?_, ?_⟩
  · refine measurable_pi_iff.2 fun k => ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_sliceIncr _).comp (hΦ i)
  · filter_upwards [hG, ae_increment_eq_slice W xdp left] with ξ hg hi U hU k
    have h0 : U 0 = 0 := hU.choose_spec.2.1
    have hinc := hi U hU
    induction k with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have := hinc ((n + 1 : ℕ) : ℤ)
      rw [Nat.cast_succ, add_sub_cancel_right, hg n] at this
      rw [Nat.cast_succ, ← this]
      ring

end BipolarBusemann.Internal.Section4
