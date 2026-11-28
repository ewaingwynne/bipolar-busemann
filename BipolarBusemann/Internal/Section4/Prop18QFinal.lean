module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop18QMain
public import BipolarBusemann.Frozen.Walk.Weights_dual
public import BipolarBusemann.Frozen.Infinite.zVtx

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 7: equality of laws and the conditional conclusions

`qm_law`: for a measurable-or-not `Y` that is almost surely the Busemann function along `{y_k}`, the law (under
`W.lawZ`) of the increments `Y(k) - Y(k-1)`, `k ≥ 1`, is the law (under `W.dual.lawZ`) of the increments
`X(k+1) - X(k)`, `k ≥ 1`, of the Busemann function `X = busLim` of `M_{0,∞}` along `{x_k}`.

`prop_1_8_i_of_thm17`, `prop_1_8_ii_of_thm17`: the conclusions of the frozen anchors `prop_1_8_i`,
`prop_1_8_ii`, with the statements of `thm_1_7_i`, `thm_1_7_ii` at `W.dual` as hypotheses (conditional
helpers: the anchors `thm_1_7_i/ii` are not imported).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant

/-- **Equality of the laws of the increments** (the coupling). -/
theorem qm_law (W : Weights) (X : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    W.lawZ.map (fun ξ (k : ℕ+) => incrY Y k ξ) =
      W.dual.lawZ.map (fun η (k : ℕ+) =>
        incrX (fun (η : ℤ → Step) (k : ℤ) => busLim X (shiftSeq η 0) k) k η) := by
  let Gb : (ℕ → Step) → ℕ+ → ℤ := fun z k => bdPhi X z k - bdPhi X z ((k : ℕ) - 1)
  have hGb : Measurable Gb := measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply (k : ℕ)).comp (measurable_bdPhi X)).sub
      ((measurable_pi_apply ((k : ℕ) - 1)).comp (measurable_bdPhi X))
  let Gx : (ℤ → Step) → ℕ+ → ℤ := fun η k =>
    incrX (fun (η : ℤ → Step) (k : ℤ) => busLim X (shiftSeq η 0) k) k η
  have hGx : Measurable Gx := measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply ((k : ℤ) + 1)).comp (measurable_busLim_shift X 0)).sub
      ((measurable_pi_apply (k : ℤ)).comp (measurable_busLim_shift X 0))
  have e1 : W.lawZ.map (fun ξ (k : ℕ+) => incrY Y k ξ) =
      W.lawZ.map (fun ξ => Gb (Zhat (shiftSeq ξ 0))) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_Y_eq_bdPhi W X Y hBY] with ξ h
    funext k
    simp only [incrY, h, Gb]
  have e2 : W.lawZ.map (fun ξ => Gb (Zhat (shiftSeq ξ 0))) =
      (W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0))).map Gb :=
    (AEMeasurable.map_map_of_aemeasurable hGb.aemeasurable (zl_aemeasurable_Zhat_shift W)).symm
  have e3 : W.lawZ.map (fun ξ => Zhat (shiftSeq ξ (tau1Z ξ))) =
      W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) := law_hat_tau W 1
  have e4 : W.lawZ.map (fun ξ => Gb (Zhat (shiftSeq ξ (tau1Z ξ)))) =
      (W.lawZ.map (fun ξ => Zhat (shiftSeq ξ (tau1Z ξ)))).map Gb :=
    (AEMeasurable.map_map_of_aemeasurable hGb.aemeasurable (bd_aemeasurable_hat_tau W 1)).symm
  have e5 : W.lawZ.map (fun ξ => Gb (Zhat (shiftSeq ξ (tau1Z ξ)))) =
      W.lawZ.map (fun ξ => Gx (Transport.Psi ξ)) := by
    refine Measure.map_congr ?_
    filter_upwards [qm_bus_ae W X] with ξ h
    funext k
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
    have hk1 : (k : ℕ) - 1 = j := by omega
    simp only [Gb, Gx, incrX, hk1, h]
    have : ((k : ℕ) : ℤ) = (j : ℤ) + 1 := by exact_mod_cast hj
    simp only [this]
    ring
  have e6 : W.lawZ.map (fun ξ => Gx (Transport.Psi ξ)) = (W.lawZ.map Transport.Psi).map Gx :=
    (AEMeasurable.map_map_of_aemeasurable hGx.aemeasurable (Transport.aemeasurable_Psi W)).symm
  rw [e1, e2, ← e3, ← e4, e5, e6, Transport.coup_law]

/-- **`prop_1_8_i`, conditional on `thm_1_7_i` for `W.dual`.**  The hypothesis `h17` is the statement of
`thm_1_7_i` at `W.dual` (for the given `xdp`, universally quantified over `X`, `hX`, `hB`). -/
theorem prop_1_8_i_of_thm17 (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (h17 : ∀ (X : (ℤ → Step) → ℤ → ℤ), Measurable X →
      (∀ᵐ ξ ∂W.dual.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
        (fun k => X ξ k.1)) →
      iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.dual.lawZ) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ :=
  prop18_incr_indep_of_law (P := W.lawZ) (P' := W.dual.lawZ) Y hY
    (fun (η : ℤ → Step) (k : ℤ) => busLim xdp (shiftSeq η 0) k) (measurable_busLim_shift xdp 0)
    (qm_law W xdp Y hB)
    (h17 _ (measurable_busLim_shift xdp 0) ((ae_thm16 W.dual xdp).mono fun _ h => h.2))

/-- **`prop_1_8_ii`, conditional on `thm_1_7_ii` for `W.dual`.** -/
theorem prop_1_8_ii_of_thm17 (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (h17 : ∀ (X : (ℤ → Step) → ℤ → ℤ), Measurable X →
      (∀ᵐ ξ ∂W.dual.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
        (fun k => X ξ k.1)) →
      (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0)
        W.dual.lawZ W.dual.lawZ) ∧
      (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1))
        W.dual.lawZ W.dual.lawZ)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0)
      W.lawZ W.lawZ := fun k =>
  prop18_incr_ident_of_law (P := W.lawZ) (P' := W.dual.lawZ) Y hY
    (fun (η : ℤ → Step) (k : ℤ) => busLim xdp (shiftSeq η 0) k) (measurable_busLim_shift xdp 0)
    (qm_law W xdp Y hB)
    (h17 _ (measurable_busLim_shift xdp 0) ((ae_thm16 W.dual xdp).mono fun _ h => h.2)).1 k

end BipolarBusemann.Internal.Section4

end
