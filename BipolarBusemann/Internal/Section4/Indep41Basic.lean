module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Coupling
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Local.LocalMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap

/-!
# Prop 4.1, packet T6a: independence of the past and future of an i.i.d. two-sided sequence

* `indepFun_iic_ici`: the coordinates `≤ 0` and `≥ 1` of `W.lawZ` are independent.
* `indep_of_geo`: the independence argument from the GEO-5 functional form and the coupling law
  `W.lawZ.map Ψ = W.dual.lawZ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Coordinates `≤ 0` and `≥ 1` of an i.i.d. two-sided sequence are independent. -/
theorem indepFun_iic_ici (W : Weights) :
    IndepFun (fun (η : ℤ → Step) (j : Set.Iic (0 : ℤ)) => η j)
      (fun (η : ℤ → Step) (j : Set.Ici (1 : ℤ)) => η j) W.lawZ := by
  have : IsProbabilityMeasure W.nu := inferInstance
  have hind : iIndepFun (fun (j : ℤ) (η : ℤ → Step) => η j) W.lawZ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun j => (measurable_pi_apply j).aemeasurable)]
    have h1 : ∀ j : ℤ, W.lawZ.map (fun η : ℤ → Step => η j) = W.nu := by
      intro j
      have := (Measure.infinitePi_map_eval (μ := fun _ : ℤ => W.nu) j)
      simpa [Weights.lawZ] using this
    simp only [h1]
    have hid : (fun (ω : ℤ → Step) (i : ℤ) => ω i) = id := rfl
    rw [hid, Measure.map_id]
    rfl
  refine hind.indepFun_set _ _ ?_ (fun j => measurable_pi_apply j)
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_Iic, Set.mem_Ici] at ha hb
  omega

/-- The independence argument: if `A`, `B` are a.s. measurable functions of the past and future of
`Ψ ξ`, and `Ψ` maps `W.lawZ` to `W.dual.lawZ`, then `A`, `B` are independent under `W.lawZ`. -/
theorem indep_of_geo (W : Weights) {Ψ : (ℤ → Step) → (ℤ → Step)} (hΨ : AEMeasurable Ψ W.lawZ)
    (hlaw : W.lawZ.map Ψ = W.dual.lawZ)
    {G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap} {G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) {A B : (ℤ → Step) → Option LocalMap}
    (hA : ∀ᵐ ξ ∂W.lawZ, A ξ = G₁ (fun j : Set.Iic (0 : ℤ) => Ψ ξ j))
    (hB : ∀ᵐ ξ ∂W.lawZ, B ξ = G₂ (fun j : Set.Ici (1 : ℤ) => Ψ ξ j)) : IndepFun A B W.lawZ := by
  have hind := indepFun_iic_ici W.dual
  set P : (ℤ → Step) → (Set.Iic (0 : ℤ) → Step) := fun η j => η j with hP
  set F : (ℤ → Step) → (Set.Ici (1 : ℤ) → Step) := fun η j => η j with hF
  have mP : Measurable P := Measurable.of_eval fun j => measurable_pi_apply _
  have mF : Measurable F := Measurable.of_eval fun j => measurable_pi_apply _
  have mPΨ : AEMeasurable (fun ξ => P (Ψ ξ)) W.lawZ := mP.comp_aemeasurable hΨ
  have mFΨ : AEMeasurable (fun ξ => F (Ψ ξ)) W.lawZ := mF.comp_aemeasurable hΨ
  have h0 : IndepFun (fun ξ => P (Ψ ξ)) (fun ξ => F (Ψ ξ)) W.lawZ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map mPΨ mFΨ]
    rw [indepFun_iff_map_prod_eq_prod_map_map mP.aemeasurable mF.aemeasurable] at hind
    have e1 : W.lawZ.map (fun ξ => P (Ψ ξ)) = W.dual.lawZ.map P := by
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable mP.aemeasurable hΨ]; rfl
    have e2 : W.lawZ.map (fun ξ => F (Ψ ξ)) = W.dual.lawZ.map F := by
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable mF.aemeasurable hΨ]; rfl
    have e3 : W.lawZ.map (fun ξ => (P (Ψ ξ), F (Ψ ξ))) = W.dual.lawZ.map (fun η => (P η, F η)) := by
      rw [← hlaw, AEMeasurable.map_map_of_aemeasurable (mP.prodMk mF).aemeasurable hΨ]; rfl
    rw [e1, e2, e3]; exact hind
  have h1 : IndepFun (fun ξ => G₁ (P (Ψ ξ))) (fun ξ => G₂ (F (Ψ ξ))) W.lawZ := h0.comp h₁ h₂
  exact h1.congr (hA.mono fun ξ h => h.symm) (hB.mono fun ξ h => h.symm)

end BipolarBusemann.Internal.Section4

end
