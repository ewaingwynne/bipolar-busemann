module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Indep41Basic
public import BipolarBusemann.Internal.Section4.GeoMeasHreg
public import BipolarBusemann.Internal.Section4.HatMeasTau
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.Prop41LawMain
public import BipolarBusemann.Internal.Transport.Coupling

/-!
# Prop 4.1 (a), packet T6a

* `indep_tau1`: `hatMap` and `hatMap'` at `τ₁` are independent (`indep_of_geo` with `Ψ = Psi`).
* `law_pair_tau1`: the pair at `τ₁` has the law of the pair at `0` (strong Markov).
* `prop41_indep`: conjunct (a) of `prop_4_1`, for every `n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Independence of `f, g` depends only on the law of the pair. -/
theorem indepFun_of_map_pair_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → α} {g : Ω → β} {f' : Ω' → α} {g' : Ω' → β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hf' : AEMeasurable f' ν) (hg' : AEMeasurable g' ν)
    (h : μ.map (fun ω => (f ω, g ω)) = ν.map (fun ω => (f' ω, g' ω)))
    (hind : IndepFun f g μ) : IndepFun f' g' ν := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf hg] at hind
  rw [indepFun_iff_map_prod_eq_prod_map_map hf' hg']
  have e1 : μ.map f = ν.map f' := by
    have : μ.map f = (μ.map (fun ω => (f ω, g ω))).map Prod.fst := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hf.prodMk hg)]; rfl
    rw [this, h, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hf'.prodMk hg')]; rfl
  have e2 : μ.map g = ν.map g' := by
    have : μ.map g = (μ.map (fun ω => (f ω, g ω))).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hf.prodMk hg)]; rfl
    rw [this, h, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hf'.prodMk hg')]; rfl
  rw [← h, hind, e1, e2]

/-- Conjunct (a) at `τ₁`. -/
theorem indep_tau1 (W : Weights) :
    IndepFun (fun ξ => hatMap (shiftSeq ξ (tau1Z ξ))) (fun ξ => hatMap' (shiftSeq ξ (tau1Z ξ))) W.lawZ := by
  obtain ⟨G₁, G₂, h₁, h₂, h⟩ := geo_functional W
  have := indep_of_geo W (Transport.aemeasurable_Psi W) (Transport.coup_law W) h₁ h₂
    (A := fun ξ => hatMap' (shiftSeq ξ (tau1Z ξ))) (B := fun ξ => hatMap (shiftSeq ξ (tau1Z ξ)))
    (h.mono fun ξ hξ => hξ.1) (h.mono fun ξ hξ => hξ.2)
  exact this.symm

end BipolarBusemann.Internal.Section4

end
