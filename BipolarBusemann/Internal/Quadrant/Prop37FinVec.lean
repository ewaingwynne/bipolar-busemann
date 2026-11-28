/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Fin
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceOptionMapWM
public import BipolarBusemann.Frozen.Maps.instCountableMapWM

/-!
# Prop 3.7, finite-`s` independence, step 3: the sequences of finite sides (packet G6; S37.7)

`sideSeq side q X ζ = (M^{side}_s(ζ))_{s ∈ ℕ} : ℕ → Option MapWM`.

* `nullMeasurableSet_sideEv`: the events `sideEv` are null-measurable.
* `aemeasurable_sideSeq`: `sideSeq` is a.e.-measurable (product of the discrete σ-algebras).
* `indepFun_sideSeq`: **the sequences `(M^L_s)_s` and `(M^R_s)_s` are independent** (for either `q`),
  by the `π`-system of finite cylinders and `sideEv_indep`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

/-- The whole sequence of finite sides `(M^{side}_s)_{s ∈ ℕ}`. -/
def sideSeq (side q : Bool) (X : XDPKind) (ζ : ℕ → Step) : ℕ → Option MapWM :=
  fun s => sideMapZ side q X s ζ

theorem nullMeasurableSet_sideEv (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (side q : Bool) (X : XDPKind) (I : Finset ℕ) (S : Set ((i : I) → Option MapWM)) :
    NullMeasurableSet (sideEv side q X I S) μ := by
  obtain ⟨A, hAm, hAeq, -⟩ := exists_measurable_modification_Ek W hμ (I.sup id)
    (Aev := sideEv side q X I S) (sidePast side q X I S)
    (fun k hk => ae_sideEv_det W hμ hk side q X I S
      (fun i hi => Finset.le_sup (f := id) hi))
  exact hAm.nullMeasurableSet.congr hAeq

theorem aemeasurable_sideSeq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (side q : Bool) (X : XDPKind) : AEMeasurable (sideSeq side q X) μ := by
  refine aemeasurable_pi_iff.2 fun s => aemeasurable_to_countable' fun v => ?_
  have := nullMeasurableSet_sideEv W hμ side q X {s} {w | w ⟨s, Finset.mem_singleton_self s⟩ = v}
  convert this using 1
  ext ζ
  simp [sideEv, sideVec, sideSeq]

/-- **The sequences of finite sides are independent**: `(M^L_s)_s ⟂ (M^R_s)_s`. -/
theorem indepFun_sideSeq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (q : Bool) (X : XDPKind) : IndepFun (sideSeq true q X) (sideSeq false q X) μ := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have hL := aemeasurable_sideSeq W hμ true q X
  have hR := aemeasurable_sideSeq W hμ false q X
  set f := hL.mk (sideSeq true q X) with hf
  set g := hR.mk (sideSeq false q X) with hg
  have hfm : Measurable f := hL.measurable_mk
  have hgm : Measurable g := hR.measurable_mk
  have hfe : sideSeq true q X =ᵐ[μ] f := hL.ae_eq_mk
  have hge : sideSeq false q X =ᵐ[μ] g := hR.ae_eq_mk
  suffices h : IndepFun f g μ from h.congr hfe.symm hge.symm
  have hpre : ∀ (h : (ℕ → Step) → ℕ → Option MapWM) (Y : (ℕ → Step) → ℕ → Option MapWM),
      Y =ᵐ[μ] h → ∀ (t : Set (ℕ → Option MapWM)), (Y ⁻¹' t) =ᵐ[μ] (h ⁻¹' t) := by
    intro h Y hY t
    filter_upwards [hY] with ζ hζ
    simp [hζ]
  refine IndepSets.indep (hfm.comap_le) (hgm.comap_le) ?_ ?_ ?_ ?_ ?_
    (p1 := (fun t => f ⁻¹' t) '' measurableCylinders (fun _ : ℕ => Option MapWM))
    (p2 := (fun t => g ⁻¹' t) '' measurableCylinders (fun _ : ℕ => Option MapWM))
  · exact (isPiSystem_measurableCylinders (α := fun _ : ℕ => Option MapWM)).comap f
  · exact (isPiSystem_measurableCylinders (α := fun _ : ℕ => Option MapWM)).comap g
  · rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
  · rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
  · rw [IndepSets_iff]
    rintro _ _ ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩
    obtain ⟨I, S, -, rfl⟩ := (mem_measurableCylinders _).1 ht1
    obtain ⟨J, S', -, rfl⟩ := (mem_measurableCylinders _).1 ht2
    have e1 := hpre f (sideSeq true q X) hfe (cylinder I S)
    have e2 := hpre g (sideSeq false q X) hge (cylinder J S')
    have key := sideEv_indep W hμ q X I J S S'
    have h1 : sideSeq true q X ⁻¹' cylinder I S = sideEv true q X I S := rfl
    have h2 : sideSeq false q X ⁻¹' cylinder J S' = sideEv false q X J S' := rfl
    rw [h1] at e1
    rw [h2] at e2
    rw [← measure_congr e1, ← measure_congr e2, ← measure_congr (e1.inter e2)]
    exact key

end BipolarBusemann.Internal.Quadrant

end
