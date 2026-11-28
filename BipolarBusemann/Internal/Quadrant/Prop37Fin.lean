/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37FinGen
public import BipolarBusemann.Internal.Quadrant.Prop37SideDet
public import BipolarBusemann.Internal.Quadrant.Prop37SideDetR

/-!
# Prop 3.7, finite-`s` independence, step 2: the finite sides (packet G6; S37.7)

* `sideVec side q X I ζ = (M^{side}_i(ζ))_{i ∈ I}` and `sideEv side q X I S` the event that this finite
  vector lies in `S`.
* `exists_measurable_modification_Ek`: an event which, a.s. on `E_k(s)` and for all `k ≥ 1`, is the
  preimage of a set of past words, is a.e. equal to a *measurable* event with the same property
  (`liminf` over `k`; `E_k(s)` holds eventually a.s.).
* `sideEv_indep`: `μ(sideEv true I S ∩ sideEv false J S') = μ(sideEv true I S) μ(sideEv false J S')`
  (outer measure; the events are a.e. equal to measurable events).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory Filter Topology

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

/-- The finite sides `(M^{side}_i)_{i ∈ I}` of the quadrant map. -/
def sideVec (side q : Bool) (X : XDPKind) (I : Finset ℕ) (ζ : ℕ → Step) : (i : I) → Option MapWM :=
  fun i => sideMapZ side q X i ζ

/-- The event that the vector of finite sides lies in `S`. -/
def sideEv (side q : Bool) (X : XDPKind) (I : Finset ℕ) (S : Set ((i : I) → Option MapWM)) :
    Set (ℕ → Step) := {ζ | sideVec side q X I ζ ∈ S}

theorem Ek_mono_s {s s' : ℕ} (h : s' ≤ s) (k : ℕ) : Ek s k ⊆ Ek s' k := fun ζ hζ => by
  obtain ⟨h1, h2⟩ := hζ
  have : (s' : ℤ) ≤ s := by exact_mod_cast h
  exact ⟨by omega, by omega⟩

/-- Determinacy of the finite sides on `E_k(s)`, for either `q`. -/
theorem ae_sideMapZ_eq_q (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (q : Bool) (X : XDPKind) (s : ℕ) (side : Bool) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → sideMapZ side q X s ζ =
      sideMapF side s ((clsAll (qPast ζ k)).bind (if side then partL q X else partR q X)) := by
  cases q
  · exact ae_sideMapZ_eq_R W hμ hk X s side
  · exact ae_sideMapZ_eq W hμ hk X s side

/-- The set of past words detecting the event `sideEv side q X I S`. -/
def sidePast (side q : Bool) (X : XDPKind) (I : Finset ℕ) (S : Set ((i : I) → Option MapWM)) :
    Set (List Step) :=
  {u | (fun i : I => sideMapF side i ((clsAll u).bind (if side then partL q X else partR q X))) ∈ S}

theorem ae_sideEv_det (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (side q : Bool) (X : XDPKind) (I : Finset ℕ) (S : Set ((i : I) → Option MapWM))
    {s : ℕ} (hs : ∀ i ∈ I, i ≤ s) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ sideEv side q X I S ↔ qPast ζ k ∈ sidePast side q X I S) := by
  have hall : ∀ᵐ ζ ∂μ, ∀ i : I, ζ ∈ Ek i k → sideMapZ side q X i ζ =
      sideMapF side i ((clsAll (qPast ζ k)).bind (if side then partL q X else partR q X)) :=
    ae_all_iff.2 fun i => ae_sideMapZ_eq_q W hμ hk q X i side
  filter_upwards [hall] with ζ h hE
  have hv : sideVec side q X I ζ = fun i : I => sideMapF side i
      ((clsAll (qPast ζ k)).bind (if side then partL q X else partR q X)) :=
    funext fun i => h i (Ek_mono_s (hs i i.2) k hE)
  simp only [sideEv, sidePast, Set.mem_ofPred_eq, hv]

/-- A measurable event a.e. equal to an event detected by the past on `E_k(s)`. -/
theorem exists_measurable_modification_Ek (W : Weights) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) (s : ℕ) {Aev : Set (ℕ → Step)} (U : Set (List Step))
    (hdet : ∀ k, 1 ≤ k → ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ Aev ↔ qPast ζ k ∈ U)) :
    ∃ A : Set (ℕ → Step), MeasurableSet A ∧ A =ᵐ[μ] Aev ∧
      ∀ k, 1 ≤ k → ∀ᵐ ζ ∂μ, ζ ∈ Ek s k → (ζ ∈ A ↔ qPast ζ k ∈ U) := by
  set P : ℕ → Set (ℕ → Step) := fun k => Ek s (k + 1) ∩ (fun ζ => qPast ζ (k + 1)) ⁻¹' U with hP
  set A : Set (ℕ → Step) := {ζ | ∀ᶠ k in atTop, ζ ∈ P k} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋃ N, ⋂ k ∈ Set.Ici N, P k := by
      ext ζ
      simp only [hA, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_Ici,
        Filter.eventually_atTop]
    rw [this]
    refine MeasurableSet.iUnion fun N => MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
    exact (measurableSet_Ek s (k + 1)).inter (measurableSet_qPast_preimage (k + 1) U)
  have hae : ∀ᵐ ζ ∂μ, (∀ k, 1 ≤ k → ζ ∈ Ek s k → (ζ ∈ Aev ↔ qPast ζ k ∈ U)) ∧
      ∀ᶠ k in atTop, ζ ∈ Ek s k := by
    have h1 : ∀ᵐ ζ ∂μ, ∀ k, 1 ≤ k → ζ ∈ Ek s k → (ζ ∈ Aev ↔ qPast ζ k ∈ U) :=
      ae_all_iff.2 fun k => by
        by_cases hk : 1 ≤ k
        · filter_upwards [hdet k hk] with ζ h _ using h
        · exact Filter.Eventually.of_forall fun ζ h => absurd h hk
    filter_upwards [h1, ae_eventually_Ek W hμ s] with ζ h1 h2 using ⟨h1, h2⟩
  have hAeq : A =ᵐ[μ] Aev := by
    filter_upwards [hae] with ζ ⟨h1, h2⟩
    apply eq_iff_iff.2
    simp only [hA, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists
      exact (h1 (k + 1) (by omega) hk.1).2 hk.2
    · intro h
      have h3 : ∀ᶠ k in atTop, ζ ∈ Ek s (k + 1) := (tendsto_add_atTop_nat 1).eventually h2
      filter_upwards [h3] with k hk
      exact ⟨hk, (h1 (k + 1) (by omega) hk).1 h⟩
  refine ⟨A, hAm, hAeq, fun k hk => ?_⟩
  filter_upwards [hdet k hk, hAeq] with ζ h1 h2 hE
  rw [h2]
  exact h1 hE

/-- **Finite-`s` independence** (`bg25:prop4.7`, the step `P(A ∩ B) = P(A) P(B)`): the finite left and
right sides `(M^L_i)_{i ∈ I}`, `(M^R_j)_{j ∈ J}` are independent, for either `q`. -/
theorem sideEv_indep (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (q : Bool)
    (X : XDPKind) (I J : Finset ℕ) (S : Set ((i : I) → Option MapWM))
    (S' : Set ((j : J) → Option MapWM)) :
    μ (sideEv true q X I S ∩ sideEv false q X J S') =
      μ (sideEv true q X I S) * μ (sideEv false q X J S') := by
  set s := max (I.sup id) (J.sup id) with hs
  have hI : ∀ i ∈ I, i ≤ s := fun i hi =>
    le_trans (Finset.le_sup (f := id) hi) (le_max_left _ _)
  have hJ : ∀ j ∈ J, j ≤ s := fun j hj =>
    le_trans (Finset.le_sup (f := id) hj) (le_max_right _ _)
  obtain ⟨A, hAm, hAeq, hAdet⟩ := exists_measurable_modification_Ek W hμ s
    (Aev := sideEv true q X I S) (sidePast true q X I S)
    (fun k hk => ae_sideEv_det W hμ hk true q X I S hI)
  obtain ⟨B, hBm, hBeq, hBdet⟩ := exists_measurable_modification_Ek W hμ s
    (Aev := sideEv false q X J S') (sidePast false q X J S')
    (fun k hk => ae_sideEv_det W hμ hk false q X J S' hJ)
  have key := indep_of_determined W hμ q X s {o | (fun i : I => sideMapF true i o) ∈ S}
    {o | (fun j : J => sideMapF false j o) ∈ S'} hAm hBm hAdet hBdet
  rw [measure_congr hAeq, measure_congr hBeq, measure_congr (hAeq.inter hBeq)] at key
  exact key

end BipolarBusemann.Internal.Quadrant

end
