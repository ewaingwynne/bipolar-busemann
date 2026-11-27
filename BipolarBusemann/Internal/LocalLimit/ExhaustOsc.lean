/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.LocalLimit.AssemblyTransfer
public import BipolarBusemann.Infrastructure.Walk.Fluct.Oscillation

/-!
# The two-sided oscillation (2.10) for the walk `Z` under `W.lawZ` (packet LL-B3b)

`OscZ ξ` collects the eight statements of (2.10) for the frozen `Zwalk ξ`:
`inf = -∞` and `sup = +∞` of `L(n)`, `L(-n)`, `R(n)`, `R(-n)` as `n → ∞` (written `∀ x, ∃ n, …`).
`ae_oscZ` proves `∀ᵐ ξ ∂W.lawZ, OscZ ξ`.

Route: the non-degenerate centred laws `W.nu.map Lstep`, `W.nu.map Rstep` satisfy the generic
oscillation theorem of `Fluct.Oscillation`; the forward increments `j ↦ f (ξ (j+1))` and the
backward increments `j ↦ f (ξ (-j))` both push `W.lawZ` forward to `iidLaw (W.nu.map f)`
(`measurePreserving_compInj`), and `Zwalk ξ n`, `Zwalk ξ (-n)` are the (negated) partial sums.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.LocalLimit.Exhaust

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Walk

theorem integrable_Rstep_sq_exh (W : Weights) :
    Integrable (fun s => ((Rstep s : ℤ) : ℝ) ^ 2) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Rstep_face, mom, enorm_pow, Int.cast_natCast, Real.enorm_natCast, one_mul]
    exact (sq_le_succ_rpow' W.η_pos.le y).trans le_add_self

/-- `W.nu.map Lstep` is a centred, square-integrable, non-degenerate law. -/
instance instNondegStepLawL (W : Weights) : NondegStepLaw (W.nu.map Lstep) where
  measure_univ := by
    rw [Measure.map_apply measurable_Lstep MeasurableSet.univ]
    simp
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_Lstep.aemeasurable]
    exact integrable_Lstep_sq W
  integral_id := by
    rw [integral_map measurable_Lstep.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    exact integral_Lstep W
  exists_ne := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Measure.map_apply measurable_Lstep (measurableSet_singleton _)]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) (fun s hs => ?_)))
    · rw [nu_singleton]; exact c_pos W
    · simp only [Set.mem_singleton_iff] at hs
      subst hs; simp

/-- `W.nu.map Rstep` is a centred, square-integrable, non-degenerate law. -/
instance instNondegStepLawR (W : Weights) : NondegStepLaw (W.nu.map Rstep) where
  measure_univ := by
    rw [Measure.map_apply measurable_Rstep MeasurableSet.univ]
    simp
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_Rstep.aemeasurable]
    exact integrable_Rstep_sq_exh W
  integral_id := by
    rw [integral_map measurable_Rstep.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    exact integral_Rstep W
  exists_ne := by
    refine ⟨-1, by norm_num, ?_⟩
    rw [Measure.map_apply measurable_Rstep (measurableSet_singleton _)]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) (fun s hs => ?_)))
    · rw [nu_singleton]; exact c_pos W
    · simp only [Set.mem_singleton_iff] at hs
      subst hs; simp

/-! ### Forward and backward increments -/

/-- The increments read along an injective time map `g : ℕ → ℤ`. -/
theorem measurePreserving_compInj (W : Weights) (g : ℕ → ℤ) (hg : Function.Injective g) :
    MeasurePreserving (fun (ξ : ℤ → Step) (i : ℕ) => ξ (g i)) W.lawZ W.lawN := by
  have hm : Measurable (fun (ξ : ℤ → Step) (i : ℕ) => ξ (g i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (g i)
  refine ⟨hm, ?_⟩
  rw [Weights.lawN]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  have : (fun (ξ : ℤ → Step) (i : ℕ) => ξ (g i)) ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image g)) (fun j => t (Function.invFun g j)) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [Function.leftInverse_invFun hg i]; exact h i hi
    · intro h i hi
      have := h (g i) ⟨i, hi, rfl⟩
      rwa [Function.leftInverse_invFun hg i] at this
  rw [Weights.lawZ, this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.leftInverse_invFun hg i]
  · intro i _ j _ h; exact hg h

theorem injective_fwd : Function.Injective (fun i : ℕ => (i : ℤ) + 1) := by
  intro a b h; simpa using h

theorem injective_bwd : Function.Injective (fun i : ℕ => -(i : ℤ)) := by
  intro a b h; simpa using h

/-- Forward increments `j ↦ f (ξ (j + 1))` have law `iidLaw (W.nu.map f)`. -/
theorem map_lawZ_fwd (W : Weights) (f : Step → ℤ) :
    W.lawZ.map (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ ((j : ℤ) + 1))) = iidLaw (W.nu.map f) := by
  have h1 := (measurePreserving_compInj W _ injective_fwd).map_eq
  have e : (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ ((j : ℤ) + 1))) =
      (fun (ζ : ℕ → Step) (j : ℕ) => f (ζ j)) ∘ (fun (ξ : ℤ → Step) (i : ℕ) => ξ ((i : ℤ) + 1)) :=
    rfl
  have hg : Measurable (fun (ζ : ℕ → Step) (j : ℕ) => f (ζ j)) :=
    Measurable.of_eval fun j => (measurable_of_countable f).comp (measurable_pi_apply j)
  rw [e, ← Measure.map_map hg
      (Measurable.of_eval fun i => measurable_pi_apply ((i : ℤ) + 1)), h1, Weights.lawN]
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => f)
    (fun _ => measurable_of_countable f)

/-- Backward increments `j ↦ f (ξ (-j))` have law `iidLaw (W.nu.map f)`. -/
theorem map_lawZ_bwd (W : Weights) (f : Step → ℤ) :
    W.lawZ.map (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ (-(j : ℤ)))) = iidLaw (W.nu.map f) := by
  have h1 := (measurePreserving_compInj W _ injective_bwd).map_eq
  have e : (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ (-(j : ℤ)))) =
      (fun (ζ : ℕ → Step) (j : ℕ) => f (ζ j)) ∘ (fun (ξ : ℤ → Step) (i : ℕ) => ξ (-(i : ℤ))) :=
    rfl
  have hg : Measurable (fun (ζ : ℕ → Step) (j : ℕ) => f (ζ j)) :=
    Measurable.of_eval fun j => (measurable_of_countable f).comp (measurable_pi_apply j)
  rw [e, ← Measure.map_map hg
      (Measurable.of_eval fun i => measurable_pi_apply (-(i : ℤ))), h1, Weights.lawN]
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => f)
    (fun _ => measurable_of_countable f)

theorem Zwalk_fwd (ξ : ℤ → Step) (n : ℕ) :
    Zwalk ξ (n : ℤ) = ZwalkN (twoToOne ξ) n := Zwalk_twoToOne ξ n

theorem incr_neg_eq (ξ : ℤ → Step) (n : ℕ) :
    incr ξ (-(n : ℤ)) 0 = ∑ i ∈ Finset.range n, (ξ (-(i : ℤ))).vec := by
  induction n with
  | zero => simp [incr]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold incr
    have hI : Finset.Ioc (-((n + 1 : ℕ) : ℤ)) 0 =
        insert (-(n : ℤ)) (Finset.Ioc (-(n : ℤ)) 0) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    rw [hI, Finset.sum_insert (by simp), add_comm]

theorem Zwalk_bwd (ξ : ℤ → Step) (n : ℕ) :
    Zwalk ξ (-(n : ℤ)) = -∑ i ∈ Finset.range n, (ξ (-(i : ℤ))).vec := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Zwalk, incr]
  · have h0 : ¬ (0 ≤ -(n : ℤ)) := by omega
    rw [← incr_neg_eq]
    unfold Zwalk
    simp only [h0, ite_false]

theorem fst_Zwalk_fwd (ξ : ℤ → Step) (n : ℕ) :
    (Zwalk ξ (n : ℤ)).1 = walkSum n (fun j : ℕ => Lstep (ξ ((j : ℤ) + 1))) := by
  rw [Zwalk_fwd]
  simp [ZwalkN, walkSum, Lstep, twoToOne, Prod.fst_sum]

theorem snd_Zwalk_fwd (ξ : ℤ → Step) (n : ℕ) :
    (Zwalk ξ (n : ℤ)).2 = walkSum n (fun j : ℕ => Rstep (ξ ((j : ℤ) + 1))) := by
  rw [Zwalk_fwd]
  simp [ZwalkN, walkSum, Rstep, twoToOne, Prod.snd_sum]

theorem fst_Zwalk_bwd (ξ : ℤ → Step) (n : ℕ) :
    (Zwalk ξ (-(n : ℤ))).1 = -walkSum n (fun j : ℕ => Lstep (ξ (-(j : ℤ)))) := by
  rw [Zwalk_bwd]
  simp [walkSum, Lstep, Prod.fst_sum]

theorem snd_Zwalk_bwd (ξ : ℤ → Step) (n : ℕ) :
    (Zwalk ξ (-(n : ℤ))).2 = -walkSum n (fun j : ℕ => Rstep (ξ (-(j : ℤ)))) := by
  rw [Zwalk_bwd]
  simp [walkSum, Rstep, Prod.snd_sum]

/-! ### The oscillation event -/

/-- The four oscillation conditions (2.10), with `inf = -∞` and `sup = ∞` written elementwise. -/
structure OscZ (ξ : ℤ → Step) : Prop where
  infL_pos : ∀ x : ℤ, ∃ n : ℕ, (Zwalk ξ (n : ℤ)).1 ≤ x
  supL_pos : ∀ x : ℤ, ∃ n : ℕ, x ≤ (Zwalk ξ (n : ℤ)).1
  infL_neg : ∀ x : ℤ, ∃ n : ℕ, (Zwalk ξ (-(n : ℤ))).1 ≤ x
  supL_neg : ∀ x : ℤ, ∃ n : ℕ, x ≤ (Zwalk ξ (-(n : ℤ))).1
  infR_pos : ∀ x : ℤ, ∃ n : ℕ, (Zwalk ξ (n : ℤ)).2 ≤ x
  supR_pos : ∀ x : ℤ, ∃ n : ℕ, x ≤ (Zwalk ξ (n : ℤ)).2
  infR_neg : ∀ x : ℤ, ∃ n : ℕ, (Zwalk ξ (-(n : ℤ))).2 ≤ x
  supR_neg : ∀ x : ℤ, ∃ n : ℕ, x ≤ (Zwalk ξ (-(n : ℤ))).2

theorem ae_fwd (W : Weights) (f : Step → ℤ) [NondegStepLaw (W.nu.map f)] :
    ∀ᵐ ξ ∂W.lawZ, (∀ x : ℤ, ∃ n, x ≤ walkSum n (fun j : ℕ => f (ξ ((j : ℤ) + 1)))) ∧
      ∀ x : ℤ, ∃ n, walkSum n (fun j : ℕ => f (ξ ((j : ℤ) + 1))) ≤ x := by
  have hm : Measurable (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ ((j : ℤ) + 1))) :=
    Measurable.of_eval fun j => (measurable_of_countable f).comp (measurable_pi_apply _)
  have h1 := ae_of_ae_map hm.aemeasurable (by
    rw [map_lawZ_fwd]; exact ae_exists_walkSum_ge (p := W.nu.map f))
  have h2 := ae_of_ae_map hm.aemeasurable (by
    rw [map_lawZ_fwd]; exact ae_exists_walkSum_le (p := W.nu.map f))
  filter_upwards [h1, h2] with ξ a b using ⟨a, b⟩

theorem ae_bwd (W : Weights) (f : Step → ℤ) [NondegStepLaw (W.nu.map f)] :
    ∀ᵐ ξ ∂W.lawZ, (∀ x : ℤ, ∃ n, x ≤ walkSum n (fun j : ℕ => f (ξ (-(j : ℤ))))) ∧
      ∀ x : ℤ, ∃ n, walkSum n (fun j : ℕ => f (ξ (-(j : ℤ)))) ≤ x := by
  have hm : Measurable (fun (ξ : ℤ → Step) (j : ℕ) => f (ξ (-(j : ℤ)))) :=
    Measurable.of_eval fun j => (measurable_of_countable f).comp (measurable_pi_apply _)
  have h1 := ae_of_ae_map hm.aemeasurable (by
    rw [map_lawZ_bwd]; exact ae_exists_walkSum_ge (p := W.nu.map f))
  have h2 := ae_of_ae_map hm.aemeasurable (by
    rw [map_lawZ_bwd]; exact ae_exists_walkSum_le (p := W.nu.map f))
  filter_upwards [h1, h2] with ξ a b using ⟨a, b⟩

/-- **Oscillation (2.10)** (paper `paper.txt:L881-L887`): almost surely the four coordinates
`L(n)`, `L(-n)`, `R(n)`, `R(-n)` of the two-sided walk have `inf = -∞` and `sup = +∞`. -/
theorem ae_oscZ (W : Weights) : ∀ᵐ ξ ∂W.lawZ, OscZ ξ := by
  filter_upwards [ae_fwd W Lstep, ae_bwd W Lstep, ae_fwd W Rstep, ae_bwd W Rstep]
    with ξ ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨n, hn⟩ := a2 x; exact ⟨n, by rw [fst_Zwalk_fwd]; exact hn⟩
  · obtain ⟨n, hn⟩ := a1 x; exact ⟨n, by rw [fst_Zwalk_fwd]; exact hn⟩
  · obtain ⟨n, hn⟩ := b1 (-x); exact ⟨n, by rw [fst_Zwalk_bwd]; omega⟩
  · obtain ⟨n, hn⟩ := b2 (-x); exact ⟨n, by rw [fst_Zwalk_bwd]; omega⟩
  · obtain ⟨n, hn⟩ := c2 x; exact ⟨n, by rw [snd_Zwalk_fwd]; exact hn⟩
  · obtain ⟨n, hn⟩ := c1 x; exact ⟨n, by rw [snd_Zwalk_fwd]; exact hn⟩
  · obtain ⟨n, hn⟩ := d1 (-x); exact ⟨n, by rw [snd_Zwalk_bwd]; omega⟩
  · obtain ⟨n, hn⟩ := d2 (-x); exact ⟨n, by rw [snd_Zwalk_bwd]; omega⟩

end BipolarBusemann.Internal.LocalLimit.Exhaust

end

end
