/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Density
public import BipolarBusemann.Infrastructure.Walk.Fluct.Ladder
public import BipolarBusemann.Infrastructure.Walk.Fluct.Persistence

/-!
# Lemma 3.10 for the `h`-transformed walk (HT3, part 1)

For `0 ≤ s ≤ x`, `P̂ₓ[x + L_j ≥ x - s for all j] = U(s)/U(x)` (`Phat_forever_ge`).

Proof (design H3): with `E_n = {L_j ≥ -s, j ≤ n}` and `μ = iidLaw q`, the density formula gives
`P̂ₓ(E_n) = U(x)⁻¹ ∫_{E_n} U(x + L_n) dμ`.  Applied at `x = s` (where `E_n` has full `P̂ₛ`-mass) this
gives `∫_{E_n} U(s + L_n) dμ = U(s)`, and subadditivity gives
`∫_{E_n} U(x + L_n) dμ ≤ U(s) + U(x - s) μ(E_n)`.  Finally `μ(E_n) → 0` because `H_k ≥ k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  {q : Measure α} {lstep : α → ℤ}

/-- `E_n = {L_j ≥ -s for all j ≤ n}`. -/
def Eset (lstep : α → ℤ) (s n : ℕ) : Set (ℕ → α) := {ω | ∀ j ≤ n, -(s : ℤ) ≤ Lsum lstep j ω}

theorem measurable_Lsum (lstep : α → ℤ) (j : ℕ) : Measurable (Lsum lstep j : (ℕ → α) → ℤ) := by
  unfold Lsum
  exact Finset.measurable_sum _ fun i _ => (measurable_of_countable lstep).comp (measurable_pi_apply i)

theorem measurableSet_Eset (s n : ℕ) : MeasurableSet (Eset lstep s n) := by
  have : Eset lstep s n = ⋂ j ∈ Finset.range (n + 1), {ω | -(s : ℤ) ≤ Lsum lstep j ω} := by
    ext ω; simp [Eset, Nat.lt_succ_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le measurable_const (measurable_Lsum lstep j)

theorem depsBelow_Eset (s n : ℕ) : DepsBelow n (Eset lstep s n) := by
  intro ω ω' h
  constructor
  · intro hω j hj; rw [← Lsum_congr hj h]; exact hω j hj
  · intro hω j hj; rw [Lsum_congr hj h]; exact hω j hj

theorem Eset_anti (s : ℕ) : Antitone (Eset lstep s) := fun _ _ h _ hω j hj => hω j (hj.trans h)

section
variable [IsProbabilityMeasure q] [SkipFreeStepLaw (q.map lstep)]

theorem dens_eq_on_Eset {x s n : ℕ} (hs : s ≤ x) {ω : ℕ → α} (hω : ω ∈ Eset lstep s n) :
    dens q lstep x n ω = ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n ω).toNat /
      renewalU (q.map lstep) x) := by
  unfold dens
  rw [if_pos]
  intro j hj
  have := hω j hj
  omega

/-- The free integral `I = ∫_{E_n} U(x + L_n) dμ`. -/
def Iint (q : Measure α) (lstep : α → ℤ) (x s n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω in Eset lstep s n, ENNReal.ofReal (renewalU (q.map lstep) ((x : ℤ) + Lsum lstep n ω).toNat)
    ∂(iidLaw q)

theorem Phat_Eset {x s : ℕ} (n : ℕ) (hs : s ≤ x) :
    Phat q lstep x (Eset lstep s n) =
      Iint q lstep x s n * ENNReal.ofReal (renewalU (q.map lstep) x)⁻¹ := by
  rw [Phat_apply_eq x n (measurableSet_Eset s n) (depsBelow_Eset s n), Iint,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_Eset s n) fun ω hω => ?_
  rw [dens_eq_on_Eset hs hω, div_eq_mul_inv, ENNReal.ofReal_mul]
  exact le_trans zero_le_one (one_le_renewalU _)

theorem Phat_Eset_self (s n : ℕ) : Phat q lstep s (Eset lstep s n) = 1 := by
  have hc : Phat q lstep s (Eset lstep s n)ᶜ = 0 := by
    rw [Phat_apply_eq s n (measurableSet_Eset s n).compl
      (fun ω ω' h => not_iff_not.2 (depsBelow_Eset s n ω ω' h))]
    refine (setLIntegral_congr_fun (measurableSet_Eset s n).compl (g := fun _ => 0) ?_).trans
      (by simp)
    intro ω hω
    unfold dens
    rw [if_neg]
    intro h
    exact hω fun j hj => by have := h j hj; omega
  exact (prob_compl_eq_zero_iff (measurableSet_Eset s n)).1 hc

theorem Iint_self (s n : ℕ) :
    Iint q lstep s s n = ENNReal.ofReal (renewalU (q.map lstep) s) := by
  have h1 := Phat_Eset_self (q := q) (lstep := lstep) s n
  rw [Phat_Eset n le_rfl] at h1
  have hU : 0 < renewalU (q.map lstep) s := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
  have h2 : ENNReal.ofReal (renewalU (q.map lstep) s) *
      ENNReal.ofReal (renewalU (q.map lstep) s)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hU.le, mul_inv_cancel₀ hU.ne']; simp
  have hne : ENNReal.ofReal (renewalU (q.map lstep) s)⁻¹ ≠ 0 := by
    simpa using inv_pos.2 hU
  exact (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).1 (h1.trans h2.symm)

theorem Iint_lower {x s : ℕ} (hs : s ≤ x) (n : ℕ) :
    ENNReal.ofReal (renewalU (q.map lstep) s) ≤ Iint q lstep x s n := by
  rw [← Iint_self (q := q) (lstep := lstep) s n]
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' (measurableSet_Eset s n)).2 (Filter.Eventually.of_forall fun ω hω => ?_)
  refine ENNReal.ofReal_le_ofReal (renewalU_mono ?_)
  have := hω n le_rfl
  omega

theorem Iint_upper {x s : ℕ} (hs : s ≤ x) (n : ℕ) :
    Iint q lstep x s n ≤ ENNReal.ofReal (renewalU (q.map lstep) s) +
      ENNReal.ofReal (renewalU (q.map lstep) (x - s)) * iidLaw q (Eset lstep s n) := by
  rw [← Iint_self (q := q) (lstep := lstep) s n, Iint, Iint,
    ← setLIntegral_const (Eset lstep s n)
      (ENNReal.ofReal (renewalU (q.map lstep) (x - s))), ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' (measurableSet_Eset s n)).2 (Filter.Eventually.of_forall fun ω hω => ?_)
  have hn := hω n le_rfl
  have e : ((x : ℤ) + Lsum lstep n ω).toNat = ((s : ℤ) + Lsum lstep n ω).toNat + (x - s) := by omega
  rw [e, ← ENNReal.ofReal_add (le_trans zero_le_one (one_le_renewalU _))
    (le_trans zero_le_one (one_le_renewalU _))]
  exact ENNReal.ofReal_le_ofReal (renewalU_add_le _ _)

theorem tendsto_iidLaw_Eset (s : ℕ) :
    Tendsto (fun n => iidLaw q (Eset lstep s n)) atTop (𝓝 0) := by
  have hT := tendsto_measure_iInter_atTop (μ := iidLaw q) (s := Eset lstep s)
    (fun n => (measurableSet_Eset s n).nullMeasurableSet) (Eset_anti s)
    ⟨0, measure_ne_top _ _⟩
  have h0 : iidLaw q (⋂ n, Eset lstep s n) = 0 := by
    have hΦ : Measurable (fun (ω : ℕ → α) (i : ℕ) => lstep (ω i)) :=
      measurable_pi_iff.2 fun i => (measurable_of_countable lstep).comp (measurable_pi_apply i)
    have hmap : (iidLaw q).map (fun (ω : ℕ → α) (i : ℕ) => lstep (ω i)) =
        iidLaw (q.map lstep) := by
      unfold iidLaw
      exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => q) (f := fun _ => lstep)
        (fun _ => measurable_of_countable lstep)
    have hae := ae_of_ae_map hΦ.aemeasurable (by
      rw [hmap]; exact ae_ladderHeight_ge (p := q.map lstep))
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with ω hω hmem
    have h1 := hω (s + 1)
    set j := (ladderTime (s + 1) fun i => lstep (ω i)).toNat
    have h2 : -(s : ℤ) ≤ Lsum lstep j ω := (Set.mem_iInter.1 hmem j) j le_rfl
    have h3 : ladderHeight (s + 1) (fun i => lstep (ω i)) = -Lsum lstep j ω := rfl
    omega
  rw [h0] at hT
  exact hT

/-- **Lemma 3.10** (paper L1793–1808), generic form: for `0 ≤ s ≤ x`,
`P̂ₓ[x + L_j ≥ x - s for all j] = U(s)/U(x)`. -/
theorem Phat_forever_ge {x s : ℕ} (hs : s ≤ x) :
    Phat q lstep x {ω | ∀ j, (x : ℤ) - s ≤ (x : ℤ) + Lsum lstep j ω} =
      ENNReal.ofReal (renewalU (q.map lstep) s / renewalU (q.map lstep) x) := by
  have hset : {ω : ℕ → α | ∀ j, (x : ℤ) - s ≤ (x : ℤ) + Lsum lstep j ω} = ⋂ n, Eset lstep s n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Eset]
    constructor
    · intro h n j _; have := h j; omega
    · intro h j; have := h j j le_rfl; omega
  rw [hset]
  have hUx : 0 < renewalU (q.map lstep) x := lt_of_lt_of_le zero_lt_one (one_le_renewalU _)
  set c : ℝ≥0∞ := ENNReal.ofReal (renewalU (q.map lstep) x)⁻¹ with hc
  have htarget : ENNReal.ofReal (renewalU (q.map lstep) s / renewalU (q.map lstep) x) =
      ENNReal.ofReal (renewalU (q.map lstep) s) * c := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (le_trans zero_le_one (one_le_renewalU _))]
  rw [htarget]
  have hlow : ENNReal.ofReal (renewalU (q.map lstep) s) * c ≤
      Phat q lstep x (⋂ n, Eset lstep s n) := by
    have hT := tendsto_measure_iInter_atTop (μ := Phat q lstep x) (s := Eset lstep s)
      (fun n => (measurableSet_Eset s n).nullMeasurableSet) (Eset_anti s)
      ⟨0, measure_ne_top _ _⟩
    refine ge_of_tendsto hT (Filter.Eventually.of_forall fun n => ?_)
    simp only [Function.comp]
    rw [Phat_Eset n hs]
    exact mul_le_mul_left (Iint_lower hs n) c
  have hup : Phat q lstep x (⋂ n, Eset lstep s n) ≤
      ENNReal.ofReal (renewalU (q.map lstep) s) * c := by
    have hlim : Tendsto (fun n => (ENNReal.ofReal (renewalU (q.map lstep) s) +
        ENNReal.ofReal (renewalU (q.map lstep) (x - s)) * iidLaw q (Eset lstep s n)) * c) atTop
        (𝓝 ((ENNReal.ofReal (renewalU (q.map lstep) s) +
          ENNReal.ofReal (renewalU (q.map lstep) (x - s)) * 0) * c)) := by
      refine ENNReal.Tendsto.mul_const (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (tendsto_iidLaw_Eset s) (Or.inr ENNReal.ofReal_ne_top))) (Or.inr ?_)
      simp [hc]
    simp only [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    calc Phat q lstep x (⋂ n, Eset lstep s n) ≤ Phat q lstep x (Eset lstep s n) :=
          measure_mono (Set.iInter_subset _ n)
      _ = Iint q lstep x s n * c := Phat_Eset n hs
      _ ≤ _ := mul_le_mul_left (Iint_upper hs n) c
  exact le_antisymm hup hlow

end

end BipolarBusemann.Infrastructure.Walk.CondWalk
