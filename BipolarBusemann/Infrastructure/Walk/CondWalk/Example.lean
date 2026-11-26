/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Infrastructure.Walk.CondWalk.Drift
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Regeneration
public import BipolarBusemann.Infrastructure.Walk.Fluct.Example

/-!
# Non-vacuity of the `CondWalk` hypotheses

`q = uniformStepLaw` on `ℤ` (uniform on `{-1, 0, 1}`) with `lstep = id` and `rstep = -id` satisfies the
generic hypotheses (`IsProbabilityMeasure q`, `SkipFreeStepLaw (q.map lstep)`, `RStepData`), so
`Phat`, `Phat_forever_ge`, the drift facts, etc. are applicable.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann.Infrastructure.Walk.CondWalk

open BipolarBusemann.Infrastructure.Walk.Fluct

instance : SkipFreeStepLaw (Measure.map (id : ℤ → ℤ) uniformStepLaw) := by
  rw [Measure.map_id]; infer_instance

theorem rstepData_uniform : RStepData uniformStepLaw (id : ℤ → ℤ) (fun s => -s) where
  eq_one_iff s := by simp only [id]; omega
  nonneg s h := by simp only [id] at h; omega
  integrable_rstep := integrable_uniform _
  integral_rstep := by rw [integral_uniform]; norm_num
  integrable_cD := integrable_uniform _

/-- The Lemma 3.10 statement for the uniform law, as a sample instantiation. -/
theorem uniform_phat_forever (x s : ℕ) (hs : s ≤ x) :
    Phat uniformStepLaw (id : ℤ → ℤ) x {ω | ∀ j, (x : ℤ) - s ≤ (x : ℤ) + Lsum id j ω} =
      ENNReal.ofReal (renewalU (uniformStepLaw.map (id : ℤ → ℤ)) s /
        renewalU (uniformStepLaw.map (id : ℤ → ℤ)) x) :=
  Phat_forever_ge hs

end BipolarBusemann.Infrastructure.Walk.CondWalk
