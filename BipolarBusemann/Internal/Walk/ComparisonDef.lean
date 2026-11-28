module

public import BipolarBusemann.Internal.Walk.DonskerC
public import BipolarBusemann.Infrastructure.Walk.Cond.PathFunctional
public import BipolarBusemann.Infrastructure.Walk.Cond.PolyKnots
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Density

/-!
# The rescaled conditioned walk and its dictionary with the polygonal path (packet IP3)

* `condWalk W n x ζ t = ((x + L(⌊nt⌋)) / (σ_L √n), R(⌊nt⌋) / (σ_R √n))` is the rescaled path of the walk
  with steps `ζ` whose first coordinate starts at `x` (and whose second coordinate starts at `0`); it
  is the object whose law under `P̂ₓ` is studied in step V3.  For `x = 0` it is `diffusiveWalk`.
* `gridPar W n x t` is the parameter `(x/(σ_L√n), (⌊n tⱼ⌋/n)ⱼ)` of the path functionals of
  `Infrastructure/Walk/Cond/PathFunctional`.
* `shiftPts_polyDiffusive`, `wgt_polyDiffusive`, `alive_iff_minVal_nonneg`: evaluated on the polygonal
  path `polyDiffusive W n ζ`, the functionals are the grid values of `condWalk`, the weight
  `(x + L_N)/(σ_L √n)` and the discrete survival event `∀ j ≤ N, x + L_j ≥ 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Filter
open BipolarBusemann.Infrastructure.Walk.Cond BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.Donsker BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann

/-- The rescaled walk with first coordinate started at `x`. -/
def condWalk (W : Weights) (n x : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) : ℝ × ℝ :=
  (((x : ℝ) + ((Lsum Lstep ⌊(n : ℝ≥0) * t⌋₊ ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ)),
    ((Lsum Rstep ⌊(n : ℝ≥0) * t⌋₊ ζ : ℤ) : ℝ) / (W.sigmaR * √(n : ℝ)))

/-- The grid parameter `(x / (σ_L √n), (⌊n t_j⌋ / n)_j)`. -/
def gridPar (W : Weights) {k : ℕ} (n x : ℕ) (t : Fin (k + 1) → ℝ≥0) : Par k :=
  ((x : ℝ) / (W.sigmaL * √(n : ℝ)), fun j ↦ ((⌊(n : ℝ) * (t j : ℝ)⌋₊ : ℕ) : ℝ) / n)

theorem floor_nnreal_mul (n : ℕ) (t : ℝ≥0) : ⌊(n : ℝ≥0) * t⌋₊ = ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  have h := Nonneg.nat_floor_coe ((n : ℝ≥0) * t)
  exact h.symm.trans rfl

theorem sum_lsum_eq {α : Type*} (f : α → ℤ) (N : ℕ) (ζ : ℕ → α) :
    ((Lsum f N ζ : ℤ) : ℝ) = ∑ i ∈ Finset.range N, ((f (ζ i) : ℤ) : ℝ) := by
  simp [Lsum]

variable (W : Weights)

/-- The polygonal path at a knot is the rescaled walk. -/
theorem pathAt_polyDiffusive_knot {n : ℕ} (hn : 0 < n) (N : ℕ) (ζ : ℕ → Step) :
    pathAt (polyDiffusive W n ζ) ((N : ℝ) / n) =
      (((Lsum Lstep N ζ : ℤ) : ℝ) / (W.sigmaL * √(n : ℝ)),
        ((Lsum Rstep N ζ : ℤ) : ℝ) / (W.sigmaR * √(n : ℝ))) := by
  have hs : 0 ≤ (N : ℝ) / n := by positivity
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  have hR := sigmaR_pos W
  unfold pathAt
  rw [polyDiffusive_apply, Real.coe_toNNReal _ hs]
  simp only [normStepX, normStepY]
  rw [polyFun_at_knot _ hn, polyFun_at_knot _ hn, sum_lsum_eq, sum_lsum_eq]
  simp only [← Finset.sum_div]
  ext
  · simp only; field_simp
  · simp only; field_simp

theorem shiftPts_polyDiffusive {k : ℕ} {n : ℕ} (hn : 0 < n) (x : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ζ : ℕ → Step) :
    shiftPts (gridPar W n x t) (polyDiffusive W n ζ) = fun j ↦ condWalk W n x ζ (t j) := by
  funext j
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  unfold shiftPts gridPar condWalk
  simp only
  rw [pathAt_polyDiffusive_knot W hn, floor_nnreal_mul]
  ext
  · simp only; field_simp
  · rfl

theorem wgt_polyDiffusive {k : ℕ} {n : ℕ} (hn : 0 < n) (x : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ζ : ℕ → Step) :
    wgt (gridPar W n x t) (polyDiffusive W n ζ) =
      ((x : ℝ) + ((Lsum Lstep ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊ ζ : ℤ) : ℝ)) /
        (W.sigmaL * √(n : ℝ)) := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  unfold wgt gridPar
  simp only
  rw [pathAt_polyDiffusive_knot W hn]
  field_simp

/-- The discrete survival event is `0 ≤ min_{s ≤ T}(a + ω₁(s))` for the polygonal path. -/
theorem alive_iff_minVal_nonneg {k : ℕ} {n : ℕ} (hn : 0 < n) (x : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ζ : ℕ → Step) :
    (∀ j ≤ ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊, 0 ≤ (x : ℤ) + Lsum Lstep j ζ) ↔
      0 ≤ minVal (gridPar W n x t) (polyDiffusive W n ζ) := by
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL := sigmaL_pos W
  set N := ⌊(n : ℝ) * (t (Fin.last k) : ℝ)⌋₊ with hN
  have hT : 0 ≤ (gridPar W n x t).2 (Fin.last k) := by
    simp only [gridPar]; positivity
  rw [minVal_nonneg_iff _ _ hT]
  have hknot : ∀ j : ℕ, (gridPar W n x t).1 + (pathAt (polyDiffusive W n ζ) ((j : ℝ) / n)).1 =
      ((x : ℝ) + ((Lsum Lstep j ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ)) := by
    intro j
    rw [pathAt_polyDiffusive_knot W hn]
    simp only [gridPar]
    field_simp
  constructor
  · intro h s hs0 hsT
    have hsT' : s ≤ (N : ℝ) / n := hsT
    have hfun : (gridPar W n x t).1 + (pathAt (polyDiffusive W n ζ) s).1 =
        (gridPar W n x t).1 + polyFun (fun i ↦ normStepX W i ζ) n s := by
      simp only [pathAt, polyDiffusive_apply, Real.coe_toNNReal _ hs0]
    rw [hfun]
    refine polyFun_lower_of_knots _ hn N _ (fun j hj ↦ ?_) hs0 hsT'
    have := hknot j
    simp only [pathAt, polyDiffusive_apply, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ j / n)]
      at this
    rw [← polyFun_at_knot _ hn j, this]
    have := h j hj
    have : (0 : ℝ) ≤ (x : ℝ) + ((Lsum Lstep j ζ : ℤ) : ℝ) := by exact_mod_cast this
    positivity
  · intro h j hj
    have h1 := h ((j : ℝ) / n) (by positivity) (by
      show (j : ℝ) / n ≤ (N : ℝ) / n
      gcongr)
    rw [hknot j] at h1
    have : (0 : ℝ) ≤ (x : ℝ) + ((Lsum Lstep j ζ : ℤ) : ℝ) := by
      by_contra hneg
      have : ((x : ℝ) + ((Lsum Lstep j ζ : ℤ) : ℝ)) / (W.sigmaL * √(n : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (not_le.1 hneg) (by positivity)
      linarith
    exact_mod_cast this

end BipolarBusemann.Internal.Walk
