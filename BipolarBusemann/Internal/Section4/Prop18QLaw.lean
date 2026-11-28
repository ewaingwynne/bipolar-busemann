module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 1: from equality of process laws

Generic probability lemmas.  A countable-or-not family of `ℤ`-valued random variables is independent
iff its joint law is the product of its marginals (`iIndepFun_iff_map_fun_eq_infinitePi_map₀`), and the
joint law determines every marginal.  Hence an equality of the laws of two processes transfers
independence (`iIndepFun_iff_of_map_eq`) and identical distribution of coordinates
(`identDistrib_of_map_eq`) from one probability space to the other.

* `prop18_incr_indep_of_law`: the increments `Y(k) - Y(k-1)`, `k ≥ 1`, are independent as soon as their
  joint law is that of the increments `X(k+1) - X(k)`, `k ≥ 1`, of a process whose increments indexed by
  `ℤ` are independent;
* `prop18_incr_ident_of_law`: the same for identical distribution.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open MeasureTheory ProbabilityTheory

section Generic

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

theorem marg_eq_of_map_eq (X : ι → Ω → ℤ) (Y : ι → Ω' → ℤ)
    (hX : AEMeasurable (fun ω i => X i ω) P) (hY : AEMeasurable (fun ω i => Y i ω) P')
    (h : P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω)) (i : ι) :
    P.map (X i) = P'.map (Y i) := by
  have e1 : P.map (X i) = (P.map (fun ω i => X i ω)).map (fun x : ι → ℤ => x i) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX).symm
  have e2 : P'.map (Y i) = (P'.map (fun ω i => Y i ω)).map (fun x : ι → ℤ => x i) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hY).symm
  rw [e1, e2, h]

theorem iIndepFun_iff_of_map_eq [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ι → Ω → ℤ) (Y : ι → Ω' → ℤ)
    (hX : AEMeasurable (fun ω i => X i ω) P) (hY : AEMeasurable (fun ω i => Y i ω) P')
    (h : P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω)) :
    iIndepFun X P ↔ iIndepFun Y P' := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hX, iIndepFun_iff_map_fun_eq_infinitePi_map₀ hY, h]
  have : (fun i => P.map (X i)) = fun i => P'.map (Y i) := funext (marg_eq_of_map_eq X Y hX hY h)
  rw [this]

theorem identDistrib_of_map_eq (X : ι → Ω → ℤ) (Y : ι → Ω' → ℤ)
    (hX : AEMeasurable (fun ω i => X i ω) P) (hY : AEMeasurable (fun ω i => Y i ω) P')
    (h : P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω)) (i : ι) :
    IdentDistrib (X i) (Y i) P P' :=
  ⟨hX.eval i, hY.eval i, marg_eq_of_map_eq X Y hX hY h i⟩

end Generic

section Assembly

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The increments `Y(k) - Y(k-1)`, `k ≥ 1`, of a process indexed by `ℕ`. -/
def incrY (Y : Ω → ℕ → ℤ) (k : ℕ+) (ω : Ω) : ℤ := Y ω k - Y ω ((k : ℕ) - 1)

/-- The shifted increments `X(k+1) - X(k)`, `k ≥ 1`, of a process indexed by `ℤ`. -/
def incrX (X : Ω' → ℤ → ℤ) (k : ℕ+) (ω : Ω') : ℤ := X ω ((k : ℤ) + 1) - X ω (k : ℤ)

theorem incrX_eq (X : Ω' → ℤ → ℤ) (k : ℕ+) :
    incrX X k = fun ω => X ω (((k : ℤ) + 1)) - X ω (((k : ℤ) + 1) - 1) := by
  funext ω; simp [incrX]

/-- **Independence of the increments from equality of laws.** -/
theorem prop18_incr_indep_of_law [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Y : Ω → ℕ → ℤ) (hY : Measurable Y) (X : Ω' → ℤ → ℤ) (hX : Measurable X)
    (hlaw : P.map (fun ω k => incrY Y k ω) = P'.map (fun ω' k => incrX X k ω'))
    (h17 : iIndepFun (fun (k : ℤ) (ω' : Ω') => X ω' k - X ω' (k - 1)) P') :
    iIndepFun (fun (k : ℕ+) (ω : Ω) => Y ω k - Y ω ((k : ℕ) - 1)) P := by
  have hYm : AEMeasurable (fun ω k => incrY Y k ω) P := by
    refine (measurable_pi_iff.2 fun k => ?_).aemeasurable
    exact ((measurable_pi_apply _).comp hY).sub ((measurable_pi_apply _).comp hY)
  have hXm : AEMeasurable (fun ω' k => incrX X k ω') P' := by
    refine (measurable_pi_iff.2 fun k => ?_).aemeasurable
    exact ((measurable_pi_apply _).comp hX).sub ((measurable_pi_apply _).comp hX)
  have h1 : iIndepFun (fun (k : ℕ+) (ω' : Ω') => incrX X k ω') P' := by
    have hg : Function.Injective (fun k : ℕ+ => ((k : ℤ) + 1)) := fun a b h => by
      apply PNat.eq; have := add_right_cancel h; exact_mod_cast this
    have := h17.precomp hg
    simpa only [incrX_eq] using this
  have := (iIndepFun_iff_of_map_eq (fun (k : ℕ+) (ω : Ω) => incrY Y k ω)
    (fun (k : ℕ+) (ω' : Ω') => incrX X k ω') hYm hXm hlaw).2 h1
  exact this

/-- **Identical distribution of the increments from equality of laws.** -/
theorem prop18_incr_ident_of_law [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Y : Ω → ℕ → ℤ) (hY : Measurable Y) (X : Ω' → ℤ → ℤ) (hX : Measurable X)
    (hlaw : P.map (fun ω k => incrY Y k ω) = P'.map (fun ω' k => incrX X k ω'))
    (h17 : ∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ω' => X ω' k - X ω' (k - 1))
      (fun ω' => X ω' 1 - X ω' 0) P' P') (k : ℕ+) :
    IdentDistrib (fun ω => Y ω k - Y ω ((k : ℕ) - 1)) (fun ω => Y ω 1 - Y ω 0) P P := by
  have hYm : AEMeasurable (fun ω k => incrY Y k ω) P := by
    refine (measurable_pi_iff.2 fun k => ?_).aemeasurable
    exact ((measurable_pi_apply _).comp hY).sub ((measurable_pi_apply _).comp hY)
  have hXm : AEMeasurable (fun ω' k => incrX X k ω') P' := by
    refine (measurable_pi_iff.2 fun k => ?_).aemeasurable
    exact ((measurable_pi_apply _).comp hX).sub ((measurable_pi_apply _).comp hX)
  have hid := identDistrib_of_map_eq (fun (k : ℕ+) (ω : Ω) => incrY Y k ω)
    (fun (k : ℕ+) (ω' : Ω') => incrX X k ω') hYm hXm hlaw
  have hk : IdentDistrib (fun ω => Y ω k - Y ω ((k : ℕ) - 1)) (fun ω' => X ω' ((k : ℤ) + 1) -
      X ω' (k : ℤ)) P P' := by
    have := hid k
    simpa only [incrY, incrX] using this
  have h1 : IdentDistrib (fun ω => Y ω 1 - Y ω 0) (fun ω' => X ω' (((1 : ℕ+) : ℤ) + 1) -
      X ω' ((1 : ℕ+) : ℤ)) P P' := by
    have := hid 1
    simpa only [incrY, incrX, PNat.one_coe, Nat.sub_self] using this
  have hx1 : IdentDistrib (fun ω' => X ω' ((k : ℤ) + 1) - X ω' (k : ℤ))
      (fun ω' => X ω' (((1 : ℕ+) : ℤ) + 1) - X ω' ((1 : ℕ+) : ℤ)) P' P' := by
    have a := h17 ((k : ℤ) + 1) (by have := k.pos; omega)
    have b := h17 (((1 : ℕ+) : ℤ) + 1) (by simp)
    simp only [add_sub_cancel_right] at a b
    exact a.trans b.symm
  exact hk.trans (hx1.trans h1.symm)

end Assembly

end BipolarBusemann.Internal.Section4

end
