/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.WeightGlue
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Internal.CutGlue.SeamCount

/-!
# The weight and size identity of the glue (packet CG10, part 3)

* `weightRep_glueRep`: `weightRep ω (glueRep A B) = weightRep ω A * weightRep ω B` (equation (2.20)
  turned into weights);
* `weight_glue_identity`: `c ^ h * (c ^ n * weight m) = (c ^ nA * weight a) * (c ^ nB * weight b)`
  in `ℝ≥0∞` for `n = nA + nB - h` and `m` the class of the glue (equation (2.21)).
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal NNReal

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

theorem finite_faceCount_ne_zero {N : ℕ} (M : DirectedMapWithMissing (Fin N))
    (hM : ∀ d, ¬ M.missing d) :
    {p : ℕ+ × ℕ+ | faceCount M hM p.1 p.2 ≠ 0}.Finite := by
  have hfin : (Set.range (faceType M hM)).Finite := Set.finite_range _
  have hinj : Function.Injective (fun p : ℕ+ × ℕ+ => (((p.1 : ℕ), (p.2 : ℕ)) : ℕ × ℕ)) := by
    intro p p' h
    simp only [Prod.mk.injEq, PNat.coe_inj] at h
    exact Prod.ext h.1 h.2
  refine (hfin.preimage hinj.injOn).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  by_contra hnot
  apply hp
  unfold faceCount
  haveI : IsEmpty {q : CombinatorialMap.FaceQuotient M.toCombinatorialMap //
      ∃ d, Quotient.mk _ d = q ∧ ¬ M.IsOuter d ∧ faceType M hM d = ((p.1 : ℕ), (p.2 : ℕ))} := by
    refine ⟨fun ⟨q, d, _, _, hd⟩ => hnot ⟨d, hd⟩⟩
  exact Nat.card_of_isEmpty

theorem weightRep_eq_of_faceCount_add (ω : ℕ+ → ℕ+ → ℝ≥0) {N N₁ N₂ : ℕ}
    (M : DirectedMapWithMissing (Fin N)) (M₁ : DirectedMapWithMissing (Fin N₁))
    (M₂ : DirectedMapWithMissing (Fin N₂)) (h : ∀ d, ¬ M.missing d) (h₁ : ∀ d, ¬ M₁.missing d)
    (h₂ : ∀ d, ¬ M₂.missing d)
    (hc : ∀ p q, faceCount M h p q = faceCount M₁ h₁ p q + faceCount M₂ h₂ p q) :
    (∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M h p.1 p.2) =
      (∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M₁ h₁ p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M₂ h₂ p.1 p.2 := by
  have hs : ∀ {N' : ℕ} (M' : DirectedMapWithMissing (Fin N')) (h' : ∀ d, ¬ M'.missing d),
      (Function.mulSupport fun p : ℕ+ × ℕ+ => ω p.1 p.2 ^ faceCount M' h' p.1 p.2).Finite := by
    intro N' M' h'
    refine (finite_faceCount_ne_zero M' h').subset ?_
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    simp only [Set.mem_setOf_eq]
    intro h0
    exact hp (by rw [h0, pow_zero])
  rw [← finprod_mul_distrib (hs M₁ h₁) (hs M₂ h₂)]
  refine finprod_congr fun p => ?_
  rw [hc, pow_add]

variable {nA nB ℓ h r : ℕ}

theorem le_add_of_glue (A : Rep nA ℓ h) (B : Rep nB h r) : h ≤ nA + nB := by
  have h1 := (glueCfg A B).card_dart
  have h2 := (glueCfg_spec A B).2.1
  omega

/-- **(2.20), weights.** The weight of the glue is the product of the weights. -/
theorem weightRep_glueRep (ω : ℕ+ → ℕ+ → ℝ≥0) (A : Rep nA ℓ h) (B : Rep nB h r) :
    weightRep ω (glueRep A B) = weightRep ω A * weightRep ω B := by
  unfold weightRep
  refine weightRep_eq_of_faceCount_add ω _ _ _ _ _ _ ?_
  intro p q
  exact (glueCfg A B).faceCount_relabelG_glue (glueEquiv A B) _ p q

/-- **(2.21).** `c ^ h * (c ^ n * weight m) = (c ^ nA * weight a) * (c ^ nB * weight b)` for the glue,
`n = nA + nB - h`. -/
theorem weightRep_glue_identity (W : Weights) (A : Rep nA ℓ h) (B : Rep nB h r) :
    W.c ^ h * (W.c ^ (nA + nB - h) * (weightRep W.ω (glueRep A B) : ℝ≥0∞)) =
      (W.c ^ nA * (weightRep W.ω A : ℝ≥0∞)) * (W.c ^ nB * (weightRep W.ω B : ℝ≥0∞)) := by
  have hpow : W.c ^ h * W.c ^ (nA + nB - h) = W.c ^ nA * W.c ^ nB := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (le_add_of_glue A B)]
  rw [weightRep_glueRep, ENNReal.coe_mul]
  calc W.c ^ h * (W.c ^ (nA + nB - h) * ((weightRep W.ω A : ℝ≥0∞) * (weightRep W.ω B : ℝ≥0∞)))
      = (W.c ^ h * W.c ^ (nA + nB - h)) *
        ((weightRep W.ω A : ℝ≥0∞) * (weightRep W.ω B : ℝ≥0∞)) := by ring
    _ = (W.c ^ nA * W.c ^ nB) * ((weightRep W.ω A : ℝ≥0∞) * (weightRep W.ω B : ℝ≥0∞)) := by
      rw [hpow]
    _ = _ := by ring

end CutGlue

end BipolarBusemann

end
