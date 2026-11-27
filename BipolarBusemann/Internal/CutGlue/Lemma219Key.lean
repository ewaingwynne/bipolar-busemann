/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.PhiDef
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Maps.Weights_massMLR
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMLR

/-!
# Lemma 2.19: the key lemma (packet CG11, part 1)

For `S_h = {m | geodLen? X m.2 = some h}`, `A' = {m | leftPart? X m.2 ∈ A}` and
`B' = {m | rightPart? X m.2 ∈ B}`, the total weights `W(T) = ∑_{m ∈ T} c^{|m|} weight m` satisfy
`W(S_h) * W(S_h ∩ A' ∩ B') = W(S_h ∩ A') * W(S_h ∩ B')` (`key_lemma`), by the bijection `PhiMap` of
CG10 and the weight identity (2.21).  The law `lawMLR` is `Z⁻¹ * W(·)` (`lawMLR_eq_wsum`).
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal NNReal

open MeasureTheory ProbabilityTheory

namespace BipolarBusemann

namespace CutGlue

variable (W : Weights) {X : XDPKind} {ℓ r h : ℕ}

/-- The weight of a class of `M_{ℓ,r}`: `c ^ n * weight m`. -/
def wMLR (m : MLR ℓ r) : ℝ≥0∞ := W.c ^ m.1 * (weight W.ω m.2 : ℝ≥0∞)

/-- The total weight of a set of classes. -/
def wsumMLR (T : Set (MLR ℓ r)) : ℝ≥0∞ := ∑' m, T.indicator (wMLR W) m

theorem lawMLR_eq_wsum (T : Set (MLR ℓ r)) :
    W.lawMLR ℓ r T = (W.massMLR ℓ r)⁻¹ * wsumMLR W T := by
  have hs : MeasurableSet T := MeasurableSpace.measurableSet_top
  unfold Weights.lawMLR
  rw [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  congr 1
  refine tsum_congr fun m => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hm : m ∈ T <;> simp [Set.indicator, hm, wMLR]

theorem wsum_mono {S T : Set (MLR ℓ r)} (h : S ⊆ T) : wsumMLR W S ≤ wsumMLR W T :=
  ENNReal.tsum_le_tsum fun m => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) m

/-- The weight of a left piece. -/
def wML (a : MLCls X ℓ h) : ℝ≥0∞ := W.c ^ a.1.1 * (weight W.ω a.1.2 : ℝ≥0∞)

/-- The weight of a right piece. -/
def wMR (b : MRCls X h r) : ℝ≥0∞ := W.c ^ b.1.1 * (weight W.ω b.1.2 : ℝ≥0∞)

/-- The set of glues of `E × F`. -/
def PhiImage (E : Set (MLCls X ℓ h)) (F : Set (MRCls X h r)) : Set (MLR ℓ r) :=
  (fun p : MLCls X ℓ h × MRCls X h r => PhiMap p.1 p.2) '' (E ×ˢ F)

/-- **Key identity.** `c ^ h * W(Phi(E × F)) = (∑_E c^{|a|} weight a) * (∑_F c^{|b|} weight b)`. -/
theorem pow_mul_wsum_PhiImage (E : Set (MLCls X ℓ h)) (F : Set (MRCls X h r)) :
    W.c ^ h * wsumMLR W (PhiImage E F) =
      (∑' a : MLCls X ℓ h, E.indicator (wML W) a) * ∑' b : MRCls X h r, F.indicator (wMR W) b := by
  set Φ : MLCls X ℓ h × MRCls X h r → MLR ℓ r := fun p => PhiMap p.1 p.2 with hΦ
  have hinj : Function.Injective Φ := PhiMap_injective
  have hsupp : Function.support ((PhiImage E F).indicator (wMLR W)) ⊆ Set.range Φ := by
    intro m hm
    by_contra hnot
    apply hm
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨p, -, rfl⟩
    exact hnot ⟨p, rfl⟩
  have h1 : wsumMLR W (PhiImage E F) =
      ∑' p : MLCls X ℓ h × MRCls X h r, (E ×ˢ F).indicator (fun p => wMLR W (Φ p)) p := by
    unfold wsumMLR
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun p => ?_
    have : Φ p ∈ PhiImage E F ↔ p ∈ E ×ˢ F := hinj.mem_set_image
    by_cases hp : p ∈ E ×ˢ F
    · rw [Set.indicator_of_mem (this.mpr hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (fun h' => hp (this.mp h')), Set.indicator_of_notMem hp]
  rw [h1, ← ENNReal.tsum_mul_left]
  have h2 : ∀ p : MLCls X ℓ h × MRCls X h r,
      W.c ^ h * (E ×ˢ F).indicator (fun p => wMLR W (Φ p)) p =
        E.indicator (wML W) p.1 * F.indicator (wMR W) p.2 := by
    intro p
    by_cases h1 : p.1 ∈ E <;> by_cases h2 : p.2 ∈ F
    · rw [Set.indicator_of_mem (show p ∈ E ×ˢ F from ⟨h1, h2⟩), Set.indicator_of_mem h1,
        Set.indicator_of_mem h2]
      exact weight_PhiMap W p.1 p.2
    · rw [Set.indicator_of_notMem (show p ∉ E ×ˢ F from fun h' => h2 h'.2),
        Set.indicator_of_notMem h2]
      simp
    · rw [Set.indicator_of_notMem (show p ∉ E ×ˢ F from fun h' => h1 h'.1),
        Set.indicator_of_notMem h1]
      simp
    · rw [Set.indicator_of_notMem (show p ∉ E ×ˢ F from fun h' => h1 h'.1),
        Set.indicator_of_notMem h1]
      simp
  simp_rw [h2]
  rw [tsum_prod (f := fun a b => E.indicator (wML W) a * F.indicator (wMR W) b)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

/-- The sets `S_h`, `S_h ∩ A'`, `S_h ∩ B'`, `S_h ∩ A' ∩ B'` are images of boxes. -/
theorem geodLen_inter_eq_PhiImage (A B : Set (Option MAll)) :
    {m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | leftPart? X m.2 ∈ A} ∩ {m | rightPart? X m.2 ∈ B} =
      PhiImage {a : MLCls X ℓ h | some a.toMAll ∈ A} {b : MRCls X h r | some b.toMAll ∈ B} := by
  ext m
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, PhiImage, Set.mem_image, Set.mem_prod]
  constructor
  · rintro ⟨⟨hg, hl⟩, hr⟩
    obtain ⟨a, b, rfl⟩ := exists_PhiMap m hg
    refine ⟨(a, b), ⟨?_, ?_⟩, rfl⟩
    · simpa [leftPart?_PhiMap] using hl
    · simpa [rightPart?_PhiMap] using hr
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨geodLen?_PhiMap a b, ?_⟩, ?_⟩
    · simpa [leftPart?_PhiMap] using ha
    · simpa [rightPart?_PhiMap] using hb

theorem geodLen_eq_PhiImage :
    {m : MLR ℓ r | geodLen? X m.2 = some h} = PhiImage (Set.univ : Set (MLCls X ℓ h))
      (Set.univ : Set (MRCls X h r)) := by
  ext m
  simp only [Set.mem_setOf_eq, PhiImage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and]
  constructor
  · intro hg
    obtain ⟨a, b, rfl⟩ := exists_PhiMap m hg
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact geodLen?_PhiMap a b

theorem geodLen_inter_left_eq (A : Set (Option MAll)) :
    {m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | leftPart? X m.2 ∈ A} =
      PhiImage {a : MLCls X ℓ h | some a.toMAll ∈ A} (Set.univ : Set (MRCls X h r)) := by
  ext m
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, PhiImage, Set.mem_image, Set.mem_prod,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨hg, hl⟩
    obtain ⟨a, b, rfl⟩ := exists_PhiMap m hg
    exact ⟨(a, b), by simpa [leftPart?_PhiMap] using hl, rfl⟩
  · rintro ⟨⟨a, b⟩, ha, rfl⟩
    exact ⟨geodLen?_PhiMap a b, by simpa [leftPart?_PhiMap] using ha⟩

theorem geodLen_inter_right_eq (B : Set (Option MAll)) :
    {m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | rightPart? X m.2 ∈ B} =
      PhiImage (Set.univ : Set (MLCls X ℓ h)) {b : MRCls X h r | some b.toMAll ∈ B} := by
  ext m
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, PhiImage, Set.mem_image, Set.mem_prod,
    Set.mem_univ, true_and]
  constructor
  · rintro ⟨hg, hr⟩
    obtain ⟨a, b, rfl⟩ := exists_PhiMap m hg
    exact ⟨(a, b), by simpa [rightPart?_PhiMap] using hr, rfl⟩
  · rintro ⟨⟨a, b⟩, hb, rfl⟩
    exact ⟨geodLen?_PhiMap a b, by simpa [rightPart?_PhiMap] using hb⟩

/-- **The key lemma** (§3.9 of the design). -/
theorem key_lemma (A B : Set (Option MAll)) :
    wsumMLR W {m : MLR ℓ r | geodLen? X m.2 = some h} *
        wsumMLR W ({m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | leftPart? X m.2 ∈ A} ∩
          {m | rightPart? X m.2 ∈ B}) =
      wsumMLR W ({m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | leftPart? X m.2 ∈ A}) *
        wsumMLR W ({m : MLR ℓ r | geodLen? X m.2 = some h} ∩ {m | rightPart? X m.2 ∈ B}) := by
  rw [geodLen_inter_eq_PhiImage, geodLen_inter_left_eq, geodLen_inter_right_eq,
    geodLen_eq_PhiImage]
  set EA : Set (MLCls X ℓ h) := {a | some a.toMAll ∈ A}
  set FB : Set (MRCls X h r) := {b | some b.toMAll ∈ B}
  have h0 : W.c ^ h ≠ 0 := pow_ne_zero _ (BipolarBusemann.Internal.Walk.c_pos W).ne'
  have hT : W.c ^ h ≠ ⊤ := ENNReal.pow_ne_top (BipolarBusemann.Internal.Walk.c_ne_top W)
  have h2 : W.c ^ h * W.c ^ h ≠ 0 := mul_ne_zero h0 h0
  have h2T : W.c ^ h * W.c ^ h ≠ ⊤ := ENNReal.mul_ne_top hT hT
  refine (ENNReal.mul_right_inj h2 h2T).mp ?_
  have e1 := pow_mul_wsum_PhiImage W (Set.univ : Set (MLCls X ℓ h)) (Set.univ : Set (MRCls X h r))
  have e2 := pow_mul_wsum_PhiImage W EA FB
  have e3 := pow_mul_wsum_PhiImage W EA (Set.univ : Set (MRCls X h r))
  have e4 := pow_mul_wsum_PhiImage W (Set.univ : Set (MLCls X ℓ h)) FB
  calc W.c ^ h * W.c ^ h * (wsumMLR W (PhiImage Set.univ Set.univ) * wsumMLR W (PhiImage EA FB))
      = (W.c ^ h * wsumMLR W (PhiImage Set.univ Set.univ)) * (W.c ^ h * wsumMLR W (PhiImage EA FB)) := by
        ring
    _ = ((∑' a : MLCls X ℓ h, (Set.univ : Set (MLCls X ℓ h)).indicator (wML W) a) *
          ∑' b : MRCls X h r, (Set.univ : Set (MRCls X h r)).indicator (wMR W) b) *
        ((∑' a : MLCls X ℓ h, EA.indicator (wML W) a) * ∑' b : MRCls X h r, FB.indicator (wMR W) b) := by
        rw [e1, e2]
    _ = ((∑' a : MLCls X ℓ h, EA.indicator (wML W) a) *
          ∑' b : MRCls X h r, (Set.univ : Set (MRCls X h r)).indicator (wMR W) b) *
        ((∑' a : MLCls X ℓ h, (Set.univ : Set (MLCls X ℓ h)).indicator (wML W) a) *
          ∑' b : MRCls X h r, FB.indicator (wMR W) b) := by ring
    _ = (W.c ^ h * wsumMLR W (PhiImage EA Set.univ)) * (W.c ^ h * wsumMLR W (PhiImage Set.univ FB)) := by
        rw [e3, e4]
    _ = W.c ^ h * W.c ^ h * (wsumMLR W (PhiImage EA Set.univ) * wsumMLR W (PhiImage Set.univ FB)) := by
        ring

end CutGlue

end BipolarBusemann

end
