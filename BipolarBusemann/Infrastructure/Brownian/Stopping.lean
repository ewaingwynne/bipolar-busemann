module

public import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Compact

/-!
Vendored from the author's directed-distance-ust project (`DirectedUST/Infrastructure/Brownian/Stopping.lean`,
commit 49cf5c9); only the namespace and module paths were changed (see PROVENANCE.md).

# Hitting times and dyadic approximation of stopping times

For a real process `B : ℝ≥0 → Ω → ℝ` with continuous paths this file proves that the first time
`t ≥ s` with `B t ≤ a` (`hitLE`) is a stopping time of the natural filtration, and more generally
that the hitting time `hitLEFrom B a σ` started at a stopping time `σ` is a stopping time (so that
`τ₀ = 0`, `τₖ = hitLEFrom B a (τₖ₋₁ + r²)` are stopping times).  It also contains the dyadic upper
approximation `dyadicApprox τ m = ⌈2^m τ⌉ / 2^m` of a stopping time (a stopping time with countably
many values, decreasing to `τ`) and the inclusion `F_τ ≤ F_{τ_m}`.

## Main statements

* `hitLE`, `hitLEFrom`;
* `hitLE_le_coe_iff`: `hitLE B a s ω ≤ t ↔ ∃ u, s ≤ u ∧ u ≤ t ∧ B u ω ≤ a` for continuous paths;
* `isStoppingTime_hitLE`, `isStoppingTime_hitLEFrom`, `isStoppingTime_add_const`;
* `dyadicApprox`, `isStoppingTime_dyadicApprox`, `measurableSpace_le_dyadicApprox`.
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*}

/-- First time `t ≥ s` with `B t ≤ a` (`⊤` if there is none). -/
noncomputable def hitLE (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (s : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ s ≤ u ∧ B u ω ≤ a}

/-- First time `t ≥ σ ω` with `B t ≤ a`, where the start time `σ ω ∈ WithTop ℝ≥0` may depend on `ω`
(`⊤` if there is none, in particular if `σ ω = ⊤`).  To start at `τ + r` use `fun ω => τ ω + r`. -/
noncomputable def hitLEFrom (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ σ ω ≤ u ∧ B u ω ≤ a}

section Hit

variable {B : ℝ≥0 → Ω → ℝ} {a : ℝ}

lemma hitLEFrom_of_top {σ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω = ⊤) :
    hitLEFrom B a σ ω = ⊤ := by
  unfold hitLEFrom
  have : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ σ ω ≤ u ∧ B u ω ≤ a} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨u, -, hu, -⟩
    rw [h] at hu
    exact WithTop.coe_ne_top (top_le_iff.1 hu)
  rw [this, sInf_empty]

lemma hitLEFrom_of_coe {σ : Ω → WithTop ℝ≥0} {ω : Ω} {x : ℝ≥0} (h : σ ω = x) :
    hitLEFrom B a σ ω = hitLE B a x ω := by
  simp only [hitLEFrom, hitLE, h, WithTop.coe_le_coe]

lemma le_hitLEFrom (σ : Ω → WithTop ℝ≥0) (ω : Ω) : σ ω ≤ hitLEFrom B a σ ω := by
  apply le_sInf
  rintro _ ⟨u, rfl, hu, -⟩
  exact hu

lemma hitLE_le_coe {s u : ℝ≥0} {ω : Ω} (h1 : s ≤ u) (h2 : B u ω ≤ a) :
    hitLE B a s ω ≤ u :=
  sInf_le ⟨u, rfl, h1, h2⟩

/-- For continuous paths, `hitLE B a s ω ≤ t` iff the path is `≤ a` at some time in `[s, t]`. -/
lemma hitLE_le_coe_iff {ω : Ω} (hc : Continuous (B · ω)) (s t : ℝ≥0) :
    hitLE B a s ω ≤ t ↔ ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧ B u ω ≤ a := by
  constructor
  · intro h
    set S : Set ℝ≥0 := {u | s ≤ u ∧ B u ω ≤ a} with hS
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h2 : hitLE B a s ω = ⊤ := by
        unfold hitLE
        have : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ s ≤ u ∧ B u ω ≤ a} = ∅ := by
          ext t
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨u, -, hu1, hu2⟩
          have : u ∈ S := ⟨hu1, hu2⟩
          rw [hne] at this
          exact this
        rw [this, sInf_empty]
      rw [h2] at h
      exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    have hcl : IsClosed S := isClosed_Ici.inter (isClosed_le hc continuous_const)
    have hmem : sInf S ∈ S := hcl.csInf_mem hSne (OrderBot.bddBelow _)
    have h3 : hitLE B a s ω = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
      apply le_antisymm
      · exact sInf_le ⟨_, rfl, hmem.1, hmem.2⟩
      · apply le_sInf
        rintro _ ⟨u, rfl, hu1, hu2⟩
        exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) ⟨hu1, hu2⟩)
    rw [h3] at h
    exact ⟨_, hmem.1, WithTop.coe_le_coe.1 h, hmem.2⟩
  · rintro ⟨u, h1, h2, h3⟩
    exact (hitLE_le_coe h1 h3).trans (WithTop.coe_le_coe.2 h2)

/-- When `hitLE` is finite the infimum is attained. -/
lemma hitLE_spec {ω : Ω} (hc : Continuous (B · ω)) {s u : ℝ≥0} (h : hitLE B a s ω = u) :
    s ≤ u ∧ B u ω ≤ a := by
  obtain ⟨v, h1, h2, h3⟩ := (hitLE_le_coe_iff hc s u).1 h.le
  have h4 : (u : WithTop ℝ≥0) ≤ v := h ▸ hitLE_le_coe h1 h3
  have : v = u := le_antisymm h2 (WithTop.coe_le_coe.1 h4)
  subst this
  exact ⟨h1, h3⟩

/-- Same as `hitLE_spec`, for a random start time. -/
lemma hitLEFrom_spec {σ : Ω → WithTop ℝ≥0} {ω : Ω} (hc : Continuous (B · ω)) {u : ℝ≥0}
    (h : hitLEFrom B a σ ω = u) : σ ω ≤ u ∧ B u ω ≤ a := by
  cases hσ : σ ω using WithTop.recTopCoe with
  | top =>
    rw [hitLEFrom_of_top hσ] at h
    exact absurd h WithTop.top_ne_coe
  | coe x =>
    rw [hitLEFrom_of_coe hσ] at h
    obtain ⟨h1, h2⟩ := hitLE_spec hc h
    exact ⟨WithTop.coe_le_coe.2 h1, h2⟩

/-- A countable-dense-set reformulation of the existence of a time in `[x, t]` with `f ≤ a`. -/
lemma exists_le_iff_forall_dense {f : ℝ≥0 → ℝ} (hf : Continuous f) (a : ℝ) (x t : ℝ≥0)
    {D0 : Set ℝ≥0} (hd : Dense D0) :
    (∃ u : ℝ≥0, x ≤ u ∧ u ≤ t ∧ f u ≤ a) ↔
      ∀ k : ℕ, ∃ q ∈ insert t (D0 ∩ Iic t), x ≤ q ∧ f q < a + 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨u, hxu, hut, hu⟩ k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases hut.eq_or_lt with rfl | hlt
    · exact ⟨u, mem_insert _ _, hxu, by linarith⟩
    · set O : Set ℝ≥0 := {y | f y < a + 1 / ((k : ℝ) + 1)} ∩ Iio t with hO
      have hOo : IsOpen O := (isOpen_lt hf continuous_const).inter isOpen_Iio
      have huO : u ∈ O := ⟨by simp only [mem_ofPred_eq]; linarith, hlt⟩
      have hev : ∀ᶠ y in 𝓝[>] u, y ∈ O := nhdsWithin_le_nhds (hOo.mem_nhds huO)
      obtain ⟨y, hyO, hyu⟩ := (hev.and self_mem_nhdsWithin).exists
      have hV : IsOpen (O ∩ Ioi u) := hOo.inter isOpen_Ioi
      obtain ⟨q, hqD, hqO, hqu⟩ := hd.exists_mem_open hV ⟨y, hyO, hyu⟩
      exact ⟨q, mem_insert_of_mem _ ⟨hqD, le_of_lt hqO.2⟩, le_trans hxu (le_of_lt hqu), hqO.1⟩
  · intro h
    obtain ⟨q0, hq0, hxq0, -⟩ := h 0
    have hq0t : q0 ≤ t := by
      rcases hq0 with rfl | ⟨-, h'⟩
      · exact le_rfl
      · exact h'
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc x t) ⟨q0, hxq0, hq0t⟩
      hf.continuousOn
    refine ⟨u0, hu0.1, hu0.2, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    obtain ⟨q, hq, hxq, hfq⟩ := h k
    have hqt : q ≤ t := by
      rcases hq with rfl | ⟨-, h'⟩
      · exact le_rfl
      · exact h'
    have := hmin (show q ∈ Icc x t from ⟨hxq, hqt⟩)
    simp only [mem_ofPred_eq] at this
    linarith

end Hit

section Stopping

variable [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {a : ℝ}

/-- The hitting time of `(-∞, a]` after a stopping time `σ` is a stopping time of the natural
filtration of a process with continuous paths. -/
theorem isStoppingTime_hitLEFrom (hB : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (a : ℝ) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.natural B hB) σ) :
    IsStoppingTime (Filtration.natural B hB) (hitLEFrom B a σ) := by
  intro t
  obtain ⟨D0, hD0c, hD0d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hDc : (insert t (D0 ∩ Iic t)).Countable := (hD0c.mono inter_subset_left).insert t
  have key : {ω | hitLEFrom B a σ ω ≤ t} = ⋂ k : ℕ, ⋃ q ∈ insert t (D0 ∩ Iic t),
      ({ω | σ ω ≤ q} ∩ {ω | B q ω < a + 1 / ((k : ℝ) + 1)}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, exists_prop]
    cases hσω : σ ω using WithTop.recTopCoe with
    | top =>
      rw [hitLEFrom_of_top hσω]
      constructor
      · intro h
        exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
      · intro h
        obtain ⟨q, -, hq, -⟩ := h 0
        exact absurd (top_le_iff.1 hq) WithTop.coe_ne_top
    | coe x =>
      rw [hitLEFrom_of_coe hσω, hitLE_le_coe_iff (hc ω),
        exists_le_iff_forall_dense (hc ω) a x t hD0d]
      refine forall_congr' fun k => exists_congr fun q => ?_
      rw [WithTop.coe_le_coe]
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hDc fun q hq => ?_
  have hqt : q ≤ t := by
    rcases hq with rfl | ⟨-, h'⟩
    · exact le_rfl
    · exact h'
  refine ((Filtration.mono _ hqt) _ (hσ q)).inter ((Filtration.mono _ hqt) _ ?_)
  exact (Filtration.stronglyAdapted_natural hB q).measurable measurableSet_Iio

/-- Adding a constant to a stopping time of a filtration indexed by `ℝ≥0` gives a stopping time. -/
theorem isStoppingTime_add_const {f : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime f σ) (r : ℝ≥0) : IsStoppingTime f fun ω => σ ω + r := by
  intro t
  by_cases hrt : r ≤ t
  · have h_eq : {ω | σ ω + r ≤ t} = {ω | σ ω ≤ ((t - r : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq]
      cases hσω : σ ω using WithTop.recTopCoe with
      | top =>
        rw [WithTop.top_add]
        constructor <;> intro h <;> exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
      | coe x =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact (le_tsub_iff_right hrt).symm
    rw [h_eq]
    exact f.mono tsub_le_self _ (hσ (t - r))
  · have h_eq : {ω | σ ω + r ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      cases hσω : σ ω using WithTop.recTopCoe with
      | top =>
        rw [hσω, WithTop.top_add] at h
        exact WithTop.coe_ne_top (top_le_iff.1 h)
      | coe x =>
        rw [hσω, ← WithTop.coe_add, WithTop.coe_le_coe] at h
        exact hrt (le_trans le_add_self h)
    rw [h_eq]
    exact @MeasurableSet.empty _ (f t)

end Stopping

section Dyadic

/-- The dyadic grid point `k / 2 ^ m`. -/
noncomputable def dyadicPt (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ m

/-- The smallest dyadic number of level `m` that is `≥ x`: `⌈2 ^ m x⌉ / 2 ^ m`. -/
noncomputable def dyadicUp (m : ℕ) (x : ℝ≥0) : ℝ≥0 := dyadicPt m ⌈(2 : ℝ≥0) ^ m * x⌉₊

lemma dyadicPt_injective (m : ℕ) : Function.Injective (dyadicPt m) := by
  intro j k h
  unfold dyadicPt at h
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_left_inj' h2.ne'] at h
  exact_mod_cast h

lemma le_dyadicUp (m : ℕ) (x : ℝ≥0) : x ≤ dyadicUp m x := by
  unfold dyadicUp dyadicPt
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma dyadicUp_le_iff (m : ℕ) (x t : ℝ≥0) :
    dyadicUp m x ≤ t ↔ x ≤ dyadicPt m ⌊(2 : ℝ≥0) ^ m * t⌋₊ := by
  unfold dyadicUp dyadicPt
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2, le_div_iff₀ h2, mul_comm t, mul_comm x,
    ← Nat.le_floor_iff (by positivity), Nat.ceil_le]

lemma dyadicPt_floor_le (m : ℕ) (t : ℝ≥0) : dyadicPt m ⌊(2 : ℝ≥0) ^ m * t⌋₊ ≤ t := by
  have := (dyadicUp_le_iff m (dyadicPt m ⌊(2 : ℝ≥0) ^ m * t⌋₊) t).2 le_rfl
  exact (le_dyadicUp _ _).trans this

lemma dyadicUp_le_add (m : ℕ) (x : ℝ≥0) : dyadicUp m x ≤ x + (2⁻¹) ^ m := by
  unfold dyadicUp dyadicPt
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2]
  have h3 : (⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℝ≥0) ≤ 2 ^ m * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc (⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℝ≥0) ≤ 2 ^ m * x + 1 := h3
    _ = (x + 2⁻¹ ^ m) * 2 ^ m := by
      rw [add_mul, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0), one_pow, mul_comm]

lemma tendsto_dyadicUp (x : ℝ≥0) : Tendsto (fun m : ℕ => dyadicUp m x) atTop (𝓝 x) := by
  have h1 : Tendsto (fun m : ℕ => x + (2⁻¹ : ℝ≥0) ^ m) atTop (𝓝 x) := by
    have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2⁻¹ : ℝ≥0) < 1 by norm_num)).const_add x
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun m => le_dyadicUp m x) (fun m => dyadicUp_le_add m x)

/-- The dyadic upper approximation `⌈2 ^ m τ⌉ / 2 ^ m` of a `WithTop ℝ≥0`-valued function
(`⊤` stays `⊤`). -/
noncomputable def dyadicApprox (τ : Ω → WithTop ℝ≥0) (m : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  (τ ω).map (dyadicUp m)

lemma le_dyadicApprox (τ : Ω → WithTop ℝ≥0) (m : ℕ) (ω : Ω) : τ ω ≤ dyadicApprox τ m ω := by
  cases h : τ ω using WithTop.recTopCoe with
  | top => simp [dyadicApprox, h]
  | coe x =>
    simp only [dyadicApprox, h, WithTop.map_coe]
    exact WithTop.coe_le_coe.2 (le_dyadicUp m x)

lemma dyadicApprox_of_top {τ : Ω → WithTop ℝ≥0} {m : ℕ} {ω : Ω} (h : τ ω = ⊤) :
    dyadicApprox τ m ω = ⊤ := by
  simp [dyadicApprox, h]

lemma dyadicApprox_of_coe {τ : Ω → WithTop ℝ≥0} {m : ℕ} {ω : Ω} {x : ℝ≥0} (h : τ ω = x) :
    dyadicApprox τ m ω = (dyadicUp m x : ℝ≥0) := by
  simp only [dyadicApprox, h]
  rfl

lemma dyadicApprox_le_coe_iff (τ : Ω → WithTop ℝ≥0) (m : ℕ) (ω : Ω) (t : ℝ≥0) :
    dyadicApprox τ m ω ≤ t ↔ τ ω ≤ (dyadicPt m ⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℝ≥0) := by
  cases h : τ ω using WithTop.recTopCoe with
  | top =>
    rw [dyadicApprox_of_top h]
    constructor <;> intro h' <;> exact absurd (top_le_iff.1 h') WithTop.coe_ne_top
  | coe x =>
    rw [dyadicApprox_of_coe h, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact dyadicUp_le_iff m x t

/-- The dyadic approximations of a stopping time (for a filtration indexed by `ℝ≥0`) are stopping
times, taking values in the countable set `{k / 2 ^ m} ∪ {⊤}`. -/
theorem isStoppingTime_dyadicApprox [MeasurableSpace Ω] {f : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime f τ) (m : ℕ) :
    IsStoppingTime f (dyadicApprox τ m) := by
  intro t
  have : {ω | dyadicApprox τ m ω ≤ t} = {ω | τ ω ≤ (dyadicPt m ⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℝ≥0)} := by
    ext ω
    exact dyadicApprox_le_coe_iff τ m ω t
  rw [this]
  exact f.mono (dyadicPt_floor_le m t) _ (hτ _)

/-- `F_τ ≤ F_{τ_m}` for the dyadic approximation (since `τ ≤ τ_m`). -/
theorem measurableSpace_le_dyadicApprox [MeasurableSpace Ω]
    {f : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime f τ)
    (m : ℕ) :
    hτ.measurableSpace ≤ (isStoppingTime_dyadicApprox hτ m).measurableSpace :=
  hτ.measurableSpace_mono (isStoppingTime_dyadicApprox hτ m) (le_dyadicApprox τ m)

end Dyadic

end

end BipolarBusemann.Infrastructure.Brownian
