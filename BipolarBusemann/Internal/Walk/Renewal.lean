/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal
public import BipolarBusemann.Infrastructure.Walk.Fluct.LadderLaw
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Infinite.descTime
public import BipolarBusemann.Frozen.Infinite.ladderT
public import BipolarBusemann.Frozen.Infinite.ladderH
public import BipolarBusemann.Frozen.Infinite.Weights_U

/-!
# Identification of the frozen renewal function `W.U` with the generic `renewalU`

For `ζ : ℕ → Step` put `Φ ζ = (Lstep ∘ ζ) : ℕ → ℤ`.  Then `ZwalkN ζ j .1 = walkSum j (Φ ζ)`, the
frozen ladder times `ladderT ζ k` agree with the generic `ladderTime k (Φ ζ)` (pointwise), the law
`W.lawN` pushes forward to `iidLaw (W.nu.map Lstep)`, and consequently
`W.U n = ENNReal.ofReal (renewalU (W.nu.map Lstep) n)` for `n : ℕ` (`U_natCast`), and
`W.U x = ENNReal.ofReal (renewalU (W.nu.map Lstep) ⌊x⌋₊)` for `x : ℝ≥0` (`U_eq_renewalU`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace BipolarBusemann.Internal.Walk

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- The first-coordinate sequence `Φ ζ = (Lstep (ζ i))_i`. -/
def phiL (ζ : ℕ → Step) : ℕ → ℤ := fun i => Lstep (ζ i)

theorem measurable_phiL : Measurable phiL :=
  measurable_pi_iff.2 fun i => (measurable_of_countable Lstep).comp (measurable_pi_apply i)

theorem walkSum_phiL (ζ : ℕ → Step) (j : ℕ) : walkSum j (phiL ζ) = (ZwalkN ζ j).1 := by
  simp [walkSum, phiL, ZwalkN, Lstep, Prod.fst_sum]

theorem map_lawN (W : Weights) : W.lawN.map phiL = iidLaw (W.nu.map Lstep) := by
  unfold Weights.lawN
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => Lstep)
    (fun _ => measurable_of_countable Lstep)

/-! ### Frozen versus generic ladder times -/

theorem descTime_spec {ζ : ℕ → Step} {n m : ℕ} (h : descTime ζ n = some m) :
    n < m ∧ (ZwalkN ζ m).1 < (ZwalkN ζ n).1 ∧
      ∀ j, n < j → j < m → (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1 := by
  classical
  unfold descTime at h
  split_ifs at h with hex
  · have hm : Nat.find hex = m := Option.some.inj h
    subst hm
    refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjm => ?_⟩
    by_contra hc
    exact Nat.find_min hex hjm ⟨hj, not_le.1 hc⟩

theorem descTime_eq_of_spec {ζ : ℕ → Step} {n m : ℕ} (h1 : n < m)
    (h2 : (ZwalkN ζ m).1 < (ZwalkN ζ n).1)
    (h3 : ∀ j, n < j → j < m → (ZwalkN ζ n).1 ≤ (ZwalkN ζ j).1) : descTime ζ n = some m := by
  classical
  have hex : ∃ j, n < j ∧ (ZwalkN ζ j).1 < (ZwalkN ζ n).1 := ⟨m, h1, h2⟩
  unfold descTime
  rw [dif_pos hex]
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨⟨h1, h2⟩, fun j hj hc => ?_⟩
  exact absurd (h3 j hc.1 hj) (not_le.2 hc.2)

theorem eq_of_spec {a : ℕ → ℤ} {n m m' : ℕ} (h1 : n < m) (h2 : a m < a n)
    (h3 : ∀ j, n < j → j < m → a n ≤ a j) (h1' : n < m') (h2' : a m' < a n)
    (h3' : ∀ j, n < j → j < m' → a n ≤ a j) : m = m' := by
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd (h3' m h1 h) (not_le.2 h2)
  · exact h
  · exact absurd (h3 m' h1' h) (not_le.2 h2')

theorem ladderTime_succ_ne_top {k n' m : ℕ} {ω : ℕ → ℤ} (hk : ladderTime k ω = n') (h1 : n' < m)
    (h2 : walkSum m ω < walkSum n' ω) : ladderTime (k + 1) ω ≠ ⊤ := by
  have hneg : negTime (shiftN n' ω) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top (m - n')) ?_
    refine negTime_le_of_walkSum_lt ?_
    have := walkSum_add_shift n' (m - n') ω
    rw [show n' + (m - n') = m by omega] at this
    omega
  have e := ladderTime_add_of_eq hk 1
  rw [ladderTime_one] at e
  rw [e]
  intro h
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hneg
  rw [← ha] at h
  simp at h

theorem ladderT_iff_ladderTime (ζ : ℕ → Step) (k n : ℕ) :
    ladderT ζ k = some n ↔ ladderTime k (phiL ζ) = (n : ℕ∞) := by
  induction k generalizing n with
  | zero =>
    simp only [ladderT, ladderTime_zero, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro h; exact_mod_cast h
  | succ k ih =>
    constructor
    · intro h
      simp only [ladderT, Option.bind_eq_some_iff] at h
      obtain ⟨n', hn', hd⟩ := h
      have hk := (ih n').1 hn'
      obtain ⟨d1, d2, d3⟩ := descTime_spec hd
      simp only [← walkSum_phiL ζ] at d2 d3
      have hne := ladderTime_succ_ne_top hk d1 d2
      obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.1 hne
      obtain ⟨e1, e2, e3⟩ := ladderTime_succ_spec hk hm'.symm
      have := eq_of_spec (a := fun j => walkSum j (phiL ζ)) d1 d2 d3 e1 e2 e3
      rw [← hm', this]
    · intro hm
      have hne : ladderTime k (phiL ζ) ≠ ⊤ :=
        ladderTime_ne_top_of_succ (by rw [hm]; exact ENat.natCast_ne_top n)
      obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.1 hne
      have hk := hn'.symm
      obtain ⟨e1, e2, e3⟩ := ladderTime_succ_spec hk hm
      simp only [walkSum_phiL ζ] at e2 e3
      have hd := descTime_eq_of_spec e1 e2 e3
      simp [ladderT, (ih n').2 hk, hd]

/-! ### The renewal function -/

/-- The generic event `{T_k < ∞, H_k ≤ n}` (as a subset of `ℕ → ℤ`). -/
def genEvent (k n : ℕ) : Set (ℕ → ℤ) := {ω | ladderTime k ω ≠ ⊤ ∧ ladderHeight k ω ≤ n}

theorem measurableSet_genEvent (k n : ℕ) : MeasurableSet (genEvent k n) :=
  ((isCoordStoppingTime_ladderTime k).measurableSet_top.compl).inter
    (measurableSet_le (measurable_ladderHeight k) measurable_const)

theorem ladderH_some_iff (ζ : ℕ → Step) (k : ℕ) (h : ℤ) :
    ladderH ζ k = some h ↔
      ladderTime k (phiL ζ) ≠ ⊤ ∧ ladderHeight k (phiL ζ) = h := by
  unfold ladderH
  constructor
  · intro hh
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 hh
    have h1 := (ladderT_iff_ladderTime ζ k t).1 ht
    refine ⟨by rw [h1]; exact ENat.natCast_ne_top t, ?_⟩
    unfold ladderHeight
    rw [h1, ENat.toNat_natCast, walkSum_phiL]
    exact e
  · rintro ⟨hne, he⟩
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hne
    have h1 : ladderT ζ k = some t := (ladderT_iff_ladderTime ζ k t).2 ht.symm
    rw [h1, Option.map_some]
    congr 1
    unfold ladderHeight at he
    rw [← ht, ENat.toNat_natCast, walkSum_phiL] at he
    exact he

theorem frozenEvent_eq (k n : ℕ) :
    {ζ : ℕ → Step | ∃ h : ℤ, ladderH ζ k = some h ∧ (h : ℝ) ≤ (((n : ℝ≥0)) : ℝ)} =
      phiL ⁻¹' genEvent k n := by
  ext ζ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, genEvent, NNReal.coe_natCast]
  constructor
  · rintro ⟨h, hh, hle⟩
    obtain ⟨hne, he⟩ := (ladderH_some_iff ζ k h).1 hh
    exact ⟨hne, by rw [he]; exact_mod_cast hle⟩
  · rintro ⟨hne, hle⟩
    exact ⟨_, (ladderH_some_iff ζ k _).2 ⟨hne, rfl⟩, by exact_mod_cast hle⟩

theorem lawN_frozenEvent (W : Weights) (k n : ℕ) :
    W.lawN {ζ : ℕ → Step | ∃ h : ℤ, ladderH ζ k = some h ∧ (h : ℝ) ≤ (((n : ℝ≥0)) : ℝ)} =
      iidLaw (W.nu.map Lstep) {ω | ladderHeight k ω ≤ n} := by
  rw [frozenEvent_eq, ← Measure.map_apply measurable_phiL (measurableSet_genEvent k n),
    map_lawN]
  refine measure_congr ?_
  filter_upwards [ae_ladderTime_ne_top (p := W.nu.map Lstep) k] with ω h
  exact propext ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

/-- **U identification (natural arguments).** The frozen renewal function agrees with the generic
`renewalU` of the law of `Lstep`. -/
theorem U_natCast (W : Weights) (n : ℕ) :
    W.U (n : ℝ≥0) = ENNReal.ofReal (renewalU (W.nu.map Lstep) n) := by
  unfold Weights.U renewalU
  simp_rw [lawN_frozenEvent]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg)
    (summable_real_ladderHeight_le n)]
  refine tsum_congr fun k => ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **U identification (general arguments)**: `U(x) = renewalU ⌊x⌋`. -/
theorem U_eq_renewalU (W : Weights) (x : ℝ≥0) :
    W.U x = ENNReal.ofReal (renewalU (W.nu.map Lstep) ⌊x⌋₊) := by
  rw [← U_natCast]
  unfold Weights.U
  refine tsum_congr fun k => ?_
  congr 1
  ext ζ
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hx : ((⌊x⌋₊ : ℝ≥0) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.floor_le x.2
  have hx' : (x : ℝ) < (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one x
  rw [NNReal.coe_natCast]
  constructor
  · intro hle
    have : (h : ℝ) < (⌊x⌋₊ : ℝ) + 1 := lt_of_le_of_lt hle hx'
    have : h < (⌊x⌋₊ : ℤ) + 1 := by exact_mod_cast this
    have : h ≤ (⌊x⌋₊ : ℤ) := by omega
    exact_mod_cast this
  · intro hle
    exact (by exact_mod_cast hle : (h : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans hx

end BipolarBusemann.Internal.Walk
