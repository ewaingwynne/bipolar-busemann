module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ZhatLawRec
public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov

/-!
# The law of `Ẑ` (packet B4): `N^R_1` as a coordinate stopping time

`ZlNR1Pred ζ n` says `n = N^R_1`, written with the first descent time `t = N^L_0` of `L` and the first hitting time of
`R(t - 1) - 1` after `t`; it only reads `ζ|[0,n)`.  `zl_tauR1` is the resulting `ℕ∞`-valued coordinate stopping time
(`zl_isCoordStoppingTime_tauR1`), equal to `NRk ζ 1` on good sequences (`zl_tauR1_of_good`).  Also: the set of good
sequences is measurable and of full measure (`zl_ae_goodSeq`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory

theorem ZlZwalkN_congr {n : ℕ} {ζ ζ' : ℕ → Step} (h : ∀ i < n, ζ i = ζ' i) {j : ℕ} (hj : j ≤ n) :
    ZwalkN ζ j = ZwalkN ζ' j :=
  Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.1 hi; omega)]

theorem zl_depsBelow_Lw1_le (n : ℕ) (c : ℤ) : DepsBelow n {ζ : ℕ → Step | Lw1 ζ n ≤ c} := by
  intro ζ ζ' h
  simp only [Set.mem_ofPred_eq, Lw1, ZlZwalkN_congr h le_rfl]

theorem zl_depsBelow_Rw2_le (n : ℕ) (c : ℤ) : DepsBelow n {ζ : ℕ → Step | Rw2 ζ n ≤ c} := by
  intro ζ ζ' h
  simp only [Set.mem_ofPred_eq, Rw2, ZlZwalkN_congr h le_rfl]

theorem zl_measurableSet_goodSeq : MeasurableSet {ζ : ℕ → Step | ZlGoodSeq ζ} := by
  haveI : Nonempty Step := ⟨Step.east⟩
  have : {ζ : ℕ → Step | ZlGoodSeq ζ} =
      (⋂ c : ℤ, ⋃ n : ℕ, {ζ | Lw1 ζ n ≤ c}) ∩ (⋂ c : ℤ, ⋃ n : ℕ, {ζ | Rw2 ζ n ≤ c}) := by
    ext ζ; simp [ZlGoodSeq]
  rw [this]
  exact (MeasurableSet.iInter fun c => MeasurableSet.iUnion fun n => (zl_depsBelow_Lw1_le n c).measurableSet).inter
    (MeasurableSet.iInter fun c => MeasurableSet.iUnion fun n => (zl_depsBelow_Rw2_le n c).measurableSet)

theorem zl_ae_goodSeq (W : Weights) : ∀ᵐ ζ ∂W.lawN, ZlGoodSeq ζ := by
  have h := measurePreserving_compInj W (fun i : ℕ => (i : ℤ) + 1) injective_fwd
  have hae : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (fun i : ℕ => ξ ((i : ℤ) + 1)) := by
    filter_upwards [ae_oscZ W] with ξ hO
    have : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hO, hR_of_oscZ hO⟩
    have e : shiftSeq ξ 0 = fun i : ℕ => ξ ((i : ℤ) + 1) := by funext i; simp [shiftSeq]
    rwa [e] at this
  rw [← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable zl_measurableSet_goodSeq).2 hae

theorem zl_descTime_nlOf {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (t : ℕ) :
    descTime ζ t = some (nlOf ζ t) := by
  obtain ⟨j, hj, -⟩ := descTime_spec ζ t (descTime_exists hL t)
  unfold nlOf
  rw [hj]; rfl

/-- `n = N^R_1`, as a property of the prefix `ζ|[0,n)`. -/
def ZlNR1Pred (ζ : ℕ → Step) (n : ℕ) : Prop :=
  ∃ t, descTime ζ 0 = some t ∧ t < n ∧ Rw2 ζ n = Rw2 ζ (t - 1) - 1 ∧
    ∀ m, t + 1 ≤ m → m < n → Rw2 ζ m ≠ Rw2 ζ (t - 1) - 1

theorem zl_descTime_congr {ζ ζ' : ℕ → Step} {n t : ℕ} (h : ∀ i < n, ζ i = ζ' i)
    (ht : descTime ζ 0 = some t) (htn : t ≤ n) : descTime ζ' 0 = some t := by
  have hZ := fun j (hj : j ≤ n) => ZlZwalkN_congr h hj
  obtain ⟨d1, d2, d3⟩ := BipolarBusemann.Internal.Walk.descTime_spec ht
  refine BipolarBusemann.Internal.Walk.descTime_eq_of_spec d1 ?_ fun j hj1 hj2 => ?_
  · rw [← hZ t (by omega), ← hZ 0 (by omega)]; exact d2
  · rw [← hZ j (by omega), ← hZ 0 (by omega)]; exact d3 j hj1 hj2

theorem zl_depsBelow_descTime (t n : ℕ) (htn : t ≤ n) :
    DepsBelow n {ζ : ℕ → Step | descTime ζ 0 = some t} := by
  intro ζ ζ' h
  exact ⟨fun hp => zl_descTime_congr h hp htn, fun hp => zl_descTime_congr (fun i hi => (h i hi).symm) hp htn⟩

theorem ZlNR1Pred.congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) (hp : ZlNR1Pred ζ n) :
    ZlNR1Pred ζ' n := by
  obtain ⟨t, ht, htn, hR, hmin⟩ := hp
  have hZ := fun j (hj : j ≤ n) => ZlZwalkN_congr h hj
  refine ⟨t, zl_descTime_congr h ht htn.le, htn, ?_, ?_⟩
  · simp only [Rw2] at hR ⊢
    rw [← hZ n le_rfl, ← hZ (t - 1) (by omega)]; exact hR
  · intro m hm1 hm2
    simp only [Rw2]
    rw [← hZ m (by omega), ← hZ (t - 1) (by omega)]
    exact hmin m hm1 hm2

theorem ZlNR1Pred.unique {ζ : ℕ → Step} {n n' : ℕ} (h : ZlNR1Pred ζ n) (h' : ZlNR1Pred ζ n') : n = n' := by
  obtain ⟨t, ht, htn, hR, hmin⟩ := h
  obtain ⟨t', ht', htn', hR', hmin'⟩ := h'
  have : t' = t := by rw [ht] at ht'; exact (Option.some.inj ht').symm
  subst this
  rcases lt_trichotomy n n' with h | h | h
  · exact absurd hR (hmin' n (by omega) h)
  · exact h
  · exact absurd hR' (hmin n' (by omega) h)

theorem ZlNR1Pred_NRk {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) : ZlNR1Pred ζ (NRk ζ 1) := by
  obtain ⟨h1, h2, h3⟩ := NRk_spec hG.1 hG.2 0
  exact ⟨NLk ζ 0, zl_descTime_nlOf hG.1 0, h1, h2, h3⟩

theorem ZlNR1Pred.eq_NRk {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) {n : ℕ} (h : ZlNR1Pred ζ n) : n = NRk ζ 1 :=
  h.unique (ZlNR1Pred_NRk hG)

theorem zl_depsBelow_NR1Pred (n : ℕ) : DepsBelow n {ζ : ℕ → Step | ZlNR1Pred ζ n} := by
  intro ζ ζ' h
  exact ⟨fun hp => ZlNR1Pred.congr h hp, fun hp => ZlNR1Pred.congr (fun i hi => (h i hi).symm) hp⟩

open Classical in
/-- The stopping time `N^R_1` (`⊤` if there is none). -/
noncomputable def zl_tauR1 (ζ : ℕ → Step) : ℕ∞ :=
  if h : ∃ n, ZlNR1Pred ζ n then ((Classical.choose h : ℕ) : ℕ∞) else ⊤

theorem zl_tauR1_eq_iff (ζ : ℕ → Step) (n : ℕ) : zl_tauR1 ζ = (n : ℕ∞) ↔ ZlNR1Pred ζ n := by
  classical
  unfold zl_tauR1
  split_ifs with h
  · constructor
    · intro he
      have : Classical.choose h = n := by exact_mod_cast he
      rw [← this]; exact Classical.choose_spec h
    · intro hp
      have := (Classical.choose_spec h).unique hp
      rw [this]
  · constructor
    · intro he; exact absurd he (ENat.top_ne_natCast n)
    · intro hp; exact absurd ⟨n, hp⟩ h

theorem zl_isCoordStoppingTime_tauR1 : IsCoordStoppingTime zl_tauR1 := by
  intro n ζ ζ' h
  simp only [Set.mem_ofPred_eq, zl_tauR1_eq_iff]
  exact ⟨fun hp => ZlNR1Pred.congr h hp, fun hp => ZlNR1Pred.congr (fun i hi => (h i hi).symm) hp⟩

theorem zl_tauR1_of_good {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) : zl_tauR1 ζ = (NRk ζ 1 : ℕ∞) :=
  (zl_tauR1_eq_iff ζ _).2 (ZlNR1Pred_NRk hG)

end BipolarBusemann.Internal.Section4

end
