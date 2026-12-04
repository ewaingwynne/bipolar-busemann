module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Local
public import BipolarBusemann.Internal.Section4.RigidCoreGeodPm
public import BipolarBusemann.Internal.Section4.CoalMainX

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 4: the single-walk facts of the geodesic core

`GeodFacts left X ζ`: (1) any two of the geodesics `P_j` coalesce; (2) for every `P_j` (from `x_j`) and every
`t`, at all late stages the local rule holds for every competitor: an infinite geodesic `π` from `x_j` that
agrees with `P_j` before `t` and differs at `t` does not leave `P_j` into the sector on the q-side
(`local_rule_true`, `local_rule_false`).  The stage threshold depends on `(j, t)` only, not on `π`.

`ae_geodFacts`: it holds almost surely.  `SliceGood5`, `ae_sliceGood5`: the good set
`SliceGood4 ∧ PmFacts ∧ GeodFacts`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- The single-walk facts of the geodesic core. -/
def GeodFacts (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  (∀ (m j : ℤ) (pm P : ℕ → ℕ), qGeod left X ζ m = some pm → qGeod left X ζ j = some P →
    ∃ a b : ℕ, ∀ t, P (t + a) = pm (t + b)) ∧
  ∀ (j : ℤ) (P : ℕ → ℕ) (x : ℕ), qGeod left X ζ j = some P → xk ζ j = some x →
    IsInfGeodesic X ζ x P ∧ ∀ t : ℕ, ∀ᶠ K in atTop,
      P t < (stageN ζ K).E.length ∧ ((stageN ζ K).edge (P t)).missing = false ∧
      ∀ π : ℕ → ℕ, IsInfGeodesic X ζ x π → (∀ s < t, π s = P s) → π t ≠ P t →
        π t < (stageN ζ K).E.length →
        (left = true → ∀ T,
          ((t = 0 ∧ ∃ c ∈ (stageN ζ K).outerCycle, (stageN ζ K).en c = x ∧ T = c ^^^ 1) ∨
            (0 < t ∧ T = 2 * P (t - 1) + 1)) → NoSec (stageN ζ K) (2 * P t) T (2 * π t)) ∧
        (left = false → ∀ A0,
          ((t = 0 ∧ A0 ∈ (stageN ζ K).outerCycle ∧ (stageN ζ K).vt A0 = x) ∨
            (0 < t ∧ A0 = 2 * P (t - 1) + 1)) → NoSec (stageN ζ K) A0 (2 * P t) (2 * π t))

theorem geodFacts_of_reg {left : Bool} {X : XDPKind} {ζ : ℕ → Step}
    (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c) (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hmerge : ∀ (k k' : ℤ) (x x' : ℕ) (p p' : ℕ → ℕ), xk ζ k = some x → xk ζ k' = some x' →
      IsQMostGeodesic left X ζ x p → IsQMostGeodesic left X ζ x' p' →
      ∃ a b : ℕ, ∀ t, p (t + a) = p' (t + b))
    (hJ : ∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X ζ k = some p →
      RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range p) = ∅) :
    GeodFacts left X ζ := by
  refine ⟨fun m j pm P hpm hP => ?_, fun j P x hP hx => ?_⟩
  · obtain ⟨xm, hxm, hQm⟩ := qGeod_isQMost hpm
    obtain ⟨xj, hxj, hQj⟩ := qGeod_isQMost hP
    exact hmerge j m xj xm P pm hxj hxm hQj hQm
  · obtain ⟨x', hx', hQ⟩ := qGeod_isQMost hP
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    refine ⟨hQ.1, fun t => ?_⟩
    obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hQ.1 t
    obtain ⟨Kq, hKq⟩ := seg_present_stage hQ.1 t
    have ht0 := hKp t le_rfl
    have hu0 := edgeEnd_tail_eq ζ ht0
    have hlt : ((stageN ζ Kp).edge (P t)).tail < (stageN ζ Kp).nv :=
      ((good_stageN ζ Kp).inv.wf.edge_lt ht0).1
    obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
    have hro : ∀ᶠ K in atTop, ∀ e0, rightOutHalf ζ ((stageN ζ Kp).edge (P t)).tail = some e0 →
        (stageN ζ K).rightOut ((stageN ζ Kp).edge (P t)).tail = some e0 := by
      cases h : rightOutHalf ζ ((stageN ζ Kp).edge (P t)).tail with
      | none => exact Eventually.of_forall fun K e0 he => absurd he (by simp)
      | some e1 =>
        unfold rightOutHalf at h
        filter_upwards [evLim_some_ev h] with K hK e0 he0
        rw [← Option.some.inj he0]; exact hK
    have hlo : ∀ᶠ K in atTop, ∀ e0, leftOutHalf ζ ((stageN ζ Kp).edge (P t)).tail = some e0 →
        (stageN ζ K).leftOut ((stageN ζ Kp).edge (P t)).tail = some e0 := by
      cases h : leftOutHalf ζ ((stageN ζ Kp).edge (P t)).tail with
      | none => exact Eventually.of_forall fun K e0 he => absurd he (by simp)
      | some e1 =>
        unfold leftOutHalf at h
        filter_upwards [evLim_some_ev h] with K hK e0 he0
        rw [← Option.some.inj he0]; exact hK
    filter_upwards [eventually_ge_atTop (max Kp (max Kq kf)), hro, hlo] with K hK hroK hloK
    have hPt : P t < (stageN ζ K).E.length := lt_of_lt_of_le ht0 (stageN_E_mono ζ (by omega))
    have hPm := hKq K (by omega) t le_rfl
    have hvt : (stageN ζ K).vt (2 * P t) = ((stageN ζ Kp).edge (P t)).tail := by
      rw [vt_fwd]
      exact Option.some.inj ((edgeEnd_tail_eq ζ hPt).symm.trans hu0)
    have hPt1 : 0 < t → P (t - 1) < (stageN ζ K).E.length := fun _ =>
      lt_of_lt_of_le (hKp (t - 1) (by omega)) (stageN_E_mono ζ (by omega))
    have hfzK : p41Fz (stageN ζ K) ((stageN ζ K).vt (2 * P t)) := by
      rw [hvt]; exact p41_fz_stageN ζ (by omega) hfz
    refine ⟨hPt, hPm, fun π hπ hag hne hπt => ⟨fun hl T hT => ?_, fun hl A0 hA0 => ?_⟩⟩
    · subst hl
      exact local_rule_true hR hQ (hJ j P hP) hPt hPm hPt1 hfzK (by rw [hvt]; exact hroK) hπ hag hne
        hπt hT
    · subst hl
      exact local_rule_false hR hQ (hJ j P hP) hPt hPm hPt1 hfzK (by rw [hvt]; exact hloK) hπ hag hne
        hπt hA0

/-- **`GeodFacts` holds almost surely.** -/
theorem ae_geodFacts (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, GeodFacts left X (shiftSeq ξ 0) := by
  filter_upwards [ae_planeReg W, ae_goodSeq_all W, ae_rightFaces_inter_leftFaces_empty W X left,
    ae_qgeod_coalesce W X left] with ξ hreg hG hJ hmerge
  obtain ⟨hLz, hRz⟩ := hG 0
  exact geodFacts_of_reg hLz hRz (hR_of_oscZ hreg.osc) hmerge hJ

/-- The good set of the geodesic core. -/
def SliceGood5 (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  SliceGood4 left X ζ ∧ PmFacts left X ζ ∧ GeodFacts left X ζ

/-- **`SliceGood5` holds almost surely.** -/
theorem ae_sliceGood5 (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood5 left X (shiftSeq ξ 0) := by
  filter_upwards [ae_sliceGood4 W X left, ae_pmFacts W X left, ae_geodFacts W X left] with ξ h1 h2 h3
  exact ⟨h1, h2, h3⟩

end BipolarBusemann.Internal.Section4

end
