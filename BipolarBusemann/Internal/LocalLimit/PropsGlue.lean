module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.Glue
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Internal.KMSW.QAcyc
public import BipolarBusemann.Internal.KMSW.QExtraFace
public import BipolarBusemann.Internal.KMSW.Props

/-!
# No directed cycle in the whole-plane map (packet LL-Q1, part 3)

A closed quiver path of `Vtx ξ` lies in one finite stage `stage ξ a k` (the `Glue` identifications persist
for smaller `a`, `glue_mono`), where the completed map has no directed cycle (`acycAll`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.PropsGlue

open KState

/-- The vertex id of the endpoint `p = (j, σ)` in the stages started at `a`. -/
def fId (ξ : ℤ → Step) (a : ℤ) (p : ℤ × Bool) : ℕ := endId (shiftSeq ξ a) (p.1 - a).toNat p.2

/-- The edge relation on vertex ids of the stages started at `a`: `λ_j`, `j ≥ a`. -/
def PR (ξ : ℤ → Step) (a : ℤ) (x y : ℕ) : Prop :=
  ∃ j : ℤ, a ≤ j ∧ fId ξ a (j, false) = x ∧ fId ξ a (j, true) = y

theorem eqv_glue (ξ : ℤ → Step) {p q : ℤ × Bool} (h : Quot.mk (Glue ξ) p = Quot.mk (Glue ξ) q) :
    ∃ a₀ : ℤ, a₀ ≤ min p.1 q.1 ∧ ∀ a ≤ a₀, fId ξ a p = fId ξ a q := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y hxy =>
    obtain ⟨a, ha, he⟩ := hxy
    refine ⟨a, ha, fun a' ha' => ?_⟩
    exact glue_mono ξ a a' ha' x.1 y.1 (le_trans ha (min_le_left _ _)) (le_trans ha (min_le_right _ _))
      x.2 y.2 he
  | refl x => exact ⟨min x.1 x.1, le_rfl, fun _ _ => rfl⟩
  | symm x y _ ih =>
    obtain ⟨a₀, ha₀, he⟩ := ih
    exact ⟨a₀, by rwa [min_comm], fun a ha => (he a ha).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨a₁, ha₁, he₁⟩ := ih1
    obtain ⟨a₂, ha₂, he₂⟩ := ih2
    refine ⟨min a₁ a₂, le_min ?_ ?_, fun a ha => ?_⟩
    · exact le_trans (min_le_left _ _) (le_trans ha₁ (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans ha₂ (min_le_right _ _))
    · exact (he₁ a (le_trans ha (min_le_left _ _))).trans (he₂ a (le_trans ha (min_le_right _ _)))

theorem path_lift (ξ : ℤ → Step) {v w : Vtx ξ} (p : Quiver.Path v w) (q : ℤ × Bool)
    (hq : (Quot.mk (Glue ξ) q : Vtx ξ) = v) :
    ∃ q' : ℤ × Bool, (Quot.mk (Glue ξ) q' : Vtx ξ) = w ∧ ∃ a₀ : ℤ, a₀ ≤ min q.1 q'.1 ∧ ∀ a ≤ a₀,
      (p.length = 0 → fId ξ a q = fId ξ a q') ∧
      (p.length ≠ 0 → Relation.TransGen (PR ξ a) (fId ξ a q) (fId ξ a q')) := by
  induction p with
  | nil => exact ⟨q, hq, min q.1 q.1, le_rfl, fun a _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩⟩
  | @cons u w p e ih =>
    obtain ⟨q'', hq'', a₀, ha₀, hT⟩ := ih
    obtain ⟨a₁, ha₁, he₁⟩ := eqv_glue ξ (hq''.trans e.2.1.symm : _ = Quot.mk (Glue ξ) (e.1, false))
    refine ⟨(e.1, true), e.2.2, min a₀ a₁, ?_, fun a ha => ⟨fun h => ?_, fun _ => ?_⟩⟩
    · exact le_min (le_trans (min_le_left _ _) (ha₀.trans (min_le_left _ _)))
        (le_trans (min_le_right _ _) (ha₁.trans (min_le_right _ _)))
    · simp at h
    · have haj : a ≤ e.1 := le_trans (le_trans ha (min_le_right _ _)) (le_trans ha₁ (min_le_right _ _))
      have hstep : PR ξ a (fId ξ a (e.1, false)) (fId ξ a (e.1, true)) := ⟨e.1, haj, rfl, rfl⟩
      have hh := he₁ a (le_trans ha (min_le_right _ _))
      by_cases h0 : p.length = 0
      · have := (hT a (le_trans ha (min_le_left _ _))).1 h0
        rw [this, hh]
        exact Relation.TransGen.single hstep
      · have := (hT a (le_trans ha (min_le_left _ _))).2 h0
        rw [hh] at this
        exact this.tail hstep

theorem prAll_mono (ζ : ℕ → Step) {K K' : ℕ} (h : K ≤ K') {x y : ℕ}
    (hx : PRall (stageN ζ K) x y) : PRall (stageN ζ K') x y := by
  obtain ⟨e, he, h1, h2⟩ := hx
  refine ⟨e, lt_of_lt_of_le he (stageN_E_mono ζ h), ?_, ?_⟩
  · rw [(stageN_edge_ends ζ h he).1]; exact h1
  · rw [(stageN_edge_ends ζ h he).2]; exact h2

theorem pr_stage (ξ : ℤ → Step) (a : ℤ) {x y : ℕ} (h : PR ξ a x y) :
    ∃ K : ℕ, PRall (stage ξ a K) x y := by
  obtain ⟨j, haj, rfl, rfl⟩ := h
  refine ⟨(j - a).toNat, lamId (shiftSeq ξ a) (j - a).toNat, lamId_lt _ _, ?_, ?_⟩
  · have := endId_eq_edge_ends (shiftSeq ξ a) (le_refl (j - a).toNat) false
    simpa [fId, stage] using this.symm
  · have := endId_eq_edge_ends (shiftSeq ξ a) (le_refl (j - a).toNat) true
    simpa [fId, stage] using this.symm

theorem transGen_stage (ξ : ℤ → Step) (a : ℤ) {x y : ℕ} (h : Relation.TransGen (PR ξ a) x y) :
    ∃ K : ℕ, Relation.TransGen (PRall (stage ξ a K)) x y := by
  induction h with
  | single h =>
    obtain ⟨K, hK⟩ := pr_stage ξ a h
    exact ⟨K, Relation.TransGen.single hK⟩
  | tail _ h ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := pr_stage ξ a h
    refine ⟨max K K', ?_⟩
    refine Relation.TransGen.tail ?_ (prAll_mono (shiftSeq ξ a) (le_max_right K K') hK')
    exact Relation.TransGen.lift id (fun u v huv => prAll_mono (shiftSeq ξ a) (le_max_left K K') huv) _ _ hK

theorem qExtra_stageN (ζ : ℕ → Step) (k : ℕ) : QExtra (stageN ζ k) := by
  rw [stageN_eq_runSteps]; exact qExtra_runSteps _

/-- **No directed cycle** in the whole-plane map. -/
theorem vtx_no_cycle (ξ : ℤ → Step) (v : Vtx ξ) (p : Quiver.Path v v) : p.length = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := Quot.exists_rep v
  obtain ⟨q', hq', a₀, ha₀, hT⟩ := path_lift ξ p q hq
  obtain ⟨a₁, ha₁, he⟩ := eqv_glue ξ (hq.trans hq'.symm)
  have T := (hT (min a₀ a₁) (min_le_left _ _)).2 hne
  rw [← he (min a₀ a₁) (min_le_right _ _)] at T
  obtain ⟨K, hK⟩ := transGen_stage ξ (min a₀ a₁) T
  exact acycAll (good_stageN _ _) (qExtra_stageN _ _) _ hK

end Internal.LocalLimit.PropsGlue

end BipolarBusemann

end
