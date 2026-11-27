module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Lengths

/-!
# KMSW procedure: stages, monotonicity of `LL`/`LR` (Lemma 2.7 (2)) and sources/sinks (Lemma 2.7 (4))
-/

@[expose] public section

namespace BipolarBusemann

theorem stageN_eq_runSteps (ζ : ℕ → Step) (k : ℕ) :
    stageN ζ k = runSteps ((List.range k).map ζ) := by
  induction k with
  | zero => simp [stageN, runSteps]
  | succ k ih =>
    rw [stageN, ih, List.range_succ, List.map_append, List.map_singleton,
      runSteps_append_singleton]

theorem inv_stageN (ζ : ℕ → Step) (k : ℕ) : KState.Inv (stageN ζ k) := by
  rw [stageN_eq_runSteps]; exact KState.inv_runSteps _

theorem inv_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : KState.Inv (stage ξ a k) :=
  inv_stageN _ _

theorem wf_stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : (stage ξ a k).wf = true :=
  (KState.wf_iff _).mpr (inv_stage ξ a k).wf

namespace KState

theorem step_LL_suffix (s : KState) (t : Step) : s.LL <:+ (s.step t).LL := by
  cases t with
  | east =>
    show s.LL <:+ s.stepEast.LL
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.1]
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.1]
  | face x y =>
    show s.LL <:+ (s.stepFace x y).LL
    rw [stepFace_LL]
    exact List.suffix_append _ _

theorem step_LR_prefix (s : KState) (t : Step) : s.LR <+: (s.step t).LR := by
  cases t with
  | east =>
    show s.LR <+: s.stepEast.LR
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.1]; exact List.prefix_append _ _
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.1]
  | face x y =>
    show s.LR <+: (s.stepFace x y).LR
    rw [stepFace_LR]

end KState

/-- Lemma 2.7 (2): the lower-left boundary only grows (by prepending new edges), with the same ids. -/
theorem lemma_2_7_mono_LL (ζ : ℕ → Step) {k k' : ℕ} (h : k ≤ k') :
    (stageN ζ k).LL <:+ (stageN ζ k').LL := by
  induction k', h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ k' _ ih => exact ih.trans (KState.step_LL_suffix _ _)

/-- Lemma 2.7 (2): the lower-right boundary only grows (by appending new edges), with the same ids. -/
theorem lemma_2_7_mono_LR (ζ : ℕ → Step) {k k' : ℕ} (h : k ≤ k') :
    (stageN ζ k).LR <+: (stageN ζ k').LR := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (KState.step_LR_prefix _ _)

namespace KState

theorem Inv.tail_mem_urV {s : KState} (h : Inv s) {e : ℕ} (he : e ∈ s.UR) :
    (s.edge e).tail ∈ urV s := by
  have : (s.edge e).tail ∈ s.UR.map (fun e => (s.edge e).tail) := List.mem_map_of_mem he
  rw [h.ur_chain] at this
  exact List.mem_of_mem_dropLast this

theorem Inv.head_mem_urV {s : KState} {e : ℕ} (he : e ∈ s.UR) :
    (s.edge e).head ∈ urV s :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem he)

/-- Lemma 2.7 (4), lower-left boundary: no present edge enters a vertex of `LL`. -/
theorem Inv.lowerLeft_source {s : KState} (h : Inv s) {e : ℕ} (he : e ∈ s.LL) {f : ℕ}
    (hf : f < s.E.length) (hfp : (s.edge f).missing = false) :
    (s.edge f).head ≠ (s.edge e).tail ∧ (s.edge f).head ≠ (s.edge e).head := by
  obtain ⟨h1, h2⟩ := h.src_ll e he
  have := h.src_pres f hf hfp
  exact ⟨fun hh => this (hh ▸ h1), fun hh => this (hh ▸ h2)⟩

/-- Lemma 2.7 (4), upper-right boundary: no present edge leaves a vertex of `UR`. -/
theorem Inv.upperRight_sink {s : KState} (h : Inv s) {e : ℕ} (he : e ∈ s.UR) {f : ℕ}
    (hf : f < s.E.length) (hfp : (s.edge f).missing = false) :
    (s.edge f).tail ≠ (s.edge e).tail ∧ (s.edge f).tail ≠ (s.edge e).head := by
  have := h.snk_pres f hf hfp
  exact ⟨fun hh => this (hh ▸ h.tail_mem_urV he), fun hh => this (hh ▸ Inv.head_mem_urV he)⟩

end KState

end BipolarBusemann

end
