/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadFaceShape
public import BipolarBusemann.Internal.Quadrant.BeadCount
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Internal.Quadrant.StructureBead

/-!
# Later faces use only new edges (packet G78c, deliverable 3, part 2)

Let `m + 1` be an `A ∩ B` time.  For `k ≥ m` the upper-left boundary of `stageN ζ k` is `UL_m ++ T` with all
entries of `T` new edges (`≥ m + 1`), and the faces of `stageN ζ k` are the faces of `stageN ζ m` followed by
faces all of whose edges (right and left boundary) are new.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

section

variable {ζ : ℕ → Step} {m : ℕ}

theorem UL_length_at_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) :
    (((stageN ζ m).UL.length : ℕ) : ℤ) = (ZwalkN ζ (m + 1)).1 := by
  obtain ⟨hz, -⟩ := lemma_3_8_second hL hA
  have := (lengths_nonneg hL m).2
  rw [ZwalkN_succ, hz]
  simp [Step.vec] at *
  omega

theorem fj_ge_of_cut (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {k : ℕ} (hk : m ≤ k) {x y : ℕ} (hz : ζ k = Step.face x y) :
    (stageN ζ m).UL.length ≤ KState.fj (stageN ζ k) x := by
  have h1 := (lengths_nonneg hL (k + 1)).2
  have h2 : (stageN ζ (k + 1)).UL = (stageN ζ k).UL.take (KState.fj (stageN ζ k) x) ++
      [(stageN ζ k).E.length + KState.fm (stageN ζ k) x] := by
    show ((stageN ζ k).step (ζ k)).UL = _
    rw [hz]
    exact KState.stepFace_UL _ x y
  have hlt := KState.fj_lt (KState.good_stageN ζ k).inv.wf.ne x
  have h3 := hB (k + 1) (by omega)
  have h4 := UL_length_at_cut hL hA
  rw [h2] at h1
  simp only [List.length_append, List.length_take, List.length_singleton] at h1
  have : min (KState.fj (stageN ζ k) x) (stageN ζ k).UL.length = KState.fj (stageN ζ k) x := by omega
  rw [this] at h1
  push_cast at h1
  omega

/-- The decomposition invariant for the stages `k ≥ m`. -/
def CutDecomp (ζ : ℕ → Step) (m k : ℕ) : Prop :=
  ∃ (T : List ℕ) (X : List (List ℕ × List ℕ)),
    (stageN ζ k).UL = (stageN ζ m).UL ++ T ∧ (∀ a ∈ T, m + 1 ≤ a) ∧
    (stageN ζ k).faces = (stageN ζ m).faces ++ X ∧
    ∀ rl ∈ X, (∀ a ∈ rl.1, m + 1 ≤ a) ∧ (∀ b ∈ rl.2, m + 1 ≤ b)

theorem cutDecomp_succ (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    {k : ℕ} (hk : m ≤ k) (h : CutDecomp ζ m k) : CutDecomp ζ m (k + 1) := by
  obtain ⟨T, X, hUL, hT, hF, hX⟩ := h
  have hEm : (stageN ζ m).E.length = m + 1 := E_length_at_cut hL hA
  have hEk : m + 1 ≤ (stageN ζ k).E.length := hEm ▸ KState.stageN_E_mono ζ hk
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
  have hw := (KState.good_stageN ζ k).inv.wf
  have hs : stageN ζ (k + 1) = (stageN ζ k).step (ζ k) := rfl
  cases hz : ζ k with
  | east =>
    have hst : stageN ζ (k + 1) = (stageN ζ k).stepEast := by rw [hs, hz]; rfl
    cases hUR : (stageN ζ k).UR with
    | nil =>
      obtain ⟨-, hUL', -, -, -, -, hfa⟩ := KState.stepEast_nil_fields _ hUR
      refine ⟨T ++ [(stageN ζ k).E.length], X, ?_, ?_, ?_, hX⟩
      · rw [hst, hUL', hUL, List.append_assoc]
      · intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hT a ha
        · exact hEk
      · rw [hst, hfa, hF]
    | cons e UR' =>
      obtain ⟨-, hUL', -, -, -, -, hfa⟩ := KState.stepEast_cons_fields _ e UR' hUR
      have heU : e ∈ (stageN ζ k).UR := by simp [hUR]
      have helt : e < (stageN ζ k).E.length := hw.lt e (by simp [heU])
      have hmiss := hw.ur e heU
      have he : m + 1 ≤ e := by
        by_contra hlt
        have hlt' : e < (stageN ζ m).E.length := by omega
        have := KState.stageN_present ζ hk hlt' (hpres e hlt').1
        rw [this] at hmiss
        exact absurd hmiss (by simp)
      refine ⟨T ++ [e], X, ?_, ?_, ?_, hX⟩
      · rw [hst, hUL', hUL, List.append_assoc]
      · intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hT a ha
        · exact he
      · rw [hst, hfa, hF]
  | face x y =>
    have hst : stageN ζ (k + 1) = (stageN ζ k).stepFace x y := by rw [hs, hz]; rfl
    have hj := fj_ge_of_cut hL hA hB hk hz
    have hULk := hUL
    refine ⟨T.take (KState.fj (stageN ζ k) x - (stageN ζ m).UL.length) ++ [(stageN ζ k).E.length +
      KState.fm (stageN ζ k) x], X ++ [((List.range (KState.fm (stageN ζ k) x)).map
        (fun i => (stageN ζ k).E.length + i) ++ (stageN ζ k).UL.drop (KState.fj (stageN ζ k) x),
        ((stageN ζ k).E.length + KState.fm (stageN ζ k) x) ::
        (List.range y).map (fun i => (stageN ζ k).E.length + KState.fm (stageN ζ k) x + 1 + i))],
      ?_, ?_, ?_, ?_⟩
    · rw [hst, KState.stepFace_UL, hUL, List.take_append, List.take_of_length_le hj, List.append_assoc]
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hT a (List.mem_of_mem_take ha)
      · omega
    · rw [hst, KState.stepFace_faces, hF, List.append_assoc]
    · intro rl hrl
      rw [List.mem_append] at hrl
      rcases hrl with hrl | hrl
      · exact hX rl hrl
      · simp only [List.mem_singleton] at hrl
        subst hrl
        refine ⟨?_, ?_⟩
        · intro a ha
          simp only [List.mem_append, List.mem_map, List.mem_range] at ha
          rcases ha with ⟨i, -, rfl⟩ | ha
          · omega
          · rw [hUL, List.drop_append, List.drop_of_length_le hj, List.nil_append] at ha
            exact hT a (List.mem_of_mem_drop ha)
        · intro b hb
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hb
          rcases hb with rfl | ⟨i, -, rfl⟩ <;> omega
theorem cutDecomp (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) :
    ∀ k, m ≤ k → CutDecomp ζ m k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨[], [], by simp, by simp, by simp, by simp⟩
  | succ k hk ih => exact cutDecomp_succ hL hA hB hk ih

end

end BipolarBusemann.Internal.Quadrant

end
