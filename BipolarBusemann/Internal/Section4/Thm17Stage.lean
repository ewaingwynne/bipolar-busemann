module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Walk
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.Quadrant.BeadAssemble

/-!
# `thm_1_7_iv`: the stage map of the single-face bead (packet B10b, S17.5)

The stage `m_{0,a+b-1} = runSteps (t17W a b)` of the walk `east^{b-1}, face (b-1) (a-1), east^{a-1}` has the `a + b` edges
`(i, i+1)`, `i < b` (the right boundary `0 → 1 → ⋯ → b`) and the left boundary `0 → b+1 → ⋯ → b+a-1 → b`
(`t17Ends`), `a + b` vertices, and the left boundary list `UL = [b, ..., b + a - 1]`, `UR = []`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

theorem t17_runSteps_snoc (l : List Step) (t : Step) : runSteps (l ++ [t]) = (runSteps l).step t := by
  simp [runSteps, List.foldl_append]

theorem t17_run_east (j : ℕ) : runSteps (List.replicate j Step.east) =
    { E := (List.range (j+1)).map (fun i => (⟨i, i+1, false⟩ : ERec)), nv := j+2,
      UL := List.range (j+1), UR := [], LR := List.range (j+1), LL := [], faces := [] } := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', t17_runSteps_snoc, ih]
    simp [KState.step, KState.stepEast, KState.edge, KState.active, List.range_succ, List.getLast?_append]

/-- The pairs (tail, head) of the edges of the single-face bead stage. -/
def t17Ends (a b : ℕ) : List (ℕ × ℕ) :=
  (List.range b).map (fun i => (i, i + 1)) ++ [(0, if a = 1 then b else b + 1)] ++
    (List.range (a - 1)).map (fun i => (b + 1 + i, if i + 1 = a - 1 then b else b + 2 + i))

theorem t17_face (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (runSteps (List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)])).E.map (fun r => (r.tail, r.head)) =
      t17Ends a b ∧
    (runSteps (List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)])).nv = a + b ∧
    (runSteps (List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)])).UL = [b] ∧
    (runSteps (List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)])).UR =
      (List.range (a-1)).map (fun i => b + 1 + i) := by
  rw [t17_runSteps_snoc, t17_run_east]
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp [KState.step, KState.stepFace, KState.edge, KState.active, List.range_succ, List.getLast?_append,
    List.getElem?_append, t17Ends]
  refine ⟨?_, by omega⟩
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ ?_))
  · simp [Function.comp_def]
  · refine Prod.ext ?_ ?_
    · rcases b' with _ | b' <;> simp [List.range_succ_eq_map]
    · rcases a' with _ | a' <;> simp [List.range_succ_eq_map]
  · refine List.map_congr_left fun i hi => ?_
    have hi' : i < a' := List.mem_range.1 hi
    by_cases h : i + 1 < a'
    · simp [hi', h]
      split_ifs <;> omega
    · have : i + 1 = a' := by omega
      simp [hi', this]

theorem t17_ends_length (a b : ℕ) (ha : 1 ≤ a) : (t17Ends a b).length = a + b := by
  simp [t17Ends]
  omega

theorem t17_easts (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : ∀ t : ℕ, t ≤ a - 1 →
    (runSteps ((List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)]) ++ List.replicate t Step.east)).E.map
        (fun r => (r.tail, r.head)) = t17Ends a b ∧
      (runSteps ((List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)]) ++ List.replicate t Step.east)).nv = a + b ∧
      (runSteps ((List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)]) ++ List.replicate t Step.east)).UL =
        (List.range (t + 1)).map (b + ·) ∧
      (runSteps ((List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)]) ++ List.replicate t Step.east)).UR =
        (List.range (a - 1 - t)).map (fun i => b + 1 + t + i) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨h1, h2, h3, h4⟩ := t17_face a b ha hb
    simp only [List.replicate_zero, List.append_nil]
    refine ⟨h1, h2, by rw [h3]; simp, by rw [h4]; simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [List.replicate_succ', ← List.append_assoc, t17_runSteps_snoc]
    set s := runSteps ((List.replicate (b-1) Step.east ++ [Step.face (b-1) (a-1)]) ++ List.replicate t Step.east)
      with hs
    have hUR : s.UR = (b + 1 + t) :: (List.range (a - 1 - (t + 1))).map (fun i => b + 1 + (t + 1) + i) := by
      rw [h4]
      obtain ⟨k, hk⟩ : ∃ k, a - 1 - t = k + 1 := ⟨a - 1 - t - 1, by omega⟩
      rw [hk, List.range_succ_eq_map]
      have : a - 1 - (t + 1) = k := by omega
      rw [this]
      simp [Function.comp_def]
      intro i
      omega
    have hlen : s.E.length = a + b := by
      have := congrArg List.length h1
      rw [List.length_map, t17_ends_length a b ha] at this
      exact this
    have he : b + 1 + t < s.E.length := by omega
    have hstep : KState.step s Step.east =
        { s with E := s.E.set (b + 1 + t) { s.edge (b + 1 + t) with missing := false },
                 UL := s.UL ++ [b + 1 + t],
                 UR := (List.range (a - 1 - (t + 1))).map (fun i => b + 1 + (t + 1) + i) } := by
      simp [KState.step, KState.stepEast, hUR]
    rw [hstep]
    refine ⟨?_, h2, ?_, ?_⟩
    · show (s.E.set (b + 1 + t) { s.edge (b + 1 + t) with missing := false }).map _ = _
      have hedge : s.edge (b + 1 + t) = s.E[b + 1 + t] := by
        simp [KState.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
      have hlt : b + 1 + t < (s.E.map fun r : ERec => (r.tail, r.head)).length := by
        rw [List.length_map]; exact he
      have : (fun r : ERec => (r.tail, r.head)) ({ s.edge (b + 1 + t) with missing := false }) =
          (s.E.map fun r : ERec => (r.tail, r.head))[b + 1 + t] := by
        simp [hedge]
      rw [List.map_set]
      refine (congrArg (fun x => (List.map (fun r : ERec => (r.tail, r.head)) s.E).set (b + 1 + t) x) this).trans ?_
      rw [List.set_getElem_self]
      exact h1
    · show s.UL ++ [b + 1 + t] = _
      rw [h3, List.range_succ (n := t + 1)]
      simp [add_assoc]
      omega
    · rfl

theorem t17_stage (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (runSteps (t17W a b)).E.map (fun r => (r.tail, r.head)) = t17Ends a b ∧
      (runSteps (t17W a b)).nv = a + b ∧
      (runSteps (t17W a b)).UL = (List.range a).map (b + ·) ∧ (runSteps (t17W a b)).UR = [] := by
  have e : t17W a b = (List.replicate (b - 1) Step.east ++ [Step.face (b - 1) (a - 1)]) ++
      List.replicate (a - 1) Step.east := by simp [t17W]
  obtain ⟨h1, h2, h3, h4⟩ := t17_easts a b ha hb (a - 1) le_rfl
  rw [e]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h3]
    have : a - 1 + 1 = a := by omega
    rw [this]
  · rw [h4]
    simp

/-- On the cylinder of `u_{a,b}` the stage map `m_{0,a+b-1}` is `runSteps (t17W a b)`. -/
theorem t17_stageN {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b) :
    stageN ζ (a + b - 1) = runSteps (t17W a b) := by
  have hl : (t17W a b).length = a + b - 1 := by
    have := t17W_length ha hb
    omega
  rw [stageN_eq_runSteps, ← hl]
  congr 1
  exact BipolarBusemann.Internal.Quadrant.range_map_eq_of_cyl (w := t17W a b) hζ

end BipolarBusemann.Internal.Section4

end
