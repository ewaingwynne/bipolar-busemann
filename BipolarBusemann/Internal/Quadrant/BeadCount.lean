/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.Props

/-!
# Lemma 3.14, step S314.3: `T = #E(d)` (packet G7)

The stage `m_{0,k}` has exactly `k + 1` present edges (every step makes exactly one new edge present).
At a cut time `n = m + 1` (`A_n`, `L̂ ≥ 0`) all edges of the stage `m` are present, so the bead
`M̂_{0,n-1}` has `n` edges: `#E(d) = T` (Lemma 2.7 (1)).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- The number of present edges of a state. -/
def presentCount (s : KState) : ℕ := (s.E.filter fun r => !r.missing).length

theorem edge_eq_getElem (s : KState) {e : ℕ} (h : e < s.E.length) : s.edge e = s.E[e] :=
  List.getD_eq_getElem _ _ h

theorem presentCount_set_missing (l : List ERec) (i : ℕ) (hi : i < l.length) (hm : (l[i]).missing = true) :
    ((l.set i { l[i] with missing := false }).filter fun r => !r.missing).length =
      (l.filter fun r => !r.missing).length + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hm ⊢
      simp [List.filter_cons, hm]
    | succ i =>
      simp only [List.getElem_cons_succ, List.set_cons_succ] at hm ⊢
      have := ih i (by simpa using hi) hm
      by_cases ha : a.missing = true <;> simp [List.filter_cons, ha, this] <;> omega

theorem presentCount_stepEast (s : KState) (hw : KState.WfP s) :
    presentCount s.stepEast = presentCount s + 1 := by
  unfold presentCount
  cases hUR : s.UR with
  | nil =>
    rw [(KState.stepEast_nil_fields s hUR).1]
    simp [List.filter_append]
  | cons e UR' =>
    rw [(KState.stepEast_cons_fields s e UR' hUR).1]
    have he : e < s.E.length := hw.lt e (by simp [hUR])
    have hm : (s.edge e).missing = true := hw.ur e (by simp [hUR])
    rw [edge_eq_getElem s he] at hm ⊢
    exact presentCount_set_missing s.E e he hm

theorem presentCount_stepFace (s : KState) (x y : ℕ) :
    presentCount (s.stepFace x y) = presentCount s + 1 := by
  unfold presentCount
  rw [KState.stepFace_E]
  have h1 : ((KState.faceNR s.nv (s.fm x) (s.fu x)).filter fun r => !r.missing) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr; simp)
  have h2 : ((KState.faceMR (s.nv + s.fm x) y s.ft).filter fun r => !r.missing) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr; simp)
  simp [List.filter_append, h1, h2, KState.faceLam]

theorem presentCount_stageN (ζ : ℕ → Step) (k : ℕ) : presentCount (stageN ζ k) = k + 1 := by
  induction k with
  | zero => simp [presentCount, stageN, KState.init]
  | succ k ih =>
    have hw := (inv_stageN ζ k).wf
    change presentCount ((stageN ζ k).step (ζ k)) = _
    cases h : ζ k with
    | east => simp only [KState.step]; rw [presentCount_stepEast _ hw, ih]
    | face x y => simp only [KState.step]; rw [presentCount_stepFace, ih]

/-- At a stage all of whose edges are present, the number of edges is the number of present edges. -/
theorem E_length_of_all_present (s : KState) (h : ∀ e, e < s.E.length → (s.edge e).missing = false) :
    s.E.length = presentCount s := by
  unfold presentCount
  rw [List.filter_eq_self.mpr]
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := h i hi
  rw [edge_eq_getElem s hi] at this
  simp [this]

/-- **`T = #E(d)`** (S314.3): at an `A_n`-time (`n = m + 1`, `L̂ ≥ 0`), the stage `m` has exactly `n` edges. -/
theorem E_length_at_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ} (hA : ζ ∈ quadA (m + 1)) :
    (stageN ζ m).E.length = m + 1 := by
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hL hA
  rw [E_length_of_all_present _ (fun e he => (hpres e he).1), presentCount_stageN]

end BipolarBusemann.Internal.Quadrant

end
