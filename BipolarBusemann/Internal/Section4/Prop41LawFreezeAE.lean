module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Prop41LawFreeze
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Internal.Quadrant.StructureMap

/-!
# Prop 4.1 (packet B5a): every vertex is eventually frozen

If the coordinates `L` and `R` of the walk are unbounded below, every vertex of the stage maps is frozen
(`p41Fz`) in some stage.  Take a time `τ` at which `R` reaches a strict new minimum (so `UR = ∅` and the
active edge is a new east edge hanging off a new vertex), and the next time `j > τ` at which `L` reaches a
strict new minimum (so `UL` is a single new edge).  From `τ` on the ends of `UR`, of the active edge and of
the last lower-right edge are never old vertices.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Every end of the upper-right boundary, the head of the active edge and the head of the last
lower-right edge are `≥ B`. -/
def p41InvB (B : ℕ) (s : KState) : Prop :=
  B ≤ s.nv ∧ (∀ e ∈ s.UR, B ≤ (s.edge e).tail ∧ B ≤ (s.edge e).head) ∧
    B ≤ (s.edge s.active).head ∧ (∀ e ∈ s.LR.getLast?, B ≤ (s.edge e).head)

theorem p41InvB_step {B : ℕ} {s : KState} (hs : Good s) (h : p41InvB B s) (t : Step) :
    p41InvB B (s.step t) := by
  obtain ⟨hB, hUR, hact, hLR⟩ := h
  cases t with
  | east =>
    cases hUR0 : s.UR with
    | nil =>
      obtain ⟨hE, hUL, hUR2, hLR2, -, hnv, -⟩ := stepEast_nil_fields s hUR0
      have hed : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
        rw [edge_def, hE, List.getElem?_append_right (le_refl _)]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · show B ≤ s.stepEast.nv; rw [hnv]; omega
      · intro e he
        change e ∈ s.stepEast.UR at he
        rw [hUR2] at he; simp at he
      · show B ≤ (s.stepEast.edge s.stepEast.active).head
        have : s.stepEast.active = s.E.length := by
          unfold active; rw [hUL]; simp
        rw [this, hed]; exact hB
      · intro e he
        change e ∈ s.stepEast.LR.getLast? at he
        rw [hLR2] at he
        have he2 : e = s.E.length := by simpa using he.symm
        subst he2
        show B ≤ (s.stepEast.edge s.E.length).head
        rw [hed]; exact hB
    | cons e UR' =>
      obtain ⟨-, hUL, hUR2, hLR2, -, hnv, -⟩ := stepEast_cons_fields s e UR' hUR0
      obtain ⟨hends, -⟩ := stepEast_cons_edge hs.inv.wf hUR0
      refine ⟨?_, ?_, ?_, ?_⟩
      · show B ≤ s.stepEast.nv; rw [hnv]; exact hB
      · intro f hf
        change f ∈ s.stepEast.UR at hf
        rw [hUR2] at hf
        change B ≤ (s.stepEast.edge f).tail ∧ B ≤ (s.stepEast.edge f).head
        rw [(hends f).1, (hends f).2]
        exact hUR f (by simp [hUR0, hf])
      · show B ≤ (s.stepEast.edge s.stepEast.active).head
        have : s.stepEast.active = e := by
          unfold active; rw [hUL]; simp
        rw [this, (hends e).2]
        exact (hUR e (by simp [hUR0])).2
      · intro f hf
        change f ∈ s.stepEast.LR.getLast? at hf
        rw [hLR2] at hf
        change B ≤ (s.stepEast.edge f).head
        rw [(hends f).2]
        exact hLR f hf
  | face x y =>
    have hUL := stepFace_UL s x y
    have hlam := face_lam s x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · show B ≤ (s.stepFace x y).nv; rw [stepFace_nv]; omega
    · intro f hf
      change f ∈ (s.stepFace x y).UR at hf
      rw [stepFace_UR] at hf
      change B ≤ ((s.stepFace x y).edge f).tail ∧ B ≤ ((s.stepFace x y).edge f).head
      rcases List.mem_append.1 hf with h1 | h1
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
        have hi' := List.mem_range.1 hi
        rw [face_mR s x y hi']
        refine ⟨by simp only; omega, ?_⟩
        simp only
        split_ifs
        · omega
        · exact hact
      · rw [face_old s x y (hs.inv.wf.lt f (by simp [h1]))]
        exact hUR f h1
    · show B ≤ ((s.stepFace x y).edge (s.stepFace x y).active).head
      have : (s.stepFace x y).active = s.E.length + fm s x := by
        unfold active; rw [hUL]; simp
      rw [this, hlam]
      simp only [faceLam]
      split_ifs
      · omega
      · exact hact
    · intro f hf
      change f ∈ (s.stepFace x y).LR.getLast? at hf
      rw [stepFace_LR] at hf
      change B ≤ ((s.stepFace x y).edge f).head
      rw [face_old s x y (hs.inv.wf.lt f (by
        have := List.mem_of_getLast? hf
        simp [this]))]
      exact hLR f hf

theorem p41InvB_stageN (ζ : ℕ → Step) {B τ : ℕ} (h : p41InvB B (stageN ζ τ)) {k : ℕ} (hk : τ ≤ k) :
    p41InvB B (stageN ζ k) := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => rw [stageN_succ]; exact p41InvB_step (good_stageN ζ k) ih _


theorem p41InvB_east_nil {s : KState} (hs : Good s) (hUR : s.UR = []) : p41InvB s.nv s.stepEast := by
  obtain ⟨hE, hUL, hUR2, hLR2, -, hnv, -⟩ := stepEast_nil_fields s hUR
  have hed : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [edge_def, hE, List.getElem?_append_right (le_refl _)]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s.nv ≤ s.stepEast.nv; rw [hnv]; omega
  · intro e he
    change e ∈ s.stepEast.UR at he
    rw [hUR2] at he; simp at he
  · show s.nv ≤ (s.stepEast.edge s.stepEast.active).head
    have : s.stepEast.active = s.E.length := by
      unfold active; rw [hUL]; simp
    rw [this, hed]
  · intro e he
    change e ∈ s.stepEast.LR.getLast? at he
    rw [hLR2] at he
    have he2 : e = s.E.length := by simpa using he.symm
    subst he2
    show s.nv ≤ (s.stepEast.edge s.E.length).head
    rw [hed]

end KState

theorem p41_exists_strict_min (f : ℕ → ℤ) (hf : ∀ c : ℤ, ∃ n, f n ≤ c) (m : ℕ) :
    ∃ τ, m < τ ∧ ∀ j < τ, f τ < f j := by
  classical
  have hex : ∃ n, ∀ j ≤ m, f n < f j := by
    obtain ⟨n, hn⟩ := hf ((Finset.range (m + 1)).inf' ⟨0, by simp⟩ f - 1)
    refine ⟨n, fun j hj => ?_⟩
    have : (Finset.range (m + 1)).inf' ⟨0, by simp⟩ f ≤ f j :=
      Finset.inf'_le _ (by simp; omega)
    omega
  have hτ : ∀ j ≤ m, f (Nat.find hex) < f j := Nat.find_spec hex
  have hmτ : m < Nat.find hex := by
    by_contra h
    have := hτ (Nat.find hex) (by omega)
    omega
  refine ⟨Nat.find hex, hmτ, fun j hj => ?_⟩
  by_cases hjm : j ≤ m
  · exact hτ j hjm
  · have := Nat.find_min hex hj
    push_neg at this
    obtain ⟨j', hj', hle⟩ := this
    have := hτ j' hj'
    omega

namespace KState

open BipolarBusemann.Internal.Quadrant

/-- **Every vertex is eventually frozen**, when `L` and `R` are unbounded below. -/
theorem p41_exists_fz (ζ : ℕ → Step) (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) {u k0 : ℕ} (hu : u < (stageN ζ k0).nv) :
    ∃ k, p41Fz (stageN ζ k) u := by
  obtain ⟨τ, hτm, hτ⟩ := p41_exists_strict_min (fun n => (ZwalkN ζ n).2) hR (k0 + 1)
  obtain ⟨τ0, rfl⟩ : ∃ τ0, τ = τ0 + 1 := ⟨τ - 1, by omega⟩
  have hsucc := ZwalkN_succ ζ τ0
  have hlt : (ZwalkN ζ (τ0 + 1)).2 < (ZwalkN ζ τ0).2 := hτ τ0 (by omega)
  have hz : ζ τ0 = Step.east := by
    cases h : ζ τ0 with
    | east => rfl
    | face x y =>
      rw [h] at hsucc
      have h2 := congrArg Prod.snd hsucc
      simp [Step.vec] at h2
      omega
  rw [hz] at hsucc
  have h2 : (ZwalkN ζ (τ0 + 1)).2 = (ZwalkN ζ τ0).2 - 1 := by
    have := congrArg Prod.snd hsucc
    simp [Step.vec] at this
    omega
  have hmin : walkMin (fun j => (ZwalkN ζ j).2) τ0 = (ZwalkN ζ τ0).2 := by
    refine walkMin_eq_last τ0 (fun j hj => ?_)
    have : (ZwalkN ζ (τ0 + 1)).2 < (ZwalkN ζ j).2 := hτ j (by omega)
    show (ZwalkN ζ τ0).2 ≤ (ZwalkN ζ j).2
    omega
  have hUR : (stageN ζ τ0).UR = [] := by
    have := (lengths_stageN ζ τ0).2.2
    rw [hmin] at this
    exact List.length_eq_zero_iff.1 (by omega)
  have hτs : stageN ζ (τ0 + 1) = (stageN ζ τ0).stepEast := by
    rw [stageN_succ, hz]; rfl
  have hInv := p41InvB_east_nil (good_stageN ζ τ0) hUR
  rw [← hτs] at hInv
  have hB : u < (stageN ζ τ0).nv :=
    lt_of_lt_of_le hu (nv_stageN_mono ζ (by omega : k0 ≤ τ0))
  -- the next strict minimum of `L`
  obtain ⟨j, hjτ, hj⟩ := p41_exists_strict_min (fun n => (ZwalkN ζ n).1) hL (τ0 + 1)
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
  have hsuccL := ZwalkN_succ ζ j0
  have hLlt : (ZwalkN ζ (j0 + 1)).1 < (ZwalkN ζ j0).1 := hj j0 (by omega)
  obtain ⟨x, y, hxy⟩ : ∃ x y, ζ j0 = Step.face x y := by
    cases h : ζ j0 with
    | east =>
      rw [h] at hsuccL
      have := congrArg Prod.fst hsuccL
      simp [Step.vec] at this
      omega
    | face x y => exact ⟨x, y, rfl⟩
  rw [hxy] at hsuccL
  have hL2 : (ZwalkN ζ (j0 + 1)).1 = (ZwalkN ζ j0).1 - x := by
    have := congrArg Prod.fst hsuccL
    simp [Step.vec] at this
    omega
  have hwm : (ZwalkN ζ (j0 + 1)).1 + 1 ≤ walkMin (fun j => (ZwalkN ζ j).1) j0 := by
    unfold walkMin
    refine Finset.le_inf' _ _ (fun j' hj' => ?_)
    have := hj j' (by simp at hj'; omega)
    omega
  have hULlen := (lengths_stageN ζ j0).2.1
  have hxk : (stageN ζ j0).UL.length ≤ x := by omega
  have hfm : 0 < fm (stageN ζ j0) x := by
    unfold fm faceM; omega
  have hfj : fj (stageN ζ j0) x = 0 := faceM_pos hfm
  have hjs : stageN ζ (j0 + 1) = (stageN ζ j0).stepFace x y := by
    rw [stageN_succ, hxy]; rfl
  have hInvj : p41InvB (stageN ζ τ0).nv (stageN ζ (j0 + 1)) :=
    p41InvB_stageN ζ hInv (by omega)
  refine ⟨j0 + 1, ?_, ?_⟩
  · exact lt_of_lt_of_le hB hInvj.1
  · intro hact
    have hnvj : (stageN ζ τ0).nv ≤ (stageN ζ j0).nv := nv_stageN_mono ζ (by omega)
    have hUL' : (stageN ζ (j0 + 1)).UL = [(stageN ζ j0).E.length + fm (stageN ζ j0) x] := by
      rw [hjs, stepFace_UL, hfj]; simp
    have hlam : (stageN ζ (j0 + 1)).edge ((stageN ζ j0).E.length + fm (stageN ζ j0) x) =
        faceLam (stageN ζ j0).nv (fm (stageN ζ j0) x) y (fu (stageN ζ j0) x) (ft (stageN ζ j0)) := by
      rw [hjs]; exact face_lam _ x y
    have hacte : (stageN ζ (j0 + 1)).active = (stageN ζ j0).E.length + fm (stageN ζ j0) x := by
      unfold active; rw [hUL']; simp
    rcases hact with ⟨e, he, hend⟩ | ⟨e, he, hend⟩ | ⟨e, he, hend⟩
    · rw [hUL'] at he
      simp only [List.mem_singleton] at he
      subst he
      rcases hend with h | h
      · rw [hlam] at h
        simp only [faceLam] at h
        split_ifs at h <;> omega
      · have := hInvj.2.2.1
        rw [hacte] at this
        omega
    · have := (hInvj.2.1 e he)
      rcases hend with h | h <;> omega
    · have := hInvj.2.2.2 e he
      omega

end KState

end BipolarBusemann

end
