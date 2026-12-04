module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructAgree
public import BipolarBusemann.Internal.Section4.HalfPlaneInj
public import BipolarBusemann.Internal.KMSW.QIsQ

/-!
# The top darts of a stage and the insertion corners (packet G-ST, part 2)

`IsTop T d`: `d` is a forward `UL` dart, a forward `UR` dart, or the reverse `2 f + 1` of the last `LR` edge `f`
of `T`.  These darts lie on the outer cycle of `T` and have pairwise distinct vertices
(`IsTop.vt_inj`).

`JInv T S`: the old edges that sit on `UL`/`UR`/`LR` of the later state `S` are old boundary edges of `T`
(an old edge on `UL` of `S` is an old `UL` edge or an old `UR` stub that has been activated, an old edge on `UR` of `S`
is an old stub, and `LR S = LR T ++ new edges`).  It is preserved by a step.

`leftNb_stageN_eq_of_not_top`: along `stageN ζ n ≤ stageN ζ (n + j)` the rotation of an old dart outside
`IsTop (stageN ζ n)` is unchanged.  So the *insertion corners* (old darts whose rotation successor changes) are top
darts of `T`, hence outer-cycle corners (b) and at most one per vertex (a).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- the last edge of `LR` (`0` if empty) -/
def lastLR (S : KState) : ℕ := S.LR.getLast?.getD 0

/-- top darts of a state -/
def IsTop (T : KState) (d : ℕ) : Prop :=
  (∃ e ∈ T.UL, d = 2 * e) ∨ (∃ e ∈ T.UR, d = 2 * e) ∨ d = 2 * lastLR T + 1

theorem qHead_nil {S : KState} (hUR : S.UR = []) (hLR : S.LR ≠ []) : qHead S = 2 * lastLR S + 1 := by
  obtain ⟨Z, zl, hZ⟩ : ∃ Z zl, S.LR = Z ++ [zl] :=
    ⟨S.LR.dropLast, S.LR.getLast hLR, (List.dropLast_append_getLast hLR).symm⟩
  simp [qHead, lastLR, hUR, hZ]

theorem qHead_cons {S : KState} {e : ℕ} {R : List ℕ} (hUR : S.UR = e :: R) : qHead S = 2 * e := by
  simp [qHead, hUR]

theorem cHead_mem {S : KState} (hS : Good S) (x : ℕ) : ∃ e ∈ S.UL, cHead S x = 2 * e := by
  have hk : 0 < S.UL.length := List.length_pos_of_ne_nil hS.inv.wf.ne
  have hj : fj S x < S.UL.length := faceJ_lt x hk
  refine ⟨S.UL[fj S x], List.getElem_mem hj, ?_⟩
  rw [cHead, List.drop_eq_getElem_cons hj]
  rfl

/-- the boundary invariant relating a later state `S` to an earlier state `T` -/
structure JInv (T S : KState) : Prop where
  ul : ∀ e ∈ S.UL, e < T.E.length → e ∈ T.UL ∨ e ∈ T.UR
  ur : ∀ e ∈ S.UR, e < T.E.length → e ∈ T.UR
  lr : ∃ X, S.LR = T.LR ++ X ∧ ∀ e ∈ X, T.E.length ≤ e

theorem JInv.refl (T : KState) : JInv T T :=
  ⟨fun e he _ => Or.inl he, fun e he _ => he, ⟨[], by simp, by simp⟩⟩

theorem JInv.step {T S : KState} (hS : Good S) (hle : T.E.length ≤ S.E.length) (h : JInv T S) (t : Step) :
    JInv T (S.step t) := by
  have hw := hS.inv.wf
  cases t with
  | east =>
    show JInv T S.stepEast
    cases hUR : S.UR with
    | cons e UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields S e UR' hUR
      refine ⟨?_, ?_, ?_⟩
      · intro f hf hft
        rw [hUL] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact h.ul f hf hft
        · have : f = e := by simpa using hf
          subst this
          exact Or.inr (h.ur f (by rw [hUR]; simp) hft)
      · intro f hf hft
        rw [hUR'] at hf
        exact h.ur f (by rw [hUR]; simp [hf]) hft
      · rw [hLR]; exact h.lr
    | nil =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields S hUR
      refine ⟨?_, ?_, ?_⟩
      · intro f hf hft
        rw [hUL] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact h.ul f hf hft
        · have : f = S.E.length := by simpa using hf
          omega
      · intro f hf; rw [hUR'] at hf; simp at hf
      · obtain ⟨X, hX, hX2⟩ := h.lr
        refine ⟨X ++ [S.E.length], by rw [hLR, hX]; simp, ?_⟩
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact hX2 f hf
        · have : f = S.E.length := by simpa using hf
          omega
  | face x y =>
    show JInv T (S.stepFace x y)
    refine ⟨?_, ?_, ?_⟩
    · intro f hf hft
      rw [stepFace_UL] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact h.ul f (List.mem_of_mem_take hf) hft
      · have : f = S.E.length + fm S x := by simpa using hf
        omega
    · intro f hf hft
      rw [stepFace_UR] at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp hf
        omega
      · exact h.ur f hf hft
    · rw [stepFace_LR]; exact h.lr

theorem jinv_stageN (ζ : ℕ → Step) (n j : ℕ) : JInv (stageN ζ n) (stageN ζ (n + j)) := by
  induction j with
  | zero => exact JInv.refl _
  | succ j ih =>
    have := ih.step (good_stageN ζ (n + j)) (stageN_E_mono ζ (Nat.le_add_right n j)) (ζ (n + j))
    exact this

/-- the old corner darts of one step are top darts of the earlier state -/
theorem outStep_old_top {T S : KState} (hS : Good S) (h : JInv T S) (t : Step) {d : ℕ}
    (hd : d < 2 * T.E.length) (hdo : d ∈ outStep S t) : IsTop T d := by
  have hlr : S.LR ≠ [] := hS.inv.lrne
  have hq : ∀ d, d = qHead S → d < 2 * T.E.length → IsTop T d := by
    intro d hdq hdt
    cases hUR : S.UR with
    | cons e R =>
      rw [qHead_cons hUR] at hdq
      refine Or.inr (Or.inl ⟨e, h.ur e (by rw [hUR]; simp) (by omega), hdq⟩)
    | nil =>
      rw [qHead_nil hUR hlr] at hdq
      obtain ⟨X, hX, hX2⟩ := h.lr
      refine Or.inr (Or.inr ?_)
      rw [hdq]
      have : lastLR S = lastLR T := by
        by_contra hne
        have hmem : lastLR S ∈ X := by
          unfold lastLR at hne ⊢
          rw [hX] at hne ⊢
          cases X using List.reverseRecOn with
          | nil => simp at hne
          | append_singleton X' a _ => simp
        have := hX2 _ hmem
        omega
      rw [this]
  cases t with
  | east =>
    simp only [outStep] at hdo
    split_ifs at hdo with hUR
    · exact hq d (Set.mem_singleton_iff.mp hdo) hd
    · exact absurd hdo (Set.notMem_empty _)
  | face x y =>
    simp only [outStep, Set.mem_insert_iff, Set.mem_singleton_iff] at hdo
    rcases hdo with hdc | hdq
    · obtain ⟨e, he, hce⟩ := cHead_mem hS x
      have hel : e < T.E.length := by omega
      have hde : d = 2 * e := hdc.trans hce
      rcases h.ul e he hel with h1 | h1
      · exact Or.inl ⟨e, h1, hde⟩
      · exact Or.inr (Or.inl ⟨e, h1, hde⟩)
    · exact hq d hdq hd

end KState

end BipolarBusemann

end
