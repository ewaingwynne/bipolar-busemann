module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructIface

/-!
# Shared edges lie on the interface (packet G-ST)

`glue_iface`: along the run `s = stageN (shiftN n ζ) j ⊆ S = stageN ζ (n + j)` there are the embedding `π`, and
parameters `k`, `r` such that `FInv T S k r` holds (interface description and stub flags), every insertion corner is an
`IsIface T k r` dart, and every *shared* edge `π w < |T.E|` (an old edge that is the image of an edge of `s`) lies in
`T.UL.drop k` (the consumed `UL` part, containing the old active edge) or in `T.UR.take r` (the activated stubs).
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open BipolarBusemann.Infrastructure.Walk

theorem FInv.last_old {T S : KState} {k r : ℕ} (h : FInv T S k r) {a : ℕ}
    (ha : S.UL.getLast? = some a) (hal : a < T.E.length) :
    a ∈ T.UL.drop k ∨ a ∈ T.UR.take r := by
  obtain ⟨Y, hY, hYne, hY2⟩ := h.ul
  have : a ∈ Y := by
    rw [hY, List.getLast?_append] at ha
    obtain ⟨b, hb⟩ : ∃ b, Y.getLast? = some b := by
      cases hh : Y.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hh) hYne
      | some b => exact ⟨b, rfl⟩
    rw [hb] at ha
    simp only [Option.some_or] at ha
    rw [← Option.some.inj ha]
    exact List.mem_of_getLast? hb
  rcases hY2 a this with h1 | h1 | h1
  · omega
  · exact Or.inl h1
  · exact Or.inr h1

theorem new_east_img {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s)
    (h : Emb (s.step Step.east) (S.step Step.east) π ψ) {w : ℕ} (hw1 : s.E.length ≤ w)
    (hw2 : w < (s.step Step.east).E.length) : (S.step Step.east).UL.getLast? = some (π w) := by
  obtain ⟨P, hP⟩ := h.ul
  cases hUR : s.UR with
  | cons e UR' =>
    exfalso
    have := (stepEast_cons_edge hs.inv.wf hUR).2.2.1
    have h2 : (s.step Step.east).E.length = s.E.length := this
    omega
  | nil =>
    obtain ⟨hE, hUL, -⟩ := stepEast_nil_fields s hUR
    have hlen : (s.step Step.east).E.length = s.E.length + 1 := by
      change s.stepEast.E.length = _
      rw [hE]; simp
    have hwe : w = s.E.length := by omega
    have hUL' : (s.step Step.east).UL = s.UL ++ [s.E.length] := hUL
    rw [hUL'] at hP
    rw [hP, hwe]
    simp

theorem new_face_img {s S : KState} {x y : ℕ} {π ψ : ℕ → ℕ} (h : Emb (s.stepFace x y) (S.stepFace x y) π ψ)
    {w : ℕ} (hw1 : s.E.length ≤ w) (hw2 : w < (s.stepFace x y).E.length) :
    S.E.length ≤ π w ∨ π w ∈ S.UL.drop (fj S x) := by
  have hrl := emb_last_face h (stepFace_faces s x y) (stepFace_faces S x y)
  have hlen : (s.stepFace x y).E.length = s.E.length + fm s x + 1 + y := face_len s x y
  have hmem : w ∈ ((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x)) ++
      ((s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) := by
    rcases Nat.lt_or_ge w (s.E.length + fm s x) with h4 | h4
    · apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨w - s.E.length, List.mem_range.mpr (by omega), by omega⟩
    · apply List.mem_append_right
      rcases Nat.eq_or_lt_of_le h4 with h5 | h5
      · rw [← h5]; exact List.mem_cons_self ..
      · apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨w - s.E.length - fm s x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hmem' := hmem
  change w ∈ (((List.range (fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (fj s x),
    (s.E.length + fm s x) :: (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) :
      List ℕ × List ℕ).1 ++ (((List.range (fm s x)).map (fun i => s.E.length + i) ++
        s.UL.drop (fj s x), (s.E.length + fm s x) ::
          (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) : List ℕ × List ℕ).2 at hmem'
  have hmI : π w ∈ (List.map π ((List.range (fm s x)).map (fun i => s.E.length + i) ++
        s.UL.drop (fj s x))) ++ List.map π ((s.E.length + fm s x) ::
          (List.range y).map (fun i => s.E.length + fm s x + 1 + i)) := by
    rcases List.mem_append.mp hmem' with h1 | h1
    · exact List.mem_append_left _ (List.mem_map_of_mem h1)
    · exact List.mem_append_right _ (List.mem_map_of_mem h1)
  have hmI' : π w ∈ (mapFace π ((List.range (fm s x)).map (fun i => s.E.length + i) ++
      s.UL.drop (fj s x), (s.E.length + fm s x) ::
        (List.range y).map (fun i => s.E.length + fm s x + 1 + i))).1 ++
      (mapFace π ((List.range (fm s x)).map (fun i => s.E.length + i) ++
      s.UL.drop (fj s x), (s.E.length + fm s x) ::
        (List.range y).map (fun i => s.E.length + fm s x + 1 + i))).2 := hmI
  rw [← hrl] at hmI'
  change π w ∈ ((List.range (fm S x)).map (fun i => S.E.length + i) ++ S.UL.drop (fj S x)) ++
    ((S.E.length + fm S x) :: (List.range y).map (fun i => S.E.length + fm S x + 1 + i)) at hmI'
  rcases List.mem_append.mp hmI' with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · left
      obtain ⟨i, -, hi⟩ := List.mem_map.mp h2
      omega
    · exact Or.inr h2
  · left
    rcases List.mem_cons.mp h1 with h2 | h2
    · omega
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h2
      omega

theorem glue_iface (ζ : ℕ → Step) (n : ℕ) :
    ∀ j, ∃ (π ψ : ℕ → ℕ) (k r : ℕ),
      EmbV (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ψ ∧
      Cover (stageN ζ n) (stageN (shiftN n ζ) j) (stageN ζ (n + j)) π ∧
      FInv (stageN ζ n) (stageN ζ (n + j)) k r ∧
      (∀ d, InsCorner (stageN ζ n) (stageN ζ (n + j)) d → IsIface (stageN ζ n) k r d) ∧
      (∀ w, w < (stageN (shiftN n ζ) j).E.length → π w < (stageN ζ n).E.length →
        π w ∈ (stageN ζ n).UL.drop k ∨ π w ∈ (stageN ζ n).UR.take r) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨k, hk⟩ := FInv.init (good_stageN ζ n)
    refine ⟨_, _, k, 0, EmbV.init (good_stageN ζ n), Cover.init _, hk, fun d hd => absurd rfl hd.2, ?_⟩
    intro w hw hlt
    have hlast : (stageN ζ n).UL.getLast? = some (stageN ζ n).active := by
      unfold active
      rw [List.getLast?_eq_getLast_of_ne_nil (good_stageN ζ n).inv.wf.ne]; rfl
    have := hk.last_old hlast hlt
    simpa using this
  | succ j ih =>
    obtain ⟨π, ψ, k, r, hE, hC, hF, hI, hSh⟩ := ih
    have hs := good_stageN (shiftN n ζ) j
    have hS := good_stageN ζ (n + j)
    have hT := good_stageN ζ n
    have hle := stageN_E_mono ζ (Nat.le_add_right n j)
    obtain ⟨π', ψ', hE', hold⟩ := EmbV.step hs hS hE (shiftN n ζ j)
    obtain ⟨k', r', hF', hk, hr, hout, hcons⟩ := FInv.step hT hS hle hF (shiftN n ζ j)
    have e1 : stageN ζ (n + (j + 1)) = (stageN ζ (n + j)).step (shiftN n ζ j) := rfl
    have e2 : stageN (shiftN n ζ) (j + 1) = (stageN (shiftN n ζ) j).step (shiftN n ζ j) := rfl
    have hC' := Cover.step hs hS (shiftN n ζ j) hC hE'.emb hold
    have hoc : ∀ d, InsCorner (stageN ζ n) ((stageN ζ (n + j)).step (shiftN n ζ j)) d →
        IsIface (stageN ζ n) k' r' d := by
      intro d hd
      by_cases hdo : d ∈ outStep (stageN ζ (n + j)) (shiftN n ζ j)
      · exact hout d hd.1 hdo
      · have hdS : d < 2 * (stageN ζ (n + j)).E.length := by have := hd.1; omega
        have := leftNb_step_agree hS (shiftN n ζ j) hdS hdo
        exact (hI d ⟨hd.1, by rw [← this]; exact hd.2⟩).mono hk hr hF'.hr
    have hOld : ∀ w, w < (stageN (shiftN n ζ) j).E.length → π w < (stageN ζ n).E.length →
        π' w ∈ (stageN ζ n).UL.drop k' ∨ π' w ∈ (stageN ζ n).UR.take r' := by
      intro w hw hlt
      rw [hold w hw]
      rcases hSh w hw hlt with h1 | h1
      · exact Or.inl (mem_drop_mono hk h1)
      · exact Or.inr ((List.take_sublist_take_left hr).subset h1)
    rw [e1, e2]
    generalize shiftN n ζ j = t at hE' hF' hoc hcons hC' hold
    refine ⟨π', ψ', k', r', hE', hC', hF', hoc, ?_⟩
    intro w hw hlt
    by_cases hwo : w < (stageN (shiftN n ζ) j).E.length
    · exact hOld w hwo (by rw [hold w hwo] at hlt; exact hlt)
    · have hw1 : (stageN (shiftN n ζ) j).E.length ≤ w := by omega
      cases t with
      | east =>
        have := new_east_img hs hE'.emb hw1 hw
        exact (hF'.last_old this hlt).imp id id
      | face x y =>
        rcases new_face_img (x := x) (y := y) hE'.emb hw1 hw with h1 | h1
        · omega
        · exact hcons x y rfl _ h1 hlt

end KState

end BipolarBusemann

end
