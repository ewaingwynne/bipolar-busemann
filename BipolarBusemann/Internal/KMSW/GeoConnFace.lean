module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoConn

/-!
# KMSW procedure: connectedness under `stepFace` and along runs
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem Conn.stepFace {s : KState} (hi : Inv s) (hc : Conn s) (x y : ℕ) : Conn (s.stepFace x y) := by
  have hw := hi.wf
  have hUL0 := hw.ne
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
  have hlen := face_len s x y
  have hUL' := stepFace_UL s x y
  have hUR' := stepFace_UR s x y
  have hLR' := stepFace_LR s x y
  have hLL' := stepFace_LL s x y
  have hfa' := stepFace_faces s x y
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨c0, rest, hdrop⟩ : ∃ c0 rest, s.UL.drop (fj s x) = c0 :: rest :=
    ⟨s.UL[fj s x], s.UL.drop (fj s x + 1), List.drop_eq_getElem_cons hjk⟩
  have hc0lt : c0 < s.E.length := hw.ul_lt c0 (List.mem_of_mem_drop (by rw [hdrop]; simp))
  generalize hmm : fm s x = m at *
  generalize hjj : fj s x = j at *
  generalize s.stepFace x y = s' at *
  generalize hF : faceCycle ((List.range m).map (s.E.length + ·) ++ s.UL.drop j,
      (s.E.length + m) :: (List.range y).map (s.E.length + m + 1 + ·)) = F
  have hcyc' : s'.cycles = s'.outerCycle :: (s.faces.map faceCycle ++ [F]) := by
    simp [cycles, hfa', hF]
  have hFmem : ∀ d, d ∈ F ↔ (∃ a ∈ (List.range m).map (s.E.length + ·) ++ s.UL.drop j, d = 2 * a) ∨
      (∃ a ∈ (s.E.length + m) :: (List.range y).map (s.E.length + m + 1 + ·), d = 2 * a + 1) := by
    intro d; rw [← hF, mem_faceCycle_iff]
  have hOmem : ∀ d, d ∈ s'.outerCycle ↔
      (∃ a ∈ s.UL.take j ++ [s.E.length + m], d = 2 * a) ∨
      (∃ a ∈ (List.range y).map (s.E.length + m + 1 + ·) ++ s.UR, d = 2 * a) ∨
      (∃ a ∈ s.LR, d = 2 * a + 1) ∨
      (∃ a ∈ (List.range m).map (s.E.length + ·) ++ s.LL, d = 2 * a + 1) := by
    intro d; rw [mem_outerCycle_iff, hUL', hUR', hLR', hLL']
  have hz0F : 2 * c0 ∈ F := (hFmem _).mpr (Or.inl ⟨c0, by simp [hdrop], rfl⟩)
  have hlamF : 2 * (s.E.length + m) + 1 ∈ F := (hFmem _).mpr (Or.inr ⟨_, by simp, rfl⟩)
  have hlamO : 2 * (s.E.length + m) ∈ s'.outerCycle := (hOmem _).mpr (Or.inl ⟨_, by simp, rfl⟩)
  have hlamlt : 2 * (s.E.length + m) + 1 < 2 * s'.E.length := by rw [hlen]; omega
  have hubF : ∀ d ∈ F, CR s' d (2 * c0) := fun d hd =>
    Or.inl ⟨F, by rw [hcyc']; simp, hd, hz0F⟩
  have hubO : ∀ d ∈ s'.outerCycle, Relation.ReflTransGen (CR s') d (2 * c0) := by
    intro d hd
    have h1 : CR s' d (2 * (s.E.length + m)) := Or.inl ⟨_, by rw [hcyc']; simp, hd, hlamO⟩
    have h2 : CR s' (2 * (s.E.length + m)) (2 * (s.E.length + m) + 1) :=
      Or.inr ⟨by omega, by omega, (xor1_even _).symm⟩
    exact (Relation.ReflTransGen.single h1).trans ((Relation.ReflTransGen.single h2).trans
      (Relation.ReflTransGen.single (hubF _ hlamF)))
  have hubOld : ∀ d ∈ s.outerCycle, Relation.ReflTransGen (CR s') d (2 * c0) := by
    intro d hd
    rw [mem_outerCycle_iff] at hd
    rcases hd with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have : a ∈ s.UL.take j ∨ a ∈ s.UL.drop j := by
        rw [← List.mem_append, List.take_append_drop]; exact ha
      rcases this with h | h
      · exact hubO _ ((hOmem _).mpr (Or.inl ⟨a, List.mem_append_left _ h, rfl⟩))
      · exact Relation.ReflTransGen.single (hubF _ ((hFmem _).mpr
          (Or.inl ⟨a, List.mem_append_right _ h, rfl⟩)))
    · exact hubO _ ((hOmem _).mpr (Or.inr (Or.inl ⟨a, List.mem_append_right _ ha, rfl⟩)))
    · exact hubO _ ((hOmem _).mpr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))
    · exact hubO _ ((hOmem _).mpr (Or.inr (Or.inr (Or.inr ⟨a, List.mem_append_right _ ha, rfl⟩))))
  refine conn_extend (by rw [hlen]; omega) hc (fun p q h => ?_) (fun d h1 h2 => ?_)
  · rcases h with ⟨l, hl, hp, hq⟩ | ⟨hp, hq, h⟩
    · rw [cycles, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact (hubOld p hp).trans (rtgCR_symm (hubOld q hq))
      · exact Relation.ReflTransGen.single (Or.inl ⟨l, by rw [hcyc']; simp [hl], hp, hq⟩)
    · exact Relation.ReflTransGen.single (Or.inr ⟨by rw [hlen]; omega, by rw [hlen]; omega, h⟩)
  · refine ⟨2 * c0, by omega, ?_⟩
    rw [hlen] at h2
    have hcases : d ∈ s'.outerCycle ∨ d ∈ F := by
      rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
      · by_cases hk1 : k < s.E.length + m
        · right; exact (hFmem _).mpr (Or.inl ⟨k, List.mem_append_left _
            (List.mem_map.mpr ⟨k - s.E.length, List.mem_range.mpr (by omega), by omega⟩), rfl⟩)
        · by_cases hk2 : k = s.E.length + m
          · left; subst hk2; exact hlamO
          · left; exact (hOmem _).mpr (Or.inr (Or.inl ⟨k, List.mem_append_left _
              (List.mem_map.mpr ⟨k - (s.E.length + m + 1), List.mem_range.mpr (by omega), by omega⟩), rfl⟩))
      · by_cases hk1 : k < s.E.length + m
        · left; exact (hOmem _).mpr (Or.inr (Or.inr (Or.inr ⟨k, List.mem_append_left _
            (List.mem_map.mpr ⟨k - s.E.length, List.mem_range.mpr (by omega), by omega⟩), rfl⟩)))
        · right
          by_cases hk2 : k = s.E.length + m
          · subst hk2; exact hlamF
          · exact (hFmem _).mpr (Or.inr ⟨k, List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨k - (s.E.length + m + 1), List.mem_range.mpr (by omega), by omega⟩), rfl⟩)
    rcases hcases with h | h
    · exact hubO d h
    · exact Relation.ReflTransGen.single (hubF d h)

theorem Conn.step {s : KState} (hi : Inv s) (hc : Conn s) (t : Step) : Conn (s.step t) := by
  cases t with
  | east =>
    show Conn s.stepEast
    cases hUR : s.UR with
    | nil => exact Conn.stepEast_nil hi hc hUR
    | cons e UR' => exact Conn.stepEast_cons hi hc hUR
  | face x y => exact Conn.stepFace hi hc x y

theorem conn_runSteps (w : List Step) : Conn (runSteps w) := by
  induction w using List.reverseRecOn with
  | nil => exact Conn.init
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    exact Conn.step (inv_runSteps w) ih t

end KState

end BipolarBusemann

end
