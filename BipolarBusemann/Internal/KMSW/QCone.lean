module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QIsQMain
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Frozen.KMSW.IsConeWalk

/-!
# Invariant I9 along runs, and the cone corollary (packet K4a)

* `isQ_kmapQ_runSteps`: `kmapQ (runSteps w) ∈ Q` for every list of steps (invariant I9);
* `isQ_kmapQ_init`: the satisfiability lemma (the initial marked map is in `Q`);
* `isFinal_kmapQ_cone`: for a cone walk `w : ConeWalk n ℓ r` the marked map of `runSteps w` is final
  (`UR = LL = []`, i.e. an honest bipolar map), with `|UL| = ℓ`, `|LR| = r`, `|E| = n`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Invariant I9: the marked map of every stage of the procedure lies in `Q`. -/
theorem isQ_kmapQ_runSteps (w : List Step) :
    (kmapQ (runSteps w) (good_runSteps w)).IsQ :=
  isQ_kmapQ (good_runSteps w) (qExtra_runSteps w)

/-- Non-vacuity of `IsQ`: the marked map of the initial stage lies in `Q`. -/
theorem isQ_kmapQ_init : (kmapQ KState.init Good.init).IsQ :=
  isQ_kmapQ Good.init QExtra.init

theorem step_count (s : KState) (t : Step) :
    (s.step t).E.length + s.UR.length + s.LL.length =
      s.E.length + (s.step t).UR.length + (s.step t).LL.length + 1 := by
  cases t with
  | east =>
    show s.stepEast.E.length + s.UR.length + s.LL.length =
      s.E.length + s.stepEast.UR.length + s.stepEast.LL.length + 1
    cases hUR : s.UR with
    | nil =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
      simp only [hE, hUR', hLL, List.length_append, List.length_singleton, List.length_nil]
      omega
    | cons e UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
      simp only [hE, hUR', hLL, List.length_set, List.length_cons]
      omega
  | face x y =>
    show (s.stepFace x y).E.length + s.UR.length + s.LL.length =
      s.E.length + (s.stepFace x y).UR.length + (s.stepFace x y).LL.length + 1
    rw [face_len, stepFace_UR, stepFace_LL]
    simp
    omega

theorem count_runSteps (w : List Step) :
    (runSteps w).E.length =
      (runSteps w).UR.length + (runSteps w).LL.length + w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [runSteps, KState.init]
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    have := step_count (runSteps w) t
    simp only [List.length_append, List.length_singleton]
    omega

theorem walkMin_eq_of_le {f : ℕ → ℤ} {n : ℕ} {c : ℤ} (hge : ∀ j ≤ n, c ≤ f j) {k : ℕ} (hk : k ≤ n)
    (hk' : f k = c) : walkMin f n = c := by
  apply le_antisymm
  · rw [← hk']; exact Finset.inf'_le _ (by simp; omega)
  · apply Finset.le_inf'
    intro j hj
    exact hge j (by simpa [Nat.lt_succ_iff] using hj)

/-- **Cone corollary of I9**: for a cone walk the marked map of the final stage is final. -/
theorem isFinal_kmapQ_cone {n ℓ r : ℕ} (w : ConeWalk n ℓ r) :
    (kmapQ (runSteps w.1) (good_runSteps w.1)).IsFinal ∧
      (kmapQ (runSteps w.1) (good_runSteps w.1)).UL.length = ℓ ∧
      (kmapQ (runSteps w.1) (good_runSteps w.1)).LR.length = r ∧
      (runSteps w.1).E.length = n := by
  obtain ⟨w, hn, hend, hcone⟩ := w
  have hlen := lemma_2_7_lengths_list w
  obtain ⟨hLL, hLR, hUL, hUR⟩ := hlen
  have hL : ∀ j ≤ w.length, 0 ≤ Lw w j := fun j hj => (hcone j hj).1
  have hR : ∀ j ≤ w.length, 1 - (r : ℤ) ≤ Rw w j := fun j hj => (hcone j hj).2
  have hLend : Lw w w.length = (ℓ : ℤ) - 1 := by simp [Lw, hend]
  have hRend : Rw w w.length = 1 - (r : ℤ) := by simp [Rw, hend]
  have hmL : walkMin (Lw w) w.length = 0 :=
    walkMin_eq_of_le hL (Nat.zero_le _) (Lw_zero w)
  have hmR : walkMin (Rw w) w.length = 1 - (r : ℤ) :=
    walkMin_eq_of_le hR le_rfl hRend
  rw [hmL] at hLL hUL
  rw [hmR] at hLR hUR
  have hLL0 : (runSteps w).LL = [] := by
    apply List.eq_nil_of_length_eq_zero; omega
  have hUR0 : (runSteps w).UR = [] := by
    apply List.eq_nil_of_length_eq_zero; omega
  have hcount := count_runSteps w
  have hE : (runSteps w).E.length = n := by
    rw [hLL0, hUR0] at hcount; simp at hcount; omega
  refine ⟨⟨isQ_kmapQ_runSteps w, ?_, ?_⟩, ?_, ?_, hE⟩
  · simp [fwdList, hUR0]
  · simp [fwdList, hLL0]
  · simp only [kmapQ_UL, fwdList, List.length_map]; omega
  · simp only [kmapQ_LR, fwdList, List.length_map]; omega

end KState

end BipolarBusemann

end
