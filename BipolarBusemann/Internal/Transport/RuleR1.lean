module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleFaceRules

/-!
# Rule R1 (step recovery) as an invariant of KMSW stages (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem ff_root_val (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length) :
    (ffMap s h r hr).root.1 = 2 * r := rfl

theorem ff_p_val (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length) :
    ((ffMap s h r hr).edgeInv (ffMap s h r hr).root).1 = 2 * r + 1 := by
  show ((alphaPerm s.E.length) ⟨2 * r, _⟩).1 = _
  rw [alphaPerm_val, xor1_even]

theorem ff_tail_iff (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length)
    (d : Fin (2 * s.E.length)) : (ffMap s h r hr).tail d = true ↔ d.1 % 2 = 0 := by
  show decide _ = true ↔ _
  simp

theorem ff_tail_false_iff (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length)
    (d : Fin (2 * s.E.length)) : (ffMap s h r hr).tail d = false ↔ d.1 % 2 = 1 := by
  rw [← Bool.not_eq_true, ff_tail_iff]; omega

theorem ff_tail_root (s : KState) (h : Good s) (r : ℕ) (hr : r < s.E.length) :
    (ffMap s h r hr).tail (ffMap s h r hr).root = true := by
  rw [ff_tail_iff, ff_root_val]; omega

theorem rl_faceCycle_filter (rl : List ℕ × List ℕ) :
    ((faceCycle rl).filter (fun v => decide (v % 2 = 0))).length = rl.1.length ∧
    ((faceCycle rl).filter (fun v => decide (v % 2 = 1))).length = rl.2.length := by
  unfold faceCycle
  simp [List.filter_append, List.filter_map, Function.comp_def, Nat.add_mod]

theorem rl_face_mem_cycles {s : KState} {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) :
    faceCycle rl ∈ s.cycles := by
  simp only [cycles, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨rl, hrl, rfl⟩)

/-- R1, east case. -/
theorem rl_step_east {s : KState} (h : Good s) {r : ℕ} (hr : r < s.E.length)
    (hodd : ∃ z, s.phi? (2 * r + 1) = some (2 * z + 1)) :
    Rule.step (ffMap s h r hr) = some Step.east := by
  obtain ⟨z, hz⟩ := hodd
  have h2 : (ffMap s h r hr).tail ((ffMap s h r hr).phiPerm ((ffMap s h r hr).edgeInv
      (ffMap s h r hr).root)) = false := by
    rw [ff_tail_false_iff, ffMap_phiPerm_val, ff_p_val, hz]
    simp [Nat.add_mod]
  simp only [Rule.step, ff_tail_root, h2]
  simp

/-- R1, face case: the root is the active edge of the recorded face `rl` of type `(y+1, x+1)`. -/
theorem rl_step_face {s : KState} (h : Good s) {r : ℕ} (hr : r < s.E.length)
    {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces) {x y : ℕ} (hhd : rl.2.head? = some r)
    (h1 : rl.1.length = x + 1) (h2 : rl.2.length = y + 1) :
    Rule.step (ffMap s h r hr) = some (Step.face x y) := by
  have hnd := h.perm.nodup_iff.mpr List.nodup_range
  have hcm := rl_face_mem_cycles hrl
  have hnodc : (faceCycle rl).Nodup := (List.nodup_flatten.mp hnd).1 _ hcm
  obtain ⟨ms, hms⟩ : ∃ ms, rl.2 = r :: ms := by
    cases hh : rl.2 with
    | nil => simp [hh] at hhd
    | cons a l => rw [hh] at hhd; simp at hhd; exact ⟨l, by rw [hhd]⟩
  obtain ⟨a, F1, hF1⟩ : ∃ a F1, rl.1 = a :: F1 := by
    cases hh : rl.1 with
    | nil => simp [hh] at h1
    | cons a l => exact ⟨a, l, rfl⟩
  have hcyc : faceCycle rl = (2 * a) :: (F1.map (2 * ·) ++ ms.reverse.map (2 * · + 1)) ++
      [2 * r + 1] := by
    unfold faceCycle; rw [hF1, hms]; simp
  have hpmem : 2 * r + 1 ∈ faceCycle rl := by rw [hcyc]; simp
  have hphi : s.phi? (2 * r + 1) = some (2 * a) := by
    rw [rl_phi?_of_mem hnd hcm hpmem, CycPart.rl_nxt_last hnodc hcyc]
  have h3 : (ffMap s h r hr).tail ((ffMap s h r hr).phiPerm ((ffMap s h r hr).edgeInv
      (ffMap s h r hr).root)) = true := by
    rw [ff_tail_iff, ffMap_phiPerm_val, ff_p_val, hphi]; simp
  have hpv : ((ffMap s h r hr).edgeInv (ffMap s h r hr).root).1 ∈ faceCycle rl := by
    rw [ff_p_val]; exact hpmem
  obtain ⟨hf, hb⟩ := rl_faceCycle_filter rl
  have hnf := rl_card_face h hcm r hr hpv (fun v => v % 2 = 0)
    (fun d => (ffMap s h r hr).phiPerm.SameCycle ((ffMap s h r hr).edgeInv (ffMap s h r hr).root) d ∧
      (ffMap s h r hr).tail d = true) (fun d => by rw [ff_tail_iff])
  have hnb := rl_card_face h hcm r hr hpv (fun v => v % 2 = 1)
    (fun d => (ffMap s h r hr).phiPerm.SameCycle ((ffMap s h r hr).edgeInv (ffMap s h r hr).root) d ∧
      (ffMap s h r hr).tail d = false) (fun d => by rw [ff_tail_false_iff])
  simp only [Rule.step, ff_tail_root, h3]
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [hnf, hnb, hf, hb, h1, h2]
  simp

theorem rl_faces_step (s : KState) (t : Step) {rl : List ℕ × List ℕ} (h : rl ∈ s.faces) :
    rl ∈ (s.step t).faces := by
  cases t with
  | east =>
    show rl ∈ s.stepEast.faces
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.2.2]; exact h
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.2.2]; exact h
  | face x y =>
    show rl ∈ (s.stepFace x y).faces
    rw [stepFace_faces]; exact List.mem_append_left _ h

/-- The recorded face created by the face step `ζ n = (-x, y)`. -/
theorem rl_faceAt_stageN (ζ : ℕ → Step) {n x y : ℕ} (hn : ζ n = Step.face x y) :
    ∀ k, n + 1 ≤ k → ∃ rl ∈ (stageN ζ k).faces, rl.2.head? = some (lamId ζ (n + 1)) ∧
      rl.1.length = x + 1 ∧ rl.2.length = y + 1 ∧ rl.1.getLast? = some (lamId ζ n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hg := good_stageN ζ n
    have hk0 : 0 < (stageN ζ n).UL.length := List.length_pos_iff.mpr hg.inv.wf.ne
    have hjl : fj (stageN ζ n) x < (stageN ζ n).UL.length := faceJ_lt x hk0
    have hst : stageN ζ (n + 1) = (stageN ζ n).stepFace x y := by
      rw [stageN_succ, hn]; rfl
    rw [hst]
    refine ⟨_, by rw [stepFace_faces]; exact List.mem_append_right _ (List.mem_singleton_self _),
      ?_, ?_, ?_, ?_⟩
    · have : lamId ζ (n + 1) = (stageN ζ n).E.length + fm (stageN ζ n) x := by
        show (stageN ζ (n + 1)).active = _
        rw [hst, active_stepFace]
      simp [this]
    · simp only [List.length_append, List.length_map, List.length_range, List.length_drop]
      unfold fj fm faceJ faceM; omega
    · simp
    · have hne : (stageN ζ n).UL.drop (fj (stageN ζ n) x) ≠ [] := by
        intro hh; have := List.drop_eq_nil_iff.mp hh; omega
      rw [List.getLast?_append_of_ne_nil _ hne, rl_drop_last hg.inv hjl]
      rfl
  | succ k hk ih =>
    obtain ⟨rl, hrl, h⟩ := ih
    exact ⟨rl, rl_faces_step _ _ hrl, h⟩

/-- **R1 as a stage invariant** (`ζ`-indexed): the edge `λ_j`, `0 < j < k`, of the stage `stageN ζ k`
has the step `ζ (j - 1)`. -/
theorem rule_step_stageN (ζ : ℕ → Step) {j k : ℕ} (hj : 0 < j) (hk : j < k) :
    Rule.step (ffMap (stageN ζ k) (good_stageN ζ k) (lamId ζ j)
      (lt_of_lt_of_le (lamId_lt ζ j) (stageN_E_mono ζ hk.le))) = some (ζ (j - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  cases hn : ζ n with
  | east =>
    obtain ⟨F, fl, _, _, _, _, _, hz⟩ := BI_stageN ζ hn k (by omega)
    exact rl_step_east _ _ hz
  | face x y =>
    obtain ⟨rl, hrl, h1, h2, h3, _⟩ := rl_faceAt_stageN ζ hn k (by omega)
    exact rl_step_face _ _ hrl h1 h2 h3

end KState

end BipolarBusemann

end
