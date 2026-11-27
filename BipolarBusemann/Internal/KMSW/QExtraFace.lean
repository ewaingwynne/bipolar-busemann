module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QExtra

/-!
# Extra list-level invariants for `Q`: the face step (packet K4a)

Preservation of `QExtra` under `KState.stepFace`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Everything about one face step that the extra invariants need, in terms of the abbreviations
`m = fm s x`, `u = fu s x`, `told = ft s`. -/
structure FaceData (s : KState) (x y : ℕ) : Prop where
  hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f
  hnR : ∀ i, i < fm s x → (s.stepFace x y).edge (s.E.length + i) =
      ⟨s.nv + i, if i + 1 < fm s x then s.nv + i + 1 else fu s x, true⟩
  hlamE : (s.stepFace x y).edge (s.E.length + fm s x) =
      ⟨if 0 < fm s x then s.nv else fu s x, if 0 < y then s.nv + fm s x else ft s, false⟩
  hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + fm s x + 1 + i) =
      ⟨s.nv + fm s x + i, if i + 1 < y then s.nv + fm s x + i + 1 else ft s, true⟩

theorem faceData (s : KState) (x y : ℕ) : FaceData s x y :=
  ⟨fun f hf => face_old s x y hf, fun i hi => face_nR s x y hi,
    by rw [face_lam]; rfl, fun i hi => face_mR s x y hi⟩

theorem fu_eq (s : KState) (x : ℕ) :
    fu s x = (s.edge ((s.UL.drop (fj s x)).headD 0)).tail := rfl

theorem fu_of_pos {s : KState} {x : ℕ} (h : 0 < fm s x) : fu s x = a0 s := by
  have : fj s x = 0 := faceM_pos h
  rw [fu_eq, this]; rfl

theorem a0_stepFace {s : KState} (hi : Inv s) (x y : ℕ) :
    a0 (s.stepFace x y) = if 0 < fm s x then s.nv else a0 s := by
  have hw := hi.wf
  obtain ⟨hold, hnR, hlamE, hmR⟩ := faceData s x y
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hw.ne
  unfold a0
  rw [stepFace_UL]
  by_cases hm : 0 < fm s x
  · have hj : fj s x = 0 := faceM_pos hm
    rw [hj]
    simp only [List.take_zero, List.nil_append, List.headD_cons, hlamE, hm, if_true]
  · simp only [hm, if_false]
    by_cases hj : fj s x = 0
    · rw [hj]
      simp only [List.take_zero, List.nil_append, List.headD_cons, hlamE, hm, if_false]
      rw [fu_eq, hj]; rfl
    · obtain ⟨j', hj'⟩ : ∃ j', fj s x = j' + 1 := ⟨fj s x - 1, by omega⟩
      rw [hj', hl]
      simp only [List.take_succ_cons, List.cons_append, List.headD_cons]
      rw [hold _ (hw.ul_lt c (by simp [hl]))]

theorem ssV_stepFace {s : KState} (hi : Inv s) (x y : ℕ) :
    ssV (s.stepFace x y) = (List.range (fm s x)).map (s.nv + ·) ++ ssV s := by
  have hw := hi.wf
  obtain ⟨hold, hnR, hlamE, hmR⟩ := faceData s x y
  rw [ssV_eq, a0_stepFace hi, stepFace_LL, List.map_append, List.map_map]
  have hLLold : s.LL.map (fun e => ((s.stepFace x y).edge e).head) =
      s.LL.map (fun e => (s.edge e).head) := by
    apply List.map_congr_left
    intro e he
    rw [hold e (hw.ll_lt e he)]
  by_cases hm : 0 < fm s x
  · simp only [hm, if_true]
    have hnR' : (List.map ((fun e => ((s.stepFace x y).edge e).head) ∘ fun i => s.E.length + i)
        (List.range (fm s x))) =
        (List.range (fm s x)).map (fun i => if i + 1 < fm s x then s.nv + i + 1 else fu s x) := by
      apply List.map_congr_left
      intro i hi'
      have := hnR i (List.mem_range.mp hi')
      simp only [Function.comp_apply]
      rw [this]
    rw [hnR', hLLold, ssV_eq, ← fu_of_pos hm]
    have := blk_shift s.nv (fm s x) (fu s x) hm
    rw [← List.cons_append, this]
    simp
  · have : fm s x = 0 := by omega
    rw [this]
    simp only [List.range_zero, List.map_nil, List.nil_append, Nat.lt_irrefl, if_false]
    rw [hLLold, ssV_eq]

theorem urV_stepFace {s : KState} (hi : Inv s) (x y : ℕ) :
    urV (s.stepFace x y) = (List.range y).map (s.nv + fm s x + ·) ++ urV s := by
  have hw := hi.wf
  obtain ⟨hold, hnR, hlamE, hmR⟩ := faceData s x y
  have hact : (s.stepFace x y).active = s.E.length + fm s x := by simp [active, stepFace_UL]
  have hURold : s.UR.map (fun e => ((s.stepFace x y).edge e).head) =
      s.UR.map (fun e => (s.edge e).head) := by
    apply List.map_congr_left
    intro e he
    rw [hold e (hw.ur_lt e he)]
  have hurV : urV (s.stepFace x y) = ((s.stepFace x y).edge (s.E.length + fm s x)).head ::
      (((List.range y).map (fun i => ((s.stepFace x y).edge (s.E.length + fm s x + 1 + i)).head)) ++
        s.UR.map (fun e => ((s.stepFace x y).edge e).head)) := by
    simp [urV, hact, stepFace_UR, List.map_map, Function.comp_def]
  rw [hurV, hlamE, hURold]
  by_cases hy : 0 < y
  · simp only [hy, if_true]
    have h1 : (List.range y).map (fun i => ((s.stepFace x y).edge (s.E.length + fm s x + 1 + i)).head) =
        (List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) := by
      apply List.map_congr_left
      intro i hi'
      rw [hmR i (List.mem_range.mp hi')]
    rw [h1, ← List.cons_append, blk_shift (s.nv + fm s x) y (ft s) hy]
    simp [urV, ft]
  · have : y = 0 := by omega
    subst this
    simp [urV, ft]

theorem tz_stepFace {s : KState} (hi : Inv s) (x y : ℕ) : tz (s.stepFace x y) = tz s := by
  unfold tz
  rw [urV_stepFace hi, List.getLast?_append_of_ne_nil]
  simp [urV]

theorem QExtra.stepFace {s : KState} (hi : Inv s) (hq : QExtra s) (x y : ℕ) :
    QExtra (s.stepFace x y) := by
  have hw := hi.wf
  obtain ⟨hold, hnR, hlamE, hmR⟩ := faceData s x y
  have hlen := face_len s x y
  have hnv' := stepFace_nv s x y
  have hssV := ssV_stepFace hi x y
  have ha0 := a0_stepFace hi x y
  have htz := tz_stepFace hi x y
  refine ⟨?_, ?_, ?_⟩
  · rw [hssV]
    rw [List.nodup_append]
    refine ⟨?_, hq.ssnd, ?_⟩
    · exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
    · intro a ha b hb hab
      subst hab
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      have := hw.ssV_lt _ hb
      omega
  · intro v hv hne
    rw [hnv'] at hv
    rw [ha0] at hne
    by_cases hvo : v < s.nv
    · by_cases hv0 : v = a0 s
      · -- then `m > 0` and `v = u` is the head of the last new lower-left edge
        have hm : 0 < fm s x := by
          by_contra hm
          exact hne (by simp [hm, hv0])
        refine ⟨s.E.length + (fm s x - 1), by omega, ?_⟩
        rw [hnR _ (by omega)]
        simp only [show ¬ (fm s x - 1 + 1 < fm s x) by omega, if_false]
        rw [fu_of_pos hm, hv0]
      · obtain ⟨f, hf, hfv⟩ := hq.inc v hvo hv0
        exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩
    · -- a fresh vertex `nv + i`
      obtain ⟨i, rfl⟩ : ∃ i, v = s.nv + i := ⟨v - s.nv, by omega⟩
      by_cases hi1 : i < fm s x
      · have hi0 : i ≠ 0 := by
          rintro rfl
          exact hne (by simp [hi1])
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        refine ⟨s.E.length + k, by omega, ?_⟩
        rw [hnR k (by omega)]
        simp only [show k + 1 < fm s x from hi1, if_true]
        omega
      · obtain ⟨k, hk⟩ : ∃ k, i = fm s x + k := ⟨i - fm s x, by omega⟩
        have hky : k < y := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · refine ⟨s.E.length + fm s x, by omega, ?_⟩
          rw [hlamE]
          simp only [hky, if_true]
          omega
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine ⟨s.E.length + fm s x + 1 + k', by omega, ?_⟩
          rw [hmR k' (by omega)]
          simp only [show k' + 1 < y from hky, if_true]
          omega
  · intro v hv hne
    rw [hnv'] at hv
    rw [htz] at hne
    by_cases hvo : v < s.nv
    · obtain ⟨f, hf, hfv⟩ := hq.out v hvo hne
      exact ⟨f, by omega, by rw [hold f hf]; exact hfv⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = s.nv + i := ⟨v - s.nv, by omega⟩
      by_cases hi1 : i < fm s x
      · refine ⟨s.E.length + i, by omega, ?_⟩
        rw [hnR i hi1]
      · obtain ⟨k, hk⟩ : ∃ k, i = fm s x + k := ⟨i - fm s x, by omega⟩
        have hky : k < y := by omega
        refine ⟨s.E.length + fm s x + 1 + k, by omega, ?_⟩
        rw [hmR k hky]
        simp only
        omega

theorem QExtra.step {s : KState} (hi : Inv s) (hq : QExtra s) (t : Step) : QExtra (s.step t) := by
  cases t with
  | east =>
    show QExtra s.stepEast
    cases hUR : s.UR with
    | nil => exact QExtra.stepEast_nil hi hq hUR
    | cons e UR' => exact QExtra.stepEast_cons hi hq hUR
  | face x y => exact QExtra.stepFace hi hq x y

theorem qExtra_runSteps (w : List Step) : QExtra (runSteps w) := by
  induction w using List.reverseRecOn with
  | nil => exact QExtra.init
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    exact QExtra.step (inv_runSteps w) ih t

end KState

end BipolarBusemann

end
