module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.Times
public import BipolarBusemann.Internal.Quadrant.BeadFaceId
public import BipolarBusemann.Frozen.Infinite.faceIdOfDart

/-!
# Lemma 2.13, submap: time dictionary at the level of one stage sequence (packet IN5)

For a one-sided step sequence `ζ` we prove, for the stages `stageN ζ k`:

* `ll_not_lam`: a lower-left edge is never an active edge `λ_m`;
* `ur_not_lam_le`, `ul_is_lam`: an upper-right edge is not active yet, an upper-left edge is active;
* `urEdge_face`: every upper-right edge lies on the left boundary of a recorded face;
* `faces_time`: every recorded face `(r, l)` has `l = λ_i :: …`, with `i` the time of the face step,
  all active edges of `r` have times `< i` and all active edges of `l` have times `≥ i`;
* `faces_extend`: the faces of a later stage are those of an earlier stage followed by faces with times
  after the earlier stage.
-/

@[expose] public section

namespace BipolarBusemann

open KState

theorem LL_step_mono (s : KState) (t : Step) : ∀ e ∈ s.LL, e ∈ (s.step t).LL := by
  intro e he
  cases t with
  | east =>
    show e ∈ s.stepEast.LL
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.1]; exact he
    | cons f UR' => rw [(stepEast_cons_fields s f UR' hUR).2.2.2.2.1]; exact he
  | face x y =>
    show e ∈ (s.stepFace x y).LL
    rw [stepFace_LL]
    exact List.mem_append_right _ he

theorem LL_stageN_mono (ζ : ℕ → Step) {k k' : ℕ} (h : k ≤ k') :
    ∀ e ∈ (stageN ζ k).LL, e ∈ (stageN ζ k').LL := by
  induction k', h using Nat.le_induction with
  | base => exact fun e he => he
  | succ k' _ ih => exact fun e he => LL_step_mono _ _ e (ih e he)

/-- The active edge of the next stage is fresh or the head of `UR`. -/
theorem lamId_succ_cases (ζ : ℕ → Step) (k : ℕ) :
    (stageN ζ k).E.length ≤ lamId ζ (k + 1) ∨ lamId ζ (k + 1) ∈ (stageN ζ k).UR := by
  rw [lamId_succ]
  cases hz : ζ k with
  | east =>
    cases hUR : (stageN ζ k).UR with
    | nil =>
      left
      show (stageN ζ k).E.length ≤ (stageN ζ k).stepEast.active
      rw [active_stepEast_nil hUR]
    | cons e UR' =>
      right
      show (stageN ζ k).stepEast.active ∈ _
      rw [active_stepEast_cons hUR]
      simp
  | face x y =>
    left
    show (stageN ζ k).E.length ≤ ((stageN ζ k).stepFace x y).active
    rw [active_stepFace]; omega

/-- A lower-left edge is never an active edge. -/
theorem ll_not_lam (ζ : ℕ → Step) (k : ℕ) :
    ∀ e ∈ (stageN ζ k).LL, ∀ m : ℕ, lamId ζ m ≠ e := by
  intro e he m hme
  have hw := (good_stageN ζ k).inv.wf
  have hlt : e < (stageN ζ k).E.length :=
    hw.lt e (by simp only [List.mem_append]; exact Or.inr he)
  have hmiss : ((stageN ζ k).edge e).missing = true := hw.ll e he
  by_cases hmk : m ≤ k
  · have hp := stageN_present ζ hmk (lamId_lt ζ m) (lamId_present ζ m)
    rw [hme] at hp
    rw [hp] at hmiss
    exact absurd hmiss (by simp)
  · have key : ∀ m', k ≤ m' → e ∈ (stageN ζ m').LL ∧ lamId ζ (m' + 1) ≠ e := by
      intro m' hm'
      have hLL := LL_stageN_mono ζ hm' e he
      refine ⟨hLL, fun h => ?_⟩
      rcases lamId_succ_cases ζ m' with h1 | h1
      · have := stageN_E_mono ζ hm'
        omega
      · exact (good_stageN ζ m').inv.disj _ h1 (h ▸ hLL)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact (key m' (by omega)).2 hme

/-- An upper-right edge is not an active edge of any stage up to the present one. -/
theorem ur_not_lam_le (ζ : ℕ → Step) (k : ℕ) :
    ∀ e ∈ (stageN ζ k).UR, ∀ m : ℕ, m ≤ k → lamId ζ m ≠ e := by
  intro e he m hmk hme
  have hw := (good_stageN ζ k).inv.wf
  have hp := stageN_present ζ hmk (lamId_lt ζ m) (lamId_present ζ m)
  rw [hme] at hp
  have hmiss : ((stageN ζ k).edge e).missing = true := hw.ur e he
  rw [hp] at hmiss
  exact absurd hmiss (by simp)

/-- Every upper-left edge is an active edge `λ_i`, `i ≤ k`. -/
theorem ul_is_lam (ζ : ℕ → Step) (k : ℕ) :
    ∀ e ∈ (stageN ζ k).UL, ∃ i ≤ k, lamId ζ i = e := by
  intro e he
  have hw := (good_stageN ζ k).inv.wf
  exact present_is_lam ζ k e (hw.lt e (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl he))))
    (hw.ul e he)

/-- Every upper-right edge is on the left boundary of a recorded face. -/
theorem urEdge_face (ζ : ℕ → Step) (k : ℕ) :
    ∀ e ∈ (stageN ζ k).UR, ∃ rl ∈ (stageN ζ k).faces, e ∈ rl.2 := by
  induction k with
  | zero => intro e he; simp [stageN, KState.init] at he
  | succ k ih =>
    intro e he
    have he' : e ∈ ((stageN ζ k).step (ζ k)).UR := he
    cases hz : ζ k with
    | east =>
      rw [hz] at he'
      have hf : ∀ r : List ℕ × List ℕ, r ∈ (stageN ζ k).faces → r ∈ (stageN ζ (k + 1)).faces := by
        intro r hr
        show r ∈ ((stageN ζ k).step (ζ k)).faces
        rw [hz]
        show r ∈ (stageN ζ k).stepEast.faces
        cases hUR : (stageN ζ k).UR with
        | nil => rw [(stepEast_nil_fields _ hUR).2.2.2.2.2.2]; exact hr
        | cons f UR' => rw [(stepEast_cons_fields _ f UR' hUR).2.2.2.2.2.2]; exact hr
      have hold : e ∈ (stageN ζ k).UR := by
        change e ∈ (stageN ζ k).stepEast.UR at he'
        cases hUR : (stageN ζ k).UR with
        | nil => rw [(stepEast_nil_fields _ hUR).2.2.1] at he'; simp at he'
        | cons f UR' =>
          rw [(stepEast_cons_fields _ f UR' hUR).2.2.1] at he'
          exact List.mem_cons_of_mem _ he'
      obtain ⟨rl, hrl, hmem⟩ := ih e hold
      exact ⟨rl, hf rl hrl, hmem⟩
    | face x y =>
      rw [hz] at he'
      change e ∈ ((stageN ζ k).stepFace x y).UR at he'
      rw [stepFace_UR, List.mem_append] at he'
      have hfa : (stageN ζ (k + 1)).faces = (stageN ζ k).faces ++ [((List.range (fm (stageN ζ k) x)).map
          (fun i => (stageN ζ k).E.length + i) ++ (stageN ζ k).UL.drop (fj (stageN ζ k) x),
          ((stageN ζ k).E.length + fm (stageN ζ k) x) ::
            (List.range y).map (fun i => (stageN ζ k).E.length + fm (stageN ζ k) x + 1 + i))] := by
        show ((stageN ζ k).step (ζ k)).faces = _
        rw [hz]
        exact stepFace_faces _ x y
      rcases he' with h1 | h1
      · refine ⟨((List.range (fm (stageN ζ k) x)).map
          (fun i => (stageN ζ k).E.length + i) ++ (stageN ζ k).UL.drop (fj (stageN ζ k) x),
          ((stageN ζ k).E.length + fm (stageN ζ k) x) ::
            (List.range y).map (fun i => (stageN ζ k).E.length + fm (stageN ζ k) x + 1 + i)), ?_, ?_⟩
        · rw [hfa]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_cons_of_mem _ h1
      · obtain ⟨rl, hrl, hmem⟩ := ih e h1
        exact ⟨rl, by rw [hfa]; exact List.mem_append_left _ hrl, hmem⟩

/-- The time data of a recorded face: it is created by the face step `i` (`ζ (i-1)`), its left boundary
starts with `λ_i`, the active edges of its right boundary have times `< i`, those of its left boundary
have times `≥ i`. -/
def FaceTime (ζ : ℕ → Step) (rl : List ℕ × List ℕ) (i : ℕ) : Prop :=
  1 ≤ i ∧ (∃ x y, ζ (i - 1) = Step.face x y) ∧ rl.2.head? = some (lamId ζ i) ∧
    (∀ e ∈ rl.1, ∀ m, lamId ζ m = e → m < i) ∧ (∀ e ∈ rl.2, ∀ m, lamId ζ m = e → i ≤ m)

theorem faces_time (ζ : ℕ → Step) (k : ℕ) :
    ∀ rl ∈ (stageN ζ k).faces, ∃ i, i ≤ k ∧ FaceTime ζ rl i := by
  induction k with
  | zero => intro rl h; simp [stageN, KState.init] at h
  | succ k ih =>
    intro rl hrl
    have hrl' : rl ∈ ((stageN ζ k).step (ζ k)).faces := hrl
    cases hz : ζ k with
    | east =>
      rw [hz] at hrl'
      change rl ∈ (stageN ζ k).stepEast.faces at hrl'
      have : rl ∈ (stageN ζ k).faces := by
        cases hUR : (stageN ζ k).UR with
        | nil => rwa [(stepEast_nil_fields _ hUR).2.2.2.2.2.2] at hrl'
        | cons f UR' => rwa [(stepEast_cons_fields _ f UR' hUR).2.2.2.2.2.2] at hrl'
      obtain ⟨i, hi, hF⟩ := ih rl this
      exact ⟨i, by omega, hF⟩
    | face x y =>
      rw [hz] at hrl'
      change rl ∈ ((stageN ζ k).stepFace x y).faces at hrl'
      rw [stepFace_faces, List.mem_append] at hrl'
      rcases hrl' with h1 | h1
      · obtain ⟨i, hi, hF⟩ := ih rl h1
        exact ⟨i, by omega, hF⟩
      · rw [List.mem_singleton] at h1
        subst h1
        have hlam : lamId ζ (k + 1) = (stageN ζ k).E.length + fm (stageN ζ k) x := by
          rw [lamId_succ, hz]; exact active_stepFace _ x y
        refine ⟨k + 1, le_rfl, by omega, ⟨x, y, by simpa using hz⟩, by simp [hlam], ?_, ?_⟩
        · intro e he m hme
          simp only [List.mem_append] at he
          rcases he with he | he
          · exfalso
            have hLL : e ∈ (stageN ζ (k + 1)).LL := by
              show e ∈ ((stageN ζ k).step (ζ k)).LL
              rw [hz]
              change e ∈ ((stageN ζ k).stepFace x y).LL
              rw [stepFace_LL]
              exact List.mem_append_left _ he
            exact ll_not_lam ζ (k + 1) e hLL m hme
          · obtain ⟨i, hi, hie⟩ := ul_is_lam ζ k e (List.mem_of_mem_drop he)
            have := lamId_inj ζ (hme.trans hie.symm)
            omega
        · intro e he m hme
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · have := lamId_inj ζ (hme.trans hlam.symm)
            omega
          · have hUR : e ∈ (stageN ζ (k + 1)).UR := by
              show e ∈ ((stageN ζ k).step (ζ k)).UR
              rw [hz]
              change e ∈ ((stageN ζ k).stepFace x y).UR
              rw [stepFace_UR]
              exact List.mem_append_left _ he
            by_contra hlt
            exact ur_not_lam_le ζ (k + 1) e hUR m (by omega) hme

/-- Faces of a later stage: those of the earlier stage, followed by faces created after it. -/
theorem faces_extend (ζ : ℕ → Step) {N k : ℕ} (h : N ≤ k) :
    ∃ G, (stageN ζ k).faces = (stageN ζ N).faces ++ G ∧
      ∀ rl ∈ G, ∃ i, N < i ∧ i ≤ k ∧ FaceTime ζ rl i := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp, by simp⟩
  | succ k hk ih =>
    obtain ⟨G, hG, hGt⟩ := ih
    have hs : (stageN ζ (k + 1)).faces = ((stageN ζ k).step (ζ k)).faces := rfl
    cases hz : ζ k with
    | east =>
      refine ⟨G, ?_, fun rl hrl => ?_⟩
      · rw [hs, hz]
        change (stageN ζ k).stepEast.faces = _
        cases hUR : (stageN ζ k).UR with
        | nil => rw [(stepEast_nil_fields _ hUR).2.2.2.2.2.2]; exact hG
        | cons f UR' => rw [(stepEast_cons_fields _ f UR' hUR).2.2.2.2.2.2]; exact hG
      · obtain ⟨i, h1, h2, h3⟩ := hGt rl hrl
        exact ⟨i, h1, by omega, h3⟩
    | face x y =>
      have hnew : (stageN ζ (k + 1)).faces = (stageN ζ k).faces ++ [((List.range (fm (stageN ζ k) x)).map
          (fun i => (stageN ζ k).E.length + i) ++ (stageN ζ k).UL.drop (fj (stageN ζ k) x),
          ((stageN ζ k).E.length + fm (stageN ζ k) x) ::
            (List.range y).map (fun i => (stageN ζ k).E.length + fm (stageN ζ k) x + 1 + i))] := by
        rw [hs, hz]; exact stepFace_faces _ x y
      refine ⟨G ++ [((List.range (fm (stageN ζ k) x)).map
          (fun i => (stageN ζ k).E.length + i) ++ (stageN ζ k).UL.drop (fj (stageN ζ k) x),
          ((stageN ζ k).E.length + fm (stageN ζ k) x) ::
            (List.range y).map (fun i => (stageN ζ k).E.length + fm (stageN ζ k) x + 1 + i))], ?_, ?_⟩
      · rw [hnew, hG, List.append_assoc]
      · intro rl hrl
        rw [List.mem_append] at hrl
        rcases hrl with h1 | h1
        · obtain ⟨i, h1, h2, h3⟩ := hGt rl h1
          exact ⟨i, h1, by omega, h3⟩
        · have hmem : rl ∈ (stageN ζ (k + 1)).faces := by
            rw [hnew]; exact List.mem_append_right _ h1
          obtain ⟨i, hi, hF⟩ := faces_time ζ (k + 1) rl hmem
          rw [List.mem_singleton] at h1
          subst h1
          -- the new face has index `k + 1`
          have hlam : lamId ζ (k + 1) = (stageN ζ k).E.length + fm (stageN ζ k) x := by
            rw [lamId_succ, hz]; exact active_stepFace _ x y
          have h2 := hF.2.2.1
          have h3 : lamId ζ i = lamId ζ (k + 1) := by
            simp only [List.head?_cons, Option.some.injEq] at h2
            rw [hlam]; exact h2.symm
          have := lamId_inj ζ h3
          exact ⟨i, by omega, hi, hF⟩

/-- The face id found for a dart of a recorded face is the head of that face. -/
theorem faceIdOfDart_of_face {s : KState} (hs : Good s) (hsh : FacesShape s) {rl : List ℕ × List ℕ}
    (h : rl ∈ s.faces) {d : ℕ} (hd : d ∈ KState.faceCycle rl) {f : ℕ} (hf : rl.2.head? = some f) :
    faceIdOfDart s d = some f := by
  obtain ⟨lam, T, hl, -⟩ := hsh rl h
  rw [hl] at hf
  simp only [List.head?_cons, Option.some.injEq] at hf
  subst hf
  exact faceIdOfDart_eq hs hsh h hl hd

/-- The face index (the time offset of the face step) of a dart, in the stage `k`. -/
def faceIdx (ζ : ℕ → Step) (k d : ℕ) : Option ℕ :=
  (faceIdOfDart (stageN ζ k) d).bind (edgeTime ζ k)

/-- The face index is attained by a recorded face of the stage containing the dart. -/
theorem faceIdx_spec {ζ : ℕ → Step} {k d j : ℕ} (h : faceIdx ζ k d = some j) :
    ∃ rl ∈ (stageN ζ k).faces, d ∈ KState.faceCycle rl ∧ j ≤ k ∧ FaceTime ζ rl j := by
  unfold faceIdx at h
  obtain ⟨f, hf, hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rl, hrl, hd, hhd⟩ := faceIdOfDart_spec hf
  obtain ⟨hjk, hlam⟩ := edgeTime_some ζ hj
  obtain ⟨i, hik, hF⟩ := faces_time ζ k rl hrl
  have h1 := hF.2.2.1
  rw [hhd] at h1
  have : lamId ζ i = f := (Option.some.inj h1).symm
  have hij : i = j := lamId_inj ζ (this.trans hlam.symm)
  subst hij
  exact ⟨rl, hrl, hd, hjk, hF⟩

/-- Time dictionary at the stage level (left face): the left face of `λ_i` is created after `i`. -/
theorem faceIdx_left {ζ : ℕ → Step} {k i j : ℕ} (h : faceIdx ζ k (2 * lamId ζ i) = some j) :
    i < j ∧ 1 ≤ j ∧ ∃ x y, ζ (j - 1) = Step.face x y := by
  obtain ⟨rl, hrl, hd, hjk, hF⟩ := faceIdx_spec h
  rcases KState.mem_faceCycle.mp hd with ⟨a, ha, hda⟩ | ⟨b, hb, hdb⟩
  · have : lamId ζ i = a := by omega
    exact ⟨hF.2.2.2.1 a ha i this, hF.1, hF.2.1⟩
  · omega

/-- Time dictionary at the stage level (right face): the right face of `λ_i` is created by time `i`. -/
theorem faceIdx_right {ζ : ℕ → Step} {k i j : ℕ} (h : faceIdx ζ k (2 * lamId ζ i + 1) = some j) :
    j ≤ i ∧ 1 ≤ j ∧ ∃ x y, ζ (j - 1) = Step.face x y := by
  obtain ⟨rl, hrl, hd, hjk, hF⟩ := faceIdx_spec h
  rcases KState.mem_faceCycle.mp hd with ⟨a, ha, hda⟩ | ⟨b, hb, hdb⟩
  · omega
  · have : lamId ζ i = b := by omega
    exact ⟨hF.2.2.2.2 b hb i this, hF.1, hF.2.1⟩

end BipolarBusemann

end
