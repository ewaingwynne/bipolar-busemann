module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Color
public import BipolarBusemann.Internal.Quadrant.BeadFacePersist
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Frozen.Quadrant.hatMap

/-!
# Lemma 4.13 (packet B3F), Properties 1 and 3: the edges of `M̂_{0,∞}` are the `S_1`-created edges

`hatEdges_eq_S1c`: the edge set of the frozen `hatMap` (the active edges of `M_{0,∞}` in the closed right
side of `β_0`) is exactly the set `{e | S1c ζ e}` of the edges created at the `S_1` times
`N^R_k ≤ j ≤ N^L_k - 1`.

The proof is a closure argument on the stage lists: the faces strictly on the right of `β_0` are exactly the
faces created at `S_1` times (`rightFaces_sub`, `F1_rightFaces`); an edge crossed by a dual path avoiding
`β_0` has the same colour as the two faces it separates (`A1`, `A2`); every `S_1`-created edge becomes active
(`ur_active`) and ends on `β_0` or on the right boundary of a later `S_1` face (`s1_fate`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The length of the prefix `P` of the upper-left list during the `k`-th `S_1`-block. -/
noncomputable def pK (ζ : ℕ → Step) (k : ℕ) : ℕ := (stageN ζ (NRk ζ k)).UL.length - 1

theorem mem_drop_of_le {l : List ℕ} {p j e : ℕ} (hpj : p ≤ j) (he : e ∈ l.drop j) : e ∈ l.drop p := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hpj
  rw [← List.drop_drop] at he
  exact List.mem_of_mem_drop he

theorem s1_UL {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k t : ℕ} (h1 : NRk ζ k ≤ t)
    (h2 : t < NLk ζ k) :
    ∃ (z0 : ℕ) (Z : List ℕ), (stageN ζ t).UL =
        (stageN ζ (NRk ζ k)).UL.take (pK ζ k) ++ z0 :: Z ∧
      ((Z.length : ℤ) + 1) = Lw1 ζ t - Lw1 ζ (NRk ζ k) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨z0, Z, hZ, hlen, -⟩ := ul_stack_head ζ (NRk ζ k) d (fun m a b => by
    rcases Nat.eq_or_lt_of_le a with h | h
    · rw [← h]
    · exact (NLk_spec hL k).2.2 m h (by omega))
  exact ⟨z0, Z, hZ, hlen⟩

theorem take_pK_length (ζ : ℕ → Step) (k : ℕ) :
    ((stageN ζ (NRk ζ k)).UL.take (pK ζ k)).length = pK ζ k := by
  simp [pK]

/-- A face step inside an `S_1`-block consumes only edges of the block `Z` and creates no lower-left edge. -/
theorem s1_face {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k t x y : ℕ} (h1 : NRk ζ k ≤ t)
    (h2 : t + 1 < NLk ζ k) (hz : ζ t = Step.face x y) :
    pK ζ k ≤ KState.fj (stageN ζ t) x ∧ KState.fm (stageN ζ t) x = 0 := by
  obtain ⟨z0, Z, hZ, hlen⟩ := s1_UL hL h1 (by omega)
  have hL1 := Lw1_succ ζ t
  rw [hz] at hL1
  simp only [Step.vec] at hL1
  have hge := (NLk_spec hL k).2.2 (t + 1) (by omega) h2
  have hk : (stageN ζ t).UL.length = pK ζ k + (Z.length + 1) := by
    rw [hZ, List.length_append, take_pK_length]; simp
  unfold KState.fj KState.faceJ KState.fm KState.faceM
  constructor <;> omega

theorem lam_mem_drop {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k T : ℕ} (h1 : NRk ζ k ≤ T)
    (h2 : T < NLk ζ k) : lamId ζ T ∈ (stageN ζ T).UL.drop (pK ζ k) := by
  obtain ⟨z0, Z, hZ, -⟩ := s1_UL hL h1 h2
  have hd : (stageN ζ T).UL.drop (pK ζ k) = z0 :: Z := by
    have hP := take_pK_length ζ k
    rw [hZ]
    generalize (stageN ζ (NRk ζ k)).UL.take (pK ζ k) = P at hP
    rw [← hP, List.drop_left]
  rw [hd]
  unfold lamId KState.active
  rw [hZ, List.getLast?_append_of_ne_nil _ (by simp),
    List.getLast?_eq_getLast_of_ne_nil (by simp), Option.getD_some]
  exact List.getLast_mem _

/-- **The fate of an edge of the block `Z`.**  It stays until the end of the block (and is then an edge of
`Z_k`), or it is consumed by a face step of the same `S_1`-block. -/
theorem s1_fate {ζ : ℕ → Step} (k : ℕ) :
    ∀ d T, T + d + 1 = NLk ζ k → NRk ζ k ≤ T → ∀ e ∈ (stageN ζ T).UL.drop (pK ζ k),
      e ∈ Zblk ζ k ∨ ∃ t' x' y', T ≤ t' ∧ t' + 1 < NLk ζ k ∧ ζ t' = Step.face x' y' ∧
        e ∈ (stageN ζ t').UL.drop (KState.fj (stageN ζ t') x') := by
  intro d
  induction d with
  | zero =>
    intro T hT _ e he
    left
    unfold Zblk
    rw [show NLk ζ k - 1 = T by omega]
    exact he
  | succ d ih =>
    intro T hT hN e he
    have key : e ∈ (stageN ζ (T + 1)).UL.drop (pK ζ k) ∨ ∃ x' y', ζ T = Step.face x' y' ∧
        e ∈ (stageN ζ T).UL.drop (KState.fj (stageN ζ T) x') := by
      rw [stageN_succ413]
      rcases hz : ζ T with _ | ⟨x, y⟩
      · left
        have hex : ∃ e', (stageN ζ T).stepEast.UL = (stageN ζ T).UL ++ [e'] := by
          unfold KState.stepEast
          cases (stageN ζ T).UR with
          | nil => exact ⟨_, rfl⟩
          | cons e UR' => exact ⟨e, rfl⟩
        obtain ⟨e', he'⟩ := hex
        simp only [KState.step]
        rw [he', List.drop_append]
        exact List.mem_append_left _ he
      · have he' : e ∈ ((stageN ζ T).UL.take (KState.fj (stageN ζ T) x) ++
            (stageN ζ T).UL.drop (KState.fj (stageN ζ T) x)).drop (pK ζ k) := by
          rwa [List.take_append_drop]
        rw [List.drop_append] at he'
        rcases List.mem_append.mp he' with h1 | h1
        · left
          simp only [KState.step]
          rw [KState.stepFace_UL, List.drop_append]
          exact List.mem_append_left _ h1
        · right
          exact ⟨x, y, rfl, List.mem_of_mem_drop h1⟩
    rcases key with h1 | ⟨x', y', hz, h1⟩
    · rcases ih (T + 1) (by omega) (by omega) e h1 with h2 | ⟨t', x', y', a, b, c, d'⟩
      · exact Or.inl h2
      · exact Or.inr ⟨t', x', y', by omega, b, c, d'⟩
    · exact Or.inr ⟨T, x', y', le_rfl, by omega, hz, h1⟩

/-! ### Recorded faces and their creation -/

/-- The face recorded by a face step `(-x, y)` from the state `s`. -/
def newFace (s : KState) (x y : ℕ) : List ℕ × List ℕ :=
  ((List.range (KState.fm s x)).map (fun i => s.E.length + i) ++ s.UL.drop (KState.fj s x),
    (s.E.length + KState.fm s x) ::
      (List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i))

theorem newFace_mem {ζ : ℕ → Step} {t x y : ℕ} (hz : ζ t = Step.face x y) :
    newFace (stageN ζ t) x y ∈ (stageN ζ (t + 1)).faces := by
  rw [stageN_succ413, hz]
  simp only [KState.step]
  rw [KState.stepFace_faces]
  simp [newFace]

theorem face_origin (ζ : ℕ → Step) : ∀ N, ∀ rl ∈ (stageN ζ N).faces,
    ∃ t x y, t < N ∧ ζ t = Step.face x y ∧ rl = newFace (stageN ζ t) x y := by
  intro N
  induction N with
  | zero => intro rl hrl; simp [stageN, KState.init] at hrl
  | succ N ih =>
    intro rl hrl
    rw [stageN_succ413] at hrl
    rcases hz : ζ N with _ | ⟨x, y⟩
    · rw [hz] at hrl
      simp only [KState.step] at hrl
      have hf : (stageN ζ N).stepEast.faces = (stageN ζ N).faces := by
        unfold KState.stepEast
        cases (stageN ζ N).UR <;> rfl
      rw [hf] at hrl
      obtain ⟨t, x, y, h1, h2, h3⟩ := ih rl hrl
      exact ⟨t, x, y, by omega, h2, h3⟩
    · rw [hz] at hrl
      simp only [KState.step] at hrl
      rw [KState.stepFace_faces, List.mem_append, List.mem_singleton] at hrl
      rcases hrl with hrl | rfl
      · obtain ⟨t, x', y', h1, h2, h3⟩ := ih rl hrl
        exact ⟨t, x', y', by omega, h2, h3⟩
      · exact ⟨N, x, y, by omega, hz, rfl⟩

theorem lamId_face {ζ : ℕ → Step} {t x y : ℕ} (hz : ζ t = Step.face x y) :
    lamId ζ (t + 1) = (stageN ζ t).E.length + KState.fm (stageN ζ t) x := by
  unfold lamId
  rw [stageN_succ413, hz]
  simp [KState.step, KState.active, KState.stepFace_UL]

theorem len_face {ζ : ℕ → Step} {t x y : ℕ} (hz : ζ t = Step.face x y) :
    (stageN ζ (t + 1)).E.length = (stageN ζ t).E.length + KState.fm (stageN ζ t) x + 1 + y := by
  rw [stageN_succ413, hz]
  simp only [KState.step]
  rw [KState.face_len]

theorem newFace_head {ζ : ℕ → Step} {t x y : ℕ} (hz : ζ t = Step.face x y) :
    (newFace (stageN ζ t) x y).2.head? = some (lamId ζ (t + 1)) := by
  rw [lamId_face hz]; rfl

theorem newFace_cr {ζ : ℕ → Step} {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (he : e ∈ (newFace (stageN ζ t) x y).2) : Cr ζ (t + 1) e ∧
      (stageN ζ t).E.length + KState.fm (stageN ζ t) x ≤ e := by
  have hl := len_face hz
  simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨a, ha, rfl⟩
  · exact ⟨cr_succ (by omega) (by omega), le_rfl⟩
  · exact ⟨cr_succ (by omega) (by omega), by omega⟩

theorem newFace_left {s : KState} {x y e : ℕ} (he : e ∈ (newFace s x y).1) :
    e ∈ s.UL.drop (KState.fj s x) ∨ (s.E.length ≤ e ∧ e < s.E.length + KState.fm s x) := by
  simp only [newFace, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ⟨a, ha, rfl⟩ | h
  · right; omega
  · left; exact h

theorem faceSide_newFace (ζ : ℕ → Step) {t x y : ℕ} (hz : ζ t = Step.face x y) {e : ℕ} {right : Bool}
    (he : if right then e ∈ (newFace (stageN ζ t) x y).2 else e ∈ (newFace (stageN ζ t) x y).1) :
    faceSideHalf ζ e right = some (lamId ζ (t + 1)) := by
  unfold faceSideHalf
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨t + 1, fun m hm => ?_⟩
  have hrl' := (stage_faces_prefix ζ hm).subset (newFace_mem hz)
  obtain ⟨lam, T, hl, -⟩ := KState.facesShape_stageN ζ m _ hrl'
  have hF := newFace_head hz
  rw [hl] at hF
  simp only [List.head?_cons, Option.some.injEq] at hF
  subst hF
  refine KState.faceIdOfDart_eq (KState.good_stageN ζ m) (KState.facesShape_stageN ζ m) hrl' hl ?_
  rw [KState.mem_faceCycle]
  cases right with
  | false => exact Or.inl ⟨e, by simpa using he, by simp⟩
  | true => exact Or.inr ⟨e, by simpa using he, by simp⟩

theorem faceSide_origin (ζ : ℕ → Step) {e F : ℕ} {right : Bool}
    (h : faceSideHalf ζ e right = some F) :
    ∃ t x y, ζ t = Step.face x y ∧ F = lamId ζ (t + 1) ∧
      (if right then e ∈ (newFace (stageN ζ t) x y).2 else e ∈ (newFace (stageN ζ t) x y).1) := by
  obtain ⟨k, hk⟩ := (evLim_eventually_of_eq_some h).exists
  obtain ⟨rl, hrl, hd, hh⟩ := KState.faceIdOfDart_spec hk
  obtain ⟨t, x, y, -, hz, rfl⟩ := face_origin ζ k rl hrl
  have hF := newFace_head hz
  rw [hh] at hF
  refine ⟨t, x, y, hz, Option.some.inj hF, ?_⟩
  rw [KState.mem_faceCycle] at hd
  cases right with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hd ⊢
    rcases hd with ⟨a, ha, h2⟩ | ⟨b, hb, h2⟩
    · have : a = e := by omega
      exact this ▸ ha
    · omega
  | true =>
    simp only [ite_true] at hd ⊢
    rcases hd with ⟨a, ha, h2⟩ | ⟨b, hb, h2⟩
    · omega
    · have : b = e := by omega
      exact this ▸ hb

/-! ### `S_1` faces -/

/-- The face `F` is created at an `S_1` time. -/
def F1 (ζ : ℕ → Step) (F : ℕ) : Prop :=
  ∃ t x y, T1 ζ (t + 1) ∧ ζ t = Step.face x y ∧ F = lamId ζ (t + 1)

theorem T1_face_range {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t x y : ℕ} (hT : T1 ζ (t + 1)) (hz : ζ t = Step.face x y) :
    ∃ k, NRk ζ k ≤ t ∧ t + 1 < NLk ζ k := by
  obtain ⟨k, h1, h2⟩ := hT
  refine ⟨k, ?_, h2⟩
  by_contra hcon
  have heq : NRk ζ k = t + 1 := by omega
  cases k with
  | zero => rw [NRk_zero] at heq; omega
  | succ k =>
    have := NRk_step_east hL hR k
    rw [heq, Nat.add_sub_cancel, hz] at this
    cases this

theorem Zblk_S1c {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {k e : ℕ} (he : e ∈ Zblk ζ k) : S1c ζ e := by
  have h1 := NRk_lt_NLk hL k
  exact (s1_part (blockH_all hL hR k) (t := NLk ζ k - 1) (by omega) (by omega)).1 e he

theorem T1_of_S1c_cr {ζ : ℕ → Step} {t e : ℕ} (hs : S1c ζ e) (hc : Cr ζ t e) : T1 ζ t := by
  obtain ⟨t', h1, h2⟩ := hs
  rwa [cr_unique h2 hc] at h1

/-- The right boundary of a face created at an `S_1` time consists of `S_1`-created edges. -/
theorem A1 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t x y e : ℕ} (hT : T1 ζ (t + 1)) (hz : ζ t = Step.face x y)
    (he : e ∈ (newFace (stageN ζ t) x y).1) : S1c ζ e := by
  obtain ⟨k, h1, h2⟩ := T1_face_range hL hR hT hz
  obtain ⟨hfj, hfm⟩ := s1_face hL h1 h2 hz
  rcases newFace_left he with h3 | h3
  · exact (s1_part (blockH_all hL hR k) (t := t) h1 (by omega)).1 e (mem_drop_of_le hfj h3)
  · omega

/-- An `S_1`-created edge consumed by a face created at an `S_2` time is an edge of `β_0`. -/
theorem A2 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t e : ℕ} (hT : ¬ T1 ζ (t + 1)) (he : e ∈ (stageN ζ t).UL) (hs : S1c ζ e) :
    ∃ k, e ∈ Zblk ζ k := by
  rcases T1_or_T2 hL hR (t + 1) with h | ⟨k, h1, h2⟩
  · exact absurd h hT
  · rcases Nat.lt_or_ge t (NLk ζ k) with h3 | h3
    · have ht : t = NLk ζ k - 1 := by omega
      obtain ⟨z0, Z, A, Lb, hUL, hZb, -, -, -⟩ := Zblk_spec hL k
      rw [ht, hUL] at he
      rcases List.mem_append.mp he with h4 | h4
      · exact absurd hs ((blockH_all hL hR k).2.2 e h4)
      · exact ⟨k, by rw [hZb]; exact h4⟩
    · exact absurd hs (s2_part hL hR (blockH_all hL hR k) h3 (by omega) e he)

/-- Dual adjacency across an edge off `β_0` preserves "created at an `S_1` time". -/
theorem F1_adj {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {a b : ℕ} (h : FaceAdjHalf ζ (betaEdgesHalf ζ) a b) : F1 ζ a ↔ F1 ζ b := by
  obtain ⟨e, heβ, ha, hb⟩ := h
  rw [betaEdgesHalf_eq hL hR] at heβ
  obtain ⟨ta, xa, ya, hza, rfl, hea⟩ := faceSide_origin ζ ha
  obtain ⟨tb, xb, yb, hzb, rfl, heb⟩ := faceSide_origin ζ hb
  simp only [Bool.false_eq_true, ite_false] at hea
  simp only [ite_true] at heb
  obtain ⟨hcr, hge⟩ := newFace_cr hzb heb
  have hF : ∀ t x y, ζ t = Step.face x y → (F1 ζ (lamId ζ (t + 1)) ↔ T1 ζ (t + 1)) := by
    intro t x y hz
    constructor
    · rintro ⟨t', x', y', h1, -, h3⟩
      have := KState.lamId_inj ζ h3
      rwa [this]
    · intro h1
      exact ⟨t, x, y, h1, hz, rfl⟩
  rw [hF ta xa ya hza, hF tb xb yb hzb]
  rcases newFace_left hea with h3 | h3
  · constructor
    · intro h1
      exact T1_of_S1c_cr (A1 hL hR h1 hza hea) hcr
    · intro h1
      by_contra hcon
      exact heβ (A2 hL hR hcon (List.mem_of_mem_drop h3) ⟨tb + 1, h1, hcr⟩)
  · exfalso
    have hl := len_face hza
    have hcr' : Cr ζ (ta + 1) e := cr_succ (by omega) (by omega)
    have hteq : ta = tb := by have := cr_unique hcr' hcr; omega
    subst hteq
    rw [hza] at hzb
    cases hzb
    omega

/-- **Properties 1 and 3, faces.**  Every face strictly on the right of `β_0` is created at an `S_1` time. -/
theorem rightFaces_sub {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {F : ℕ} (hF : F ∈ RightFacesHalf ζ (betaEdgesHalf ζ)) :
    F1 ζ F := by
  obtain ⟨e, heβ, f0, hf0, hr⟩ := hF
  have h0 : F1 ζ f0 := by
    rw [betaEdgesHalf_eq hL hR] at heβ
    obtain ⟨k, hk⟩ := heβ
    obtain ⟨t, x, y, hz, rfl, he⟩ := faceSide_origin ζ hf0
    simp only [ite_true] at he
    exact ⟨t, x, y, T1_of_S1c_cr (Zblk_S1c hL hR hk) (newFace_cr hz he).1, hz, rfl⟩
  induction hr with
  | refl => exact h0
  | tail _ hab ih =>
    rcases hab with h | h
    · exact (F1_adj hL hR h).mp ih
    · exact (F1_adj hL hR h).mpr ih

/-- An edge of `Z_k` has the face `F_k` (created at the `S_2` time `N^L_k`) on its left. -/
theorem Zblk_faceSide {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {k e : ℕ}
    (he : e ∈ Zblk ζ k) : faceSideHalf ζ e false = some (lamId ζ (NLk ζ k)) := by
  obtain ⟨x, y, hz, -, hfj, -⟩ := NL_face hL k
  have hpos : 0 < NLk ζ k := (NLk_spec hL k).1.trans_le' (Nat.zero_le _)
  have h1 := faceSide_newFace ζ hz (e := e) (right := false) (by
    simp only [Bool.false_eq_true, ite_false, newFace]
    exact List.mem_append_right _ (mem_drop_of_le hfj he))
  rwa [show NLk ζ k - 1 + 1 = NLk ζ k by omega] at h1

/-- **Properties 1 and 3, faces, converse.**  Every face created at an `S_1` time is strictly on the right
of `β_0`. -/
theorem F1_rightFaces {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    ∀ n k t x y, NRk ζ k ≤ t → t + 1 < NLk ζ k → NLk ζ k - (t + 1) ≤ n → ζ t = Step.face x y →
      lamId ζ (t + 1) ∈ RightFacesHalf ζ (betaEdgesHalf ζ) := by
  intro n
  induction n with
  | zero => intro k t x y h1 h2 h3; omega
  | succ n ih =>
    intro k t x y h1 h2 h3 hz
    have hmem := lam_mem_drop hL (k := k) (T := t + 1) (by omega) h2
    have hright : faceSideHalf ζ (lamId ζ (t + 1)) true = some (lamId ζ (t + 1)) :=
      faceSide_newFace ζ hz (right := true) (by
        simp only [ite_true]
        rw [lamId_face hz]
        simp [newFace])
    obtain ⟨d, hd⟩ : ∃ d, t + 1 + d + 1 = NLk ζ k := ⟨NLk ζ k - (t + 1) - 1, by omega⟩
    rcases s1_fate k d (t + 1) hd (by omega) _ hmem with h4 | ⟨t', x', y', a, b, c, d'⟩
    · refine ⟨lamId ζ (t + 1), ?_, lamId ζ (t + 1), hright, Relation.ReflTransGen.refl⟩
      rw [betaEdgesHalf_eq hL hR]
      exact ⟨k, h4⟩
    · obtain ⟨e0, he0, f0, hf0, hr⟩ := ih k t' x' y' (by omega) b (by omega) c
      have hleft : faceSideHalf ζ (lamId ζ (t + 1)) false = some (lamId ζ (t' + 1)) :=
        faceSide_newFace ζ c (right := false) (by
          simp only [Bool.false_eq_true, ite_false, newFace]
          exact List.mem_append_right _ d')
      refine ⟨e0, he0, f0, hf0, hr.tail (Or.inl ⟨lamId ζ (t + 1), ?_, hleft, hright⟩)⟩
      rw [betaEdgesHalf_eq hL hR]
      rintro ⟨k', hk'⟩
      have h5 := Zblk_faceSide hL hk'
      rw [hleft] at h5
      have h6 := KState.lamId_inj ζ (Option.some.inj h5)
      exact T1_not_T2 hL hR (t := t' + 1) ⟨k, by omega, b⟩
        ⟨k', by omega, by have := NLk_lt_NRk hL hR k'; omega⟩

/-! ### Activation of the upper-right edges -/

/-- The top edge of the upper-right list becomes the active edge at a later time, and the rest of the list
is then the upper-right list. -/
theorem ur_pop {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (N : ℕ) :
    ∃ τ, N < τ ∧ ∀ h u, (stageN ζ N).UR = h :: u → lamId ζ τ = h ∧ (stageN ζ τ).UR = u := by
  obtain ⟨h1, h2, h3⟩ := rHit_spec hR (a := N) (c := Rw2 ζ N - 1) (by omega)
  set τ := rHit ζ N (Rw2 ζ N - 1) with hτ
  have hlt : N < τ := by
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h] at h2; omega
    · exact h
  have hge : ∀ m, N ≤ m → m < τ → Rw2 ζ N ≤ Rw2 ζ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hm ih =>
      intro hlt'
      have a1 := ih (by omega)
      have a2 := Rw2_step_ge ζ m
      have a3 := h3 (m + 1) (by omega) hlt'
      omega
  obtain ⟨d, hd⟩ : ∃ d, τ - 1 = N + d := ⟨τ - 1 - N, by omega⟩
  obtain ⟨Y, hY, hlen, -⟩ := ur_stack ζ N d (fun m a b => hge m a (by omega))
  rw [← hd] at hY hlen
  have a1 := hge (τ - 1) (by omega) (by omega)
  have a2 := Rw2_step_ge ζ (τ - 1)
  rw [show τ - 1 + 1 = τ by omega] at a2
  have hY0 : Y = [] := by
    have : (Y.length : ℤ) = 0 := by omega
    simpa using this
  rw [hY0, List.nil_append] at hY
  have heast : ζ (τ - 1) = Step.east := by
    apply Rw2_step_eq_east
    rw [show τ - 1 + 1 = τ by omega]
    omega
  have hs : stageN ζ τ = (stageN ζ (τ - 1)).stepEast := by
    conv_lhs => rw [show τ = τ - 1 + 1 by omega, stageN_succ413, heast]
    rfl
  refine ⟨τ, hlt, fun h u hU => ?_⟩
  rw [hU] at hY
  obtain ⟨-, hUL, hUR', -⟩ := KState.stepEast_cons_fields _ h u hY
  refine ⟨?_, by rw [hs, hUR']⟩
  unfold lamId
  rw [hs]
  simp [KState.active, hUL]

theorem ur_active {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    ∀ (n N : ℕ) (A B : List ℕ) (e : ℕ), (stageN ζ N).UR = A ++ e :: B → A.length = n →
      IsActiveEdge ζ e := by
  intro n
  induction n with
  | zero =>
    intro N A B e hU hA
    obtain ⟨τ, -, h⟩ := ur_pop hR N
    have : A = [] := List.length_eq_zero_iff.mp hA
    subst this
    exact ⟨τ, (h e B hU).1⟩
  | succ n ih =>
    intro N A B e hU hA
    obtain ⟨τ, -, h⟩ := ur_pop hR N
    cases A with
    | nil => simp at hA
    | cons a A' =>
      exact ih τ A' B e (h a (A' ++ e :: B) hU).2 (by simpa using hA)

/-- How an edge id is created. -/
theorem cr_cases {ζ : ℕ → Step} {T e : ℕ} (h : Cr ζ T e) :
    e = lamId ζ T ∨ ∃ t x y, T = t + 1 ∧ ζ t = Step.face x y ∧
      (e ∈ (newFace (stageN ζ t) x y).2 ∨
        ((stageN ζ t).E.length ≤ e ∧ e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x)) := by
  obtain ⟨h1, h2⟩ := h
  rcases Nat.eq_zero_or_pos T with rfl | hpos
  · left
    simp only [stageN, KState.init, List.length_singleton] at h1
    simp [lamId, stageN, KState.init, KState.active]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    have h3 : (stageN ζ t).E.length ≤ e := by
      rcases h2 with h | h
      · omega
      · simpa using h
    rcases hz : ζ t with _ | ⟨x, y⟩
    · left
      rw [stageN_succ413, hz] at h1
      simp only [KState.step] at h1
      unfold lamId
      rw [stageN_succ413, hz]
      simp only [KState.step]
      cases hU : (stageN ζ t).UR with
      | nil =>
        obtain ⟨hE, hUL, -⟩ := KState.stepEast_nil_fields _ hU
        rw [hE] at h1
        simp only [List.length_append, List.length_singleton] at h1
        simp only [KState.active, hUL, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, Option.getD_some]
        omega
      | cons e0 U' =>
        obtain ⟨hE, -⟩ := KState.stepEast_cons_fields _ e0 U' hU
        rw [hE] at h1
        simp only [List.length_set] at h1
        omega
    · right
      refine ⟨t, x, y, rfl, hz, ?_⟩
      have hl := len_face hz
      by_cases h4 : e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x
      · exact Or.inr ⟨h3, h4⟩
      · left
        simp only [newFace, List.mem_cons, List.mem_map, List.mem_range]
        by_cases h5 : e = (stageN ζ t).E.length + KState.fm (stageN ζ t) x
        · exact Or.inl h5
        · exact Or.inr ⟨e - ((stageN ζ t).E.length + KState.fm (stageN ζ t) x + 1), by omega,
            by omega⟩

/-- **Properties 1 and 3, edges (the bridge to the frozen `hatMap`).**  The edge set of `M̂_{0,∞}`, i.e. the
active edges of `M_{0,∞}` in the closed right side of `β_0`, is the set of the edges created at the `S_1`
times. -/
theorem hatEdges_eq_S1c {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) :
    {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} = {e | S1c ζ e} := by
  ext e
  simp only [Set.mem_ofPred_eq, SideEdgesHalf, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨-, hβ | ⟨F, hF, hs⟩⟩
    · rw [betaEdgesHalf_eq hL hR] at hβ
      obtain ⟨k, hk⟩ := hβ
      exact Zblk_S1c hL hR hk
    · obtain ⟨t, x, y, hT, hz, rfl⟩ := rightFaces_sub hL hR hF
      rcases hs with hs | hs
      · obtain ⟨t', x', y', hz', h1, h2⟩ := faceSide_origin ζ hs
        have hteq : t = t' := by have := KState.lamId_inj ζ h1; omega
        subst hteq
        rw [hz] at hz'
        cases hz'
        simp only [Bool.false_eq_true, ite_false] at h2
        exact A1 hL hR hT hz h2
      · obtain ⟨t', x', y', hz', h1, h2⟩ := faceSide_origin ζ hs
        have hteq : t = t' := by have := KState.lamId_inj ζ h1; omega
        subst hteq
        simp only [ite_true] at h2
        exact ⟨t + 1, hT, (newFace_cr hz' h2).1⟩
  · rintro ⟨T, ⟨k, hk1, hk2⟩, hcr⟩
    have hlam : IsActiveEdge ζ (lamId ζ T) ∧ (lamId ζ T ∈ betaEdgesHalf ζ ∨
        ∃ f ∈ RightFacesHalf ζ (betaEdgesHalf ζ),
          faceSideHalf ζ (lamId ζ T) false = some f ∨ faceSideHalf ζ (lamId ζ T) true = some f) := by
      refine ⟨⟨T, rfl⟩, ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, T + d + 1 = NLk ζ k := ⟨NLk ζ k - T - 1, by omega⟩
      rcases s1_fate k d T hd hk1 _ (lam_mem_drop hL hk1 hk2) with h4 | ⟨t', x', y', a, b, c, d'⟩
      · left
        rw [betaEdgesHalf_eq hL hR]
        exact ⟨k, h4⟩
      · right
        refine ⟨lamId ζ (t' + 1), F1_rightFaces hL hR _ k t' x' y' (by omega) b le_rfl c, Or.inl ?_⟩
        exact faceSide_newFace ζ c (right := false) (by
          simp only [Bool.false_eq_true, ite_false, newFace]
          exact List.mem_append_right _ d')
    rcases cr_cases hcr with rfl | ⟨t, x, y, rfl, hz, h1 | h1⟩
    · exact hlam
    · obtain ⟨k', a, b⟩ := T1_face_range hL hR ⟨k, hk1, hk2⟩ hz
      have hFr := F1_rightFaces hL hR _ k' t x y a b le_rfl hz
      refine ⟨?_, Or.inr ⟨lamId ζ (t + 1), hFr, Or.inr (faceSide_newFace ζ hz (right := true)
        (by simpa using h1))⟩⟩
      simp only [newFace, List.mem_cons] at h1
      rcases h1 with h1 | h1
      · exact ⟨t + 1, by rw [lamId_face hz, h1]⟩
      · obtain ⟨A, B, hAB⟩ := List.append_of_mem h1
        have hUR : (stageN ζ (t + 1)).UR = A ++ e :: (B ++ (stageN ζ t).UR) := by
          rw [stageN_succ413, hz]
          simp only [KState.step]
          rw [KState.stepFace_UR, hAB]
          simp
        exact ur_active hR _ (t + 1) A _ e hUR rfl
    · obtain ⟨k', a, b⟩ := T1_face_range hL hR ⟨k, hk1, hk2⟩ hz
      have := (s1_face hL a b hz).2
      omega

end BipolarBusemann.Internal.Section4

end
