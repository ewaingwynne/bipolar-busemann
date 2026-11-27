/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallExhaust

/-!
# State-level facts for the exhaustion (packet LL-B3b, second half)

Facts about the runs `stageN ζ n` of the KMSW procedure used to show that a vertex of `λ_s` is interior
at a later stage: new vertices have large ids (`ur_tail_new`, `lr_head_new`), the invariant
`NoTailHead` (no tail of an upper-right edge is the head of a lower-right edge), the first edge `0` leaves
the upper-left boundary after a first face step (`zero_not_mem_UL`), and the explicit new active edge
after a face step.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Exhaust

open KState

theorem step_nv_le (s : KState) (t : Step) : s.nv ≤ (s.step t).nv := by
  cases t with
  | east =>
    change s.nv ≤ s.stepEast.nv
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.2.2.2.2.1]; omega
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.2.2.2.2.1]
  | face x y =>
    change s.nv ≤ (s.stepFace x y).nv
    rw [stepFace_nv]; omega

theorem stageN_nv_mono (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) :
    (stageN ζ a).nv ≤ (stageN ζ b).nv := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (step_nv_le _ _)

/-- Edge records of ids below `nv` have endpoints below `nv`. -/
theorem edge_ends_lt {ζ : ℕ → Step} {n e : ℕ} (he : e < (stageN ζ n).E.length) :
    ((stageN ζ n).edge e).tail < (stageN ζ n).nv ∧ ((stageN ζ n).edge e).head < (stageN ζ n).nv :=
  (good_stageN ζ n).inv.wf.edge_lt he

theorem edge_lt_of_mem_UR {ζ : ℕ → Step} {n e : ℕ} (he : e ∈ (stageN ζ n).UR) :
    e < (stageN ζ n).E.length :=
  (good_stageN ζ n).inv.wf.lt e (by simp [he])

theorem edge_lt_of_mem_LR {ζ : ℕ → Step} {n e : ℕ} (he : e ∈ (stageN ζ n).LR) :
    e < (stageN ζ n).E.length :=
  (good_stageN ζ n).inv.wf.lt e (by simp [he])

theorem edge_lt_of_mem_UL {ζ : ℕ → Step} {n e : ℕ} (he : e ∈ (stageN ζ n).UL) :
    e < (stageN ζ n).E.length :=
  (good_stageN ζ n).inv.wf.lt e (by simp [he])

theorem edge_lt_of_mem_LL {ζ : ℕ → Step} {n e : ℕ} (he : e ∈ (stageN ζ n).LL) :
    e < (stageN ζ n).E.length :=
  (good_stageN ζ n).inv.wf.lt e (by simp [he])

/-- Tails of upper-right edges created after the upper-right boundary was empty are new. -/
theorem ur_tail_new (ζ : ℕ → Step) {I : ℕ} (hI : (stageN ζ I).UR = []) :
    ∀ n, I ≤ n → ∀ e ∈ (stageN ζ n).UR, (stageN ζ I).nv ≤ ((stageN ζ n).edge e).tail := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro e he; rw [hI] at he; simp at he
  | succ n hn ih =>
    intro e he
    have hnv : (stageN ζ I).nv ≤ (stageN ζ n).nv := stageN_nv_mono ζ hn
    have hs := (good_stageN ζ n).inv
    change (stageN ζ I).nv ≤ (((stageN ζ n).step (ζ n)).edge e).tail
    rw [stageN_succ] at he
    generalize hz : ζ n = z at he ⊢
    cases z with
    | east =>
      change e ∈ (stageN ζ n).stepEast.UR at he
      cases hUR : (stageN ζ n).UR with
      | nil => rw [(stepEast_nil_fields _ hUR).2.2.1] at he; simp at he
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.2.1] at he
        have he' : e ∈ (stageN ζ n).UR := by rw [hUR]; exact List.mem_cons_of_mem _ he
        rw [(step_edge_ends _ hs _ (edge_lt_of_mem_UR he')).1]
        exact ih e he'
    | face x y =>
      change e ∈ ((stageN ζ n).stepFace x y).UR at he
      rw [stepFace_UR] at he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi' : i < y := List.mem_range.1 hi
        change (stageN ζ I).nv ≤ (((stageN ζ n).stepFace x y).edge _).tail
        rw [face_mR _ x y hi']
        simp only
        omega
      · change (stageN ζ I).nv ≤ (((stageN ζ n).stepFace x y).edge e).tail
        rw [face_old _ x y (edge_lt_of_mem_UR he)]
        exact ih e he

/-- Heads of lower-right edges are old or created after time `T`. -/
theorem lr_head_new (ζ : ℕ → Step) (T : ℕ) :
    ∀ n, T ≤ n → ∀ e ∈ (stageN ζ n).LR,
      e ∈ (stageN ζ T).LR ∨ (stageN ζ T).nv ≤ ((stageN ζ n).edge e).head := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro e he; exact Or.inl he
  | succ n hn ih =>
    intro e he
    have hnv : (stageN ζ T).nv ≤ (stageN ζ n).nv := stageN_nv_mono ζ hn
    have hs := (good_stageN ζ n).inv
    rw [stageN_succ] at he
    generalize hz : ζ n = z at he
    change _ ∨ _ ≤ (((stageN ζ n).step (ζ n)).edge e).head
    rw [hz]
    cases z with
    | east =>
      change e ∈ (stageN ζ n).stepEast.LR at he
      cases hUR : (stageN ζ n).UR with
      | nil =>
        rw [(stepEast_nil_fields _ hUR).2.2.2.1] at he
        rcases List.mem_append.1 he with he | he
        · rcases ih e he with h | h
          · exact Or.inl h
          · right
            rw [(step_edge_ends _ hs _ (edge_lt_of_mem_LR he)).2]; exact h
        · right
          simp only [List.mem_singleton] at he
          subst he
          change _ ≤ ((stageN ζ n).stepEast.edge _).head
          have h0 := edge_of_E_append_new (stageN ζ n) _ _ (stepEast_nil_fields _ hUR).1
            (i := 0) (by simp)
          rw [Nat.add_zero] at h0
          rw [h0]
          simp only [List.getElem_singleton]
          exact hnv
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.2.2.1] at he
        rcases ih e he with h | h
        · exact Or.inl h
        · right
          rw [(step_edge_ends _ hs _ (edge_lt_of_mem_LR he)).2]; exact h
    | face x y =>
      change e ∈ ((stageN ζ n).stepFace x y).LR at he
      rw [stepFace_LR] at he
      rcases ih e he with h | h
      · exact Or.inl h
      · right
        rw [(step_edge_ends _ hs _ (edge_lt_of_mem_LR he)).2]; exact h


/-- No tail of an upper-right edge is the head of a lower-right edge. -/
theorem noTailHead (ζ : ℕ → Step) (n : ℕ) :
    ∀ e ∈ (stageN ζ n).UR, ∀ f ∈ (stageN ζ n).LR,
      ((stageN ζ n).edge e).tail ≠ ((stageN ζ n).edge f).head := by
  induction n with
  | zero => intro e he; simp [stageN, KState.init] at he
  | succ n ih =>
    intro e he f hf
    have hs := (good_stageN ζ n).inv
    rw [stageN_succ] at he hf
    change (((stageN ζ n).step (ζ n)).edge e).tail ≠ (((stageN ζ n).step (ζ n)).edge f).head
    generalize hz : ζ n = z at he hf ⊢
    cases z with
    | east =>
      change e ∈ (stageN ζ n).stepEast.UR at he
      change f ∈ (stageN ζ n).stepEast.LR at hf
      cases hUR : (stageN ζ n).UR with
      | nil => rw [(stepEast_nil_fields _ hUR).2.2.1] at he; simp at he
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.2.1] at he
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.2.2.1] at hf
        have he' : e ∈ (stageN ζ n).UR := by rw [hUR]; exact List.mem_cons_of_mem _ he
        rw [(step_edge_ends _ hs _ (edge_lt_of_mem_UR he')).1,
          (step_edge_ends _ hs _ (edge_lt_of_mem_LR hf)).2]
        exact ih e he' f hf
    | face x y =>
      change e ∈ ((stageN ζ n).stepFace x y).UR at he
      change f ∈ ((stageN ζ n).stepFace x y).LR at hf
      rw [stepFace_UR] at he
      rw [stepFace_LR] at hf
      change (((stageN ζ n).stepFace x y).edge e).tail ≠ (((stageN ζ n).stepFace x y).edge f).head
      rw [face_old _ x y (edge_lt_of_mem_LR hf)]
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi' : i < y := List.mem_range.1 hi
        rw [face_mR _ x y hi']
        have := (edge_ends_lt (edge_lt_of_mem_LR hf)).2
        simp only
        omega
      · rw [face_old _ x y (edge_lt_of_mem_UR he)]
        exact ih e he f hf

/-- The first upper-right edge starts at the head of the active edge. -/
theorem tail_UR_head_eq_active {s : KState} (hs : Inv s) {e0 : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e0 :: UR') : (s.edge e0).tail = (s.edge s.active).head := by
  have h := hs.ur_chain
  rw [hUR] at h
  simp only [urV, hUR, List.map_cons] at h
  cases UR' with
  | nil => simpa using h
  | cons e1 UR'' =>
    simp only [List.map_cons, List.dropLast_cons_cons] at h
    exact (List.cons.inj h).1

/-- Consecutive edges of the upper-left boundary are consecutive in the path. -/
theorem ul_chain {s : KState} (hg : Good s) (j : ℕ) (hj : j + 1 < s.UL.length) :
    (s.edge s.UL[j + 1]).tail = (s.edge s.UL[j]).head := by
  obtain ⟨a0, t1, t2, b, h1, -⟩ := hg.geo.ex
  have := Walk.step h1 j (by simpa using hj)
  simpa [vt_fwd, en_fwd] using this

/-- After a face step with `fm = 0` and `fj ≥ 1`, the new active edge starts at the head of an edge of
the old upper-left boundary. -/
theorem face_active_tail {s : KState} (hg : Good s) (x y : ℕ) (hm : fm s x = 0) (hj : 1 ≤ fj s x) :
    ∃ f ∈ s.UL, ((s.stepFace x y).edge (s.stepFace x y).active).tail = (s.edge f).head := by
  have hs := hg.inv
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.wf.ne
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  refine ⟨s.UL[fj s x - 1], List.getElem_mem _, ?_⟩
  have hl := face_lam s x y
  rw [hm, Nat.add_zero] at hl
  rw [active_stepFace, hm, Nat.add_zero, hl]
  have hu : fu s x = (s.edge s.UL[fj s x]).tail := by
    unfold fu
    have := List.head?_drop (l := s.UL) (i := fj s x)
    have hh : (List.drop (fj s x) s.UL).headD 0 = s.UL[fj s x] := by
      simp [List.headD_eq_head?_getD, this, hjk]
    rw [hh]
  simp only [faceLam, hm, lt_irrefl, if_false]
  rw [hu]
  have := ul_chain hg (fj s x - 1) (by omega)
  have e1 : fj s x - 1 + 1 = fj s x := by omega
  simp only [e1] at this
  exact this

/-- After a face step with `0 < fm`, the upper-left boundary consists of edges with new tails. -/
theorem face_UL_new {s : KState} (hs : Inv s) (x y : ℕ) (hm : 0 < fm s x) :
    ∀ e ∈ (s.stepFace x y).UL, s.nv ≤ ((s.stepFace x y).edge e).tail := by
  intro e he
  have hj : fj s x = 0 := faceM_pos hm
  rw [stepFace_UL, hj] at he
  simp only [List.take_zero, List.nil_append, List.mem_singleton] at he
  subst he
  rw [face_lam]
  simp [faceLam, hm]

theorem lamId_zero (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, active]

/-- If the first step is a face step, the edge `0` is never again in the upper-left boundary. -/
theorem zero_not_mem_UL (ζ : ℕ → Step) {x y : ℕ} (h0 : ζ 0 = Step.face x y) :
    ∀ n, 1 ≤ n → 0 ∉ (stageN ζ n).UL := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [stageN_succ, h0]
    have h1 : (stageN ζ 0) = KState.init := rfl
    change 0 ∉ ((stageN ζ 0).stepFace x y).UL
    rw [stepFace_UL, h1]
    have : fj KState.init x = 0 := by simp [fj, faceJ, KState.init]
    rw [this]
    simp [KState.init]
    omega
  | succ n hn ih =>
    have hs := (good_stageN ζ n).inv
    rw [stageN_succ]
    generalize hz : ζ n = z
    cases z with
    | east =>
      change 0 ∉ (stageN ζ n).stepEast.UL
      cases hUR : (stageN ζ n).UR with
      | nil =>
        rw [(stepEast_nil_fields _ hUR).2.1]
        simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨ih, ?_⟩
        have h3 := lamId_lt ζ 0
        rw [lamId_zero] at h3
        have := stageN_E_mono ζ (Nat.zero_le n)
        omega
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.1]
        simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨ih, ?_⟩
        intro h00
        subst h00
        have hmiss := hs.wf.ur 0 (by rw [hUR]; simp)
        have hp := stageN_present ζ (Nat.zero_le n) (lamId_lt ζ 0) (lamId_present ζ 0)
        rw [lamId_zero] at hp
        rw [hp] at hmiss
        simp at hmiss
    | face x' y' =>
      change 0 ∉ ((stageN ζ n).stepFace x' y').UL
      rw [stepFace_UL]
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun hmem => ih (List.mem_of_mem_take hmem), ?_⟩
      have h3 := lamId_lt ζ 0
      rw [lamId_zero] at h3
      have := stageN_E_mono ζ (Nat.zero_le n)
      omega


/-- The vertices on the outer cycle: tails of `UL`, `UR` edges and heads of `LR`, `LL` edges. -/
theorem intV_iff (s : KState) (v : ℕ) :
    IntV s v ↔ (∀ e ∈ s.UL, (s.edge e).tail ≠ v) ∧ (∀ e ∈ s.UR, (s.edge e).tail ≠ v) ∧
      (∀ e ∈ s.LR, (s.edge e).head ≠ v) ∧ (∀ e ∈ s.LL, (s.edge e).head ≠ v) := by
  unfold IntV outerCycle
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
    · have := h (2 * e) (by simp [he]); rwa [vt_fwd] at this
    · have := h (2 * e) (by simp [he]); rwa [vt_fwd] at this
    · have := h (2 * e + 1) (by simp [he]); rwa [vt_bwd] at this
    · have := h (2 * e + 1) (by simp [he]); rwa [vt_bwd] at this
  · rintro ⟨h1, h2, h3, h4⟩ d hd
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hd
    rcases hd with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · rw [vt_fwd]; exact h1 e he
    · rw [vt_fwd]; exact h2 e he
    · rw [vt_bwd]; exact h3 e he
    · rw [vt_bwd]; exact h4 e he

/-- **Interior of the head of `λ_s`.**  If the upper-right boundary is non-empty at time `s` and empty at
a later time `I ≤ J`, and the upper-left boundary at time `J` has only new tails, then the head of `λ_s`
is off the outer cycle of the stage `J`. -/
theorem intV_head_lam (ζ : ℕ → Step) {s I J : ℕ} (hsI : s ≤ I) (hIJ : I ≤ J)
    (hURs : (stageN ζ s).UR ≠ []) (hI : (stageN ζ I).UR = [])
    (hUL : ∀ e ∈ (stageN ζ J).UL, (stageN ζ s).nv ≤ ((stageN ζ J).edge e).tail) :
    IntV (stageN ζ J) (endId ζ s true) := by
  have hsJ : s ≤ J := hsI.trans hIJ
  have hact_lt : (stageN ζ s).active < (stageN ζ s).E.length := lamId_lt ζ s
  have hv_lt : endId ζ s true < (stageN ζ s).nv := (edge_ends_lt hact_lt).2
  have hv_eq : endId ζ s true = ((stageN ζ s).edge (stageN ζ s).active).head := rfl
  rw [intV_iff]
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · have := hUL e he; omega
  · have h1 := ur_tail_new ζ hI J hIJ e he
    have h2 := stageN_nv_mono ζ hsI
    omega
  · rcases lr_head_new ζ s J hsJ e he with h | h
    · rw [(stageN_edge_ends ζ hsJ (edge_lt_of_mem_LR h)).2]
      cases hUR : (stageN ζ s).UR with
      | nil => exact absurd hUR hURs
      | cons e0 UR' =>
        have := tail_UR_head_eq_active (good_stageN ζ s).inv hUR
        rw [hv_eq, ← this]
        exact fun h' => noTailHead ζ s e0 (by rw [hUR]; simp) e h h'.symm
    · omega
  · have hJ := (good_stageN ζ J).inv
    have hlt : (stageN ζ s).active < (stageN ζ J).E.length :=
      lt_of_lt_of_le hact_lt (stageN_E_mono ζ hsJ)
    have hp := stageN_present ζ hsJ hact_lt (lamId_present ζ s)
    have h1 := hJ.src_pres _ hlt hp
    rw [(stageN_edge_ends ζ hsJ hact_lt).2, ← hv_eq] at h1
    intro heq
    apply h1
    rw [← heq]
    obtain ⟨_, h2⟩ := hJ.src_ll e he
    exact h2


/-- The tail of `λ_T` is the head of an earlier `λ_s` (`1 ≤ s < T`), under the following hypotheses: the
upper-right boundary is non-empty at times `1, …, T`, the first step is a face step, and if step `T` is a
face step `(x, y)` then `x + 2 ≤ |UL|` at time `T - 1`. -/
theorem tail_eq_head_lam (ζ : ℕ → Step) {T : ℕ} (hT : 1 ≤ T)
    (hUR : (stageN ζ T).UR ≠ []) (hface0 : ∃ x y, ζ 0 = Step.face x y)
    (hL : ∀ x y, ζ (T - 1) = Step.face x y → x + 2 ≤ (stageN ζ (T - 1)).UL.length) :
    ∃ s, 1 ≤ s ∧ s < T ∧ endId ζ T false = endId ζ s true := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hn : n + 1 - 1 = n := by omega
  rw [hn] at hL
  have hs := (good_stageN ζ n).inv
  have hg := good_stageN ζ n
  have hdef : endId ζ (n + 1) false =
      ((stageN ζ (n + 1)).edge (stageN ζ (n + 1)).active).tail := rfl
  rw [stageN_succ] at hUR hdef
  generalize hz : ζ n = z at hUR hL hdef
  cases z with
  | east =>
    change (stageN ζ n).stepEast.UR ≠ [] at hUR
    cases hUR' : (stageN ζ n).UR with
    | nil => rw [(stepEast_nil_fields _ hUR').2.2.1] at hUR; exact absurd rfl hUR
    | cons e0 UR' =>
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · simp [stageN, KState.init] at hUR'
        · exact h
      refine ⟨n, hn1, by omega, ?_⟩
      have hact : (stageN ζ n).stepEast.active = e0 := active_stepEast_cons hUR'
      change endId ζ (n + 1) false = _
      rw [hdef]
      change ((stageN ζ n).stepEast.edge (stageN ζ n).stepEast.active).tail = _
      rw [hact]
      have he0 : e0 < (stageN ζ n).E.length := edge_lt_of_mem_UR (by rw [hUR']; simp)
      have := (step_edge_ends _ hs Step.east he0).1
      change ((stageN ζ n).stepEast.edge e0).tail = _ at this
      rw [this, tail_UR_head_eq_active hs hUR']
      rfl
  | face x y =>
    have hx := hL x y rfl
    have hm : fm (stageN ζ n) x = 0 := by unfold fm faceM; omega
    have hj : 1 ≤ fj (stageN ζ n) x := by unfold fj faceJ; omega
    obtain ⟨f, hf, hft⟩ := face_active_tail hg x y hm hj
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exfalso
        have : (stageN ζ 0).UL.length = 1 := by simp [stageN, KState.init]
        omega
      · exact h
    have hflt : f < (stageN ζ n).E.length := edge_lt_of_mem_UL hf
    have hfp : ((stageN ζ n).edge f).missing = false := hs.wf.ul f hf
    obtain ⟨i, hi, hif⟩ := present_is_lam ζ n f hflt hfp
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exfalso
        rw [lamId_zero] at hif
        obtain ⟨x0, y0, h0⟩ := hface0
        exact zero_not_mem_UL ζ h0 n hn1 (hif ▸ hf)
      · exact h
    refine ⟨i, hi1, by omega, ?_⟩
    change endId ζ (n + 1) false = _
    rw [hdef]
    change (((stageN ζ n).stepFace x y).edge ((stageN ζ n).stepFace x y).active).tail = _
    rw [hft, ← hif, (stageN_edge_ends ζ hi (lamId_lt ζ i)).2]
    rfl

end Internal.LocalLimit.Exhaust

end BipolarBusemann

end
