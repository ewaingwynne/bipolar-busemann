module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructMain

/-!
# The boundary interface and the flag change of the activated stubs (packet G-ST)

For `T = stageN ζ n ≤ S = stageN ζ (n + j)` the old edges that lie on the boundary of `S` are described by two
numbers `k` and `r`:

* `S.UL = T.UL.take k ++ Y`, where the old edges of `Y` are in `T.UL.drop k` (the consumed, "interface" part of the
  `UL` of `T`, which contains the old active edge) or are activated stubs `T.UR.take r`;
* `S.UR = X ++ T.UR.drop r` with `X` new edges: the first `r` stubs of `T.UR` have been activated by east steps;
* the flag change: the activated stubs `T.UR.take r` are missing in `T` and present in `S`; every other old edge keeps
  its flag.

`IsIface T k r d` describes the possible insertion corners: forward darts of the interface part of `UL`, of the
activated stubs and the first non-activated stub, and the reverse of the last `LR` edge once every stub is activated.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- the boundary invariant with the interface parameters `k` (kept part of `UL`) and `r` (activated stubs) -/
structure FInv (T S : KState) (k r : ℕ) : Prop where
  hk : k < T.UL.length
  hr : r ≤ T.UR.length
  ul : ∃ Y, S.UL = T.UL.take k ++ Y ∧ Y ≠ [] ∧
    ∀ e ∈ Y, T.E.length ≤ e ∨ e ∈ T.UL.drop k ∨ e ∈ T.UR.take r
  ur : ∃ X, S.UR = X ++ T.UR.drop r ∧ ∀ e ∈ X, T.E.length ≤ e
  lr : ∃ X, S.LR = T.LR ++ X ∧ ∀ e ∈ X, T.E.length ≤ e
  fl1 : ∀ e ∈ T.UR.take r, (T.edge e).missing = true ∧ (S.edge e).missing = false
  fl2 : ∀ e < T.E.length, e ∉ T.UR.take r → (S.edge e).missing = (T.edge e).missing

/-- the possible insertion corners given the interface parameters -/
def IsIface (T : KState) (k r d : ℕ) : Prop :=
  (∃ e ∈ T.UL.drop k, d = 2 * e) ∨ (∃ e ∈ T.UR.take (r + 1), d = 2 * e) ∨
    (r = T.UR.length ∧ d = 2 * lastLR T + 1)

theorem IsIface.mono {T : KState} {k k' r r' d : ℕ} (hk : k' ≤ k) (hr : r ≤ r') (hr' : r' ≤ T.UR.length)
    (h : IsIface T k r d) :
    IsIface T k' r' d := by
  rcases h with ⟨e, he, hd⟩ | ⟨e, he, hd⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨e, ?_, hd⟩
    have : T.UL.drop k = (T.UL.drop k').drop (k - k') := by rw [List.drop_drop]; congr 1; omega
    rw [this] at he
    exact (List.drop_sublist _ _).subset he
  · exact Or.inr (Or.inl ⟨e, (List.take_sublist_take_left (by omega)).subset he, hd⟩)
  · exact Or.inr (Or.inr ⟨by omega, h2⟩)

theorem cHead_eq {S : KState} (hS : Good S) (x : ℕ) :
    ∃ hj : fj S x < S.UL.length, cHead S x = 2 * S.UL[fj S x] := by
  have hk : 0 < S.UL.length := List.length_pos_of_ne_nil hS.inv.wf.ne
  have hj : fj S x < S.UL.length := faceJ_lt x hk
  refine ⟨hj, ?_⟩
  rw [cHead, List.drop_eq_getElem_cons hj]
  rfl

theorem FInv.init {T : KState} (hT : Good T) : ∃ k, FInv T T k 0 := by
  have hne := hT.inv.wf.ne
  obtain ⟨Z, a, hZ⟩ : ∃ Z a, T.UL = Z ++ [a] :=
    ⟨T.UL.dropLast, T.UL.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  refine ⟨Z.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ]; simp
  · simp
  · refine ⟨[a], ?_, by simp, ?_⟩
    · rw [hZ]; simp
    · intro e he
      right; left
      rw [hZ]; simpa using he
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · intro e he; simp at he
  · intro e _ _; rfl

/-- the conclusion of one step of the interface invariant -/
def FStep (T S : KState) (k r : ℕ) (t : Step) : Prop :=
  ∃ k' r', FInv T (S.step t) k' r' ∧ k' ≤ k ∧ r ≤ r' ∧
    (∀ d, d < 2 * T.E.length → d ∈ outStep S t → IsIface T k' r' d) ∧
    (∀ x y, t = Step.face x y → ∀ e ∈ S.UL.drop (fj S x), e < T.E.length →
      e ∈ T.UL.drop k' ∨ e ∈ T.UR.take r')

theorem FInv.stepEastCons {T S : KState} {k r : ℕ} (hT : Good T) (hS : Good S)
    (hle : T.E.length ≤ S.E.length) (h : FInv T S k r) {e : ℕ} {UR' : List ℕ} (hUR : S.UR = e :: UR') : FStep T S k r Step.east := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields S e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hS.inv.wf hUR
  obtain ⟨Y, hY, hYne, hY2⟩ := h.ul
  obtain ⟨X, hX, hX2⟩ := h.ur
  have hpres : ∀ f < S.E.length, (S.edge f).missing = false → (S.stepEast.edge f).missing = false :=
    fun f hf hm => step_present S hS.inv Step.east hf hm
  have hnochange : ∀ f < S.E.length, f ≠ e → (S.stepEast.edge f).missing = (S.edge f).missing :=
    fun f _ hf => hmiss f hf
  have hURlt : ∀ f ∈ T.UR, f < T.E.length := fun f hf => hT.inv.wf.lt f (by simp [hf])
  have hTle := h.hr
  cases hXc : X with
  | cons x0 X' =>
    rw [hXc] at hX
    have hboth : x0 = e ∧ X' ++ T.UR.drop r = UR' := by
      have := hX.symm.trans hUR
      simpa using this
    have hex : e = x0 := hboth.1.symm
    have hUR'e : UR' = X' ++ T.UR.drop r := hboth.2.symm
    have hx0 : T.E.length ≤ x0 := hX2 x0 (by rw [hXc]; simp)
    refine ⟨k, r, ⟨h.hk, h.hr, ⟨Y ++ [e], ?_, by simp, ?_⟩, ⟨X', ?_, fun f hf => hX2 f (by rw [hXc]; simp [hf])⟩,
      ?_, ?_, ?_⟩, le_rfl, le_rfl, ?_⟩
    · show S.stepEast.UL = _
      rw [hUL, hY]; simp
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hY2 f hf
      · left; have : f = e := by simpa using hf
        omega
    · show S.stepEast.UR = _
      rw [hUR', hUR'e]
    · obtain ⟨Z, hZ, hZ2⟩ := h.lr
      exact ⟨Z, by show S.stepEast.LR = _; rw [hLR, hZ], hZ2⟩
    · intro f hf
      obtain ⟨a, b⟩ := h.fl1 f hf
      exact ⟨a, hpres f (by have := hURlt f (List.mem_of_mem_take hf); omega) b⟩
    · intro f hf hn
      have hfS : f < S.E.length := by omega
      have : f ≠ e := by omega
      exact (hnochange f hfS this).trans (h.fl2 f hf hn)
    · refine ⟨fun d _ hd => ?_, fun x y hxy => absurd hxy (by simp)⟩
      simp [outStep, hUR] at hd
  | nil =>
    rw [hXc] at hX
    simp only [List.nil_append] at hX
    have hr : r < T.UR.length := by
      by_contra hcon
      rw [List.drop_eq_nil_of_le (by omega)] at hX
      rw [hX] at hUR; simp at hUR
    have hdr : T.UR.drop r = T.UR[r] :: T.UR.drop (r + 1) := List.drop_eq_getElem_cons hr
    rw [hdr] at hX
    have hboth : T.UR[r] = e ∧ T.UR.drop (r + 1) = UR' := List.cons.inj (hX.symm.trans hUR)
    have hex : e = T.UR[r] := hboth.1.symm
    have hUR'e : UR' = T.UR.drop (r + 1) := hboth.2.symm
    have heT : T.UR[r] ∈ T.UR.take (r + 1) := by
      rw [List.take_succ_eq_append_getElem hr]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    refine ⟨k, r + 1, ⟨h.hk, by omega, ⟨Y ++ [e], ?_, by simp, ?_⟩, ⟨[], ?_, by simp⟩, ?_, ?_, ?_⟩, le_rfl,
      Nat.le_succ _, ?_⟩
    · show S.stepEast.UL = _
      rw [hUL, hY]; simp
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · rcases hY2 f hf with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ((List.take_sublist_take_left (Nat.le_succ r)).subset h1))
      · right; right
        have : f = e := by simpa using hf
        rw [this, hex]; exact heT
    · show S.stepEast.UR = _
      rw [hUR', hUR'e]; simp
    · obtain ⟨Z, hZ, hZ2⟩ := h.lr
      exact ⟨Z, by show S.stepEast.LR = _; rw [hLR, hZ], hZ2⟩
    · intro f hf
      rw [List.take_succ_eq_append_getElem hr] at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨a, b⟩ := h.fl1 f hf
        exact ⟨a, hpres f (by have := hURlt f (List.mem_of_mem_take hf); omega) b⟩
      · have hfe : f = e := by rw [hex]; simpa using hf
        rw [hfe]
        exact ⟨hT.inv.wf.ur e (by rw [hex]; exact List.getElem_mem hr), hem⟩
    · intro f hf hn
      rw [List.take_succ_eq_append_getElem hr] at hn
      have hn1 : f ∉ T.UR.take r := fun hh => hn (List.mem_append_left _ hh)
      have hn2 : f ≠ T.UR[r] := fun hh =>
        hn (by rw [hh]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hfS : f < S.E.length := by omega
      exact (hnochange f hfS (by rw [hex]; exact hn2)).trans (h.fl2 f hf hn1)
    · refine ⟨fun d _ hd => ?_, fun x y hxy => absurd hxy (by simp)⟩
      simp [outStep, hUR] at hd

theorem lastLR_old {T S : KState} (hlr : ∃ X, S.LR = T.LR ++ X ∧ ∀ e ∈ X, T.E.length ≤ e)
    (hd : 2 * lastLR S + 1 < 2 * T.E.length) : lastLR S = lastLR T := by
  obtain ⟨X, hX, hX2⟩ := hlr
  by_cases hXn : X = []
  · simp [lastLR, hX, hXn]
  · exfalso
    have hl : lastLR S = X.getLast hXn := by
      simp [lastLR, hX, List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil hXn]
    have := hX2 _ (List.getLast_mem hXn)
    omega

theorem FInv.stepEastNil {T S : KState} {k r : ℕ} (hT : Good T) (hS : Good S)
    (hle : T.E.length ≤ S.E.length) (h : FInv T S k r) (hUR : S.UR = []) :
    FStep T S k r Step.east := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields S hUR
  obtain ⟨Y, hY, hYne, hY2⟩ := h.ul
  obtain ⟨X, hX, hX2⟩ := h.ur
  rw [hUR] at hX
  have hXn : X = [] := (List.append_eq_nil_iff.mp hX.symm).1
  have hdr : T.UR.drop r = [] := (List.append_eq_nil_iff.mp hX.symm).2
  have hrl : r = T.UR.length := by
    have := h.hr
    have h2 := List.drop_eq_nil_iff.mp hdr
    omega
  have hold : ∀ f < S.E.length, S.stepEast.edge f = S.edge f :=
    fun f hf => edge_of_E_append S S.stepEast _ hE hf
  have hURlt : ∀ f ∈ T.UR, f < T.E.length := fun f hf => hT.inv.wf.lt f (by simp [hf])
  refine ⟨k, r, ⟨h.hk, h.hr, ⟨Y ++ [S.E.length], ?_, by simp, ?_⟩, ⟨[], ?_, by simp⟩, ?_, ?_, ?_⟩, le_rfl, le_rfl, ?_⟩
  · change S.stepEast.UL = _
    rw [hUL, hY]; simp
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hY2 f hf
    · left; have : f = S.E.length := by simpa using hf
      omega
  · change S.stepEast.UR = _
    rw [hUR']; simp [hdr]
  · obtain ⟨Z, hZ, hZ2⟩ := h.lr
    refine ⟨Z ++ [S.E.length], by change S.stepEast.LR = _; rw [hLR, hZ]; simp, ?_⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hZ2 f hf
    · have : f = S.E.length := by simpa using hf
      omega
  · intro f hf
    obtain ⟨a, b⟩ := h.fl1 f hf
    refine ⟨a, ?_⟩
    have hfl : f < S.E.length := by have := hURlt f (List.mem_of_mem_take hf); omega
    exact (congrArg ERec.missing (hold f hfl)).trans b
  · intro f hf hn
    have hfl : f < S.E.length := by omega
    exact (congrArg ERec.missing (hold f hfl)).trans (h.fl2 f hf hn)
  · refine ⟨fun d hd hmem => ?_, fun x y hxy => absurd hxy (by simp)⟩
    simp only [outStep, hUR, if_true, Set.mem_singleton_iff] at hmem
    have hlr : S.LR ≠ [] := hS.inv.lrne
    rw [qHead_nil hUR hlr] at hmem
    right; right
    refine ⟨hrl, ?_⟩
    rw [hmem, lastLR_old h.lr (by omega)]

theorem mem_drop_mono {l : List ℕ} {k k' e : ℕ} (hk : k' ≤ k) (he : e ∈ l.drop k) : e ∈ l.drop k' := by
  have : l.drop k = (l.drop k').drop (k - k') := by rw [List.drop_drop]; congr 1; omega
  rw [this] at he
  exact (List.drop_sublist _ _).subset he

theorem qHead_iface {T S : KState} {k r : ℕ} (hS : Good S) (h : FInv T S k r) {d : ℕ}
    (hd : d < 2 * T.E.length) (hq : d = qHead S) (k0 : ℕ) : IsIface T k0 r d := by
  obtain ⟨X, hX, hX2⟩ := h.ur
  cases hXc : X with
  | cons x0 X' =>
    exfalso
    rw [hXc] at hX
    rw [qHead_cons (e := x0) (R := X' ++ T.UR.drop r) (by rw [hX]; rfl)] at hq
    have := hX2 x0 (by rw [hXc]; simp)
    omega
  | nil =>
    rw [hXc] at hX
    simp only [List.nil_append] at hX
    by_cases hr : r < T.UR.length
    · rw [List.drop_eq_getElem_cons hr] at hX
      rw [qHead_cons hX] at hq
      right; left
      refine ⟨T.UR[r], ?_, hq⟩
      rw [List.take_succ_eq_append_getElem hr]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hrl : r = T.UR.length := by have := h.hr; omega
      rw [List.drop_eq_nil_of_le (by omega)] at hX
      rw [qHead_nil hX hS.inv.lrne] at hq
      right; right
      exact ⟨hrl, by rw [hq, lastLR_old h.lr (by omega)]⟩

theorem FInv.stepFace {T S : KState} {k r : ℕ} (hT : Good T) (hS : Good S)
    (hle : T.E.length ≤ S.E.length) (h : FInv T S k r) (x y : ℕ) : FStep T S k r (Step.face x y) := by
  obtain ⟨Y, hY, hYne, hY2⟩ := h.ul
  obtain ⟨X, hX, hX2⟩ := h.ur
  have hk := h.hk
  have hURlt : ∀ f ∈ T.UR, f < T.E.length := fun f hf => hT.inv.wf.lt f (by simp [hf])
  have hold : ∀ f < S.E.length, (S.stepFace x y).edge f = S.edge f := fun f hf => face_old S x y hf
  obtain ⟨hj, hcH⟩ := cHead_eq hS x
  have hlt : (T.UL.take k).length = k := by simp; omega
  have hmemdrop : ∀ e ∈ S.UL.drop (fj S x), e ∈ T.UL.drop (fj S x) ∨ e ∈ Y := by
    intro e he
    rw [hY, List.drop_append] at he
    rcases List.mem_append.mp he with h1 | h1
    · left
      rw [List.drop_take] at h1
      exact (List.take_sublist _ _).subset h1
    · right; exact (List.drop_sublist _ _).subset h1
  have htake : S.UL.take (fj S x) = T.UL.take (min (fj S x) k) ++ Y.take (fj S x - k) := by
    rw [hY, List.take_append, List.take_take, hlt]
  have hmin : min (fj S x) k ≤ k := min_le_right _ _
  refine ⟨min (fj S x) k, r, ⟨by omega, h.hr, ⟨Y.take (fj S x - k) ++ [S.E.length + fm S x], ?_, by simp, ?_⟩,
    ⟨(List.range y).map (fun i => S.E.length + fm S x + 1 + i) ++ X, ?_, ?_⟩, ?_, ?_, ?_⟩,
    hmin, le_rfl, ?_⟩
  · change (S.stepFace x y).UL = _
    rw [stepFace_UL, htake]; simp
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases hY2 e ((List.take_sublist _ _).subset he) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (mem_drop_mono hmin h1))
      · exact Or.inr (Or.inr h1)
    · left
      have : e = S.E.length + fm S x := by simpa using he
      omega
  · change (S.stepFace x y).UR = _
    rw [stepFace_UR, hX]; simp
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp he
      omega
    · exact hX2 e he
  · obtain ⟨Z, hZ, hZ2⟩ := h.lr
    exact ⟨Z, by change (S.stepFace x y).LR = _; rw [stepFace_LR, hZ], hZ2⟩
  · intro f hf
    obtain ⟨a, b⟩ := h.fl1 f hf
    refine ⟨a, ?_⟩
    have hfl : f < S.E.length := by have := hURlt f (List.mem_of_mem_take hf); omega
    exact (congrArg ERec.missing (hold f hfl)).trans b
  · intro f hf hn
    have hfl : f < S.E.length := by omega
    exact (congrArg ERec.missing (hold f hfl)).trans (h.fl2 f hf hn)
  · refine ⟨fun d hd hmem => ?_, fun x' y' hxy e he hel => ?_⟩
    swap
    · obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using hxy
      rcases hmemdrop e he with h1 | h1
      · exact Or.inl (mem_drop_mono (min_le_left _ _) h1)
      · rcases hY2 e h1 with h2 | h2 | h2
        · omega
        · exact Or.inl (mem_drop_mono hmin h2)
        · exact Or.inr h2
    simp only [outStep, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hdc | hdq
    · have hdm : 2 * S.UL[fj S x] = d := by rw [← hcH, hdc]
      have hmem1 : S.UL[fj S x] ∈ S.UL.drop (fj S x) := by
        rw [List.drop_eq_getElem_cons hj]; exact List.mem_cons_self ..
      rcases hmemdrop _ hmem1 with h1 | h1
      · exact Or.inl ⟨_, mem_drop_mono (min_le_left _ _) h1, hdm.symm⟩
      · rcases hY2 _ h1 with h2 | h2 | h2
        · omega
        · exact Or.inl ⟨_, mem_drop_mono hmin h2, hdm.symm⟩
        · exact Or.inr (Or.inl ⟨_, (List.take_sublist_take_left (Nat.le_succ r)).subset h2, hdm.symm⟩)
    · exact qHead_iface hS h hd hdq _

theorem FInv.step {T S : KState} {k r : ℕ} (hT : Good T) (hS : Good S) (hle : T.E.length ≤ S.E.length)
    (h : FInv T S k r) (t : Step) : FStep T S k r t := by
  cases t with
  | east =>
    cases hUR : S.UR with
    | cons e UR' => exact FInv.stepEastCons hT hS hle h hUR
    | nil => exact FInv.stepEastNil hT hS hle h hUR
  | face x y => exact FInv.stepFace hT hS hle h x y

/-- **The interface description along a run.**  For `T = stageN ζ n`, `S = stageN ζ (n + j)`: there are `k` and `r`
with `FInv T S k r`, and every insertion corner is an `IsIface T k r` dart. -/
theorem iface_stageN (ζ : ℕ → Step) (n j : ℕ) :
    ∃ k r, FInv (stageN ζ n) (stageN ζ (n + j)) k r ∧
      ∀ d, InsCorner (stageN ζ n) (stageN ζ (n + j)) d → IsIface (stageN ζ n) k r d := by
  induction j with
  | zero =>
    obtain ⟨k, hk⟩ := FInv.init (good_stageN ζ n)
    exact ⟨k, 0, hk, fun d hd => absurd rfl hd.2⟩
  | succ j ih =>
    obtain ⟨k, r, hF, hI⟩ := ih
    have hS := good_stageN ζ (n + j)
    have hle := stageN_E_mono ζ (Nat.le_add_right n j)
    obtain ⟨k', r', hF', hk, hr, hout, -⟩ := FInv.step (good_stageN ζ n) hS hle hF (ζ (n + j))
    refine ⟨k', r', hF', fun d hd => ?_⟩
    have hS' : stageN ζ (n + (j + 1)) = (stageN ζ (n + j)).step (ζ (n + j)) := rfl
    by_cases hdo : d ∈ outStep (stageN ζ (n + j)) (ζ (n + j))
    · exact hout d hd.1 hdo
    · have hdS : d < 2 * (stageN ζ (n + j)).E.length := by have := hd.1; omega
      have := leftNb_step_agree hS (ζ (n + j)) hdS hdo
      rw [hS'] at hd
      exact (hI d ⟨hd.1, by rw [← this]; exact hd.2⟩).mono hk hr (hF'.hr)

end KState

end BipolarBusemann

end
