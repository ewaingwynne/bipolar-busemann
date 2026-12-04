module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetStructIns

/-!
# The block of new darts at an old dart (packet G-ST, the cycle equation)

`IsBlock T S d B`: the rotation of `S`, started at the old dart `d` of `T`, passes through the new-only darts
`B = [b₁, …, b_k]` (indices `≥ 2 |T.E|`) and then returns to the old dart `T.leftNb d`.  So the rotation cycle of
`S` at a vertex is the rotation cycle of `T` at that vertex in which, after each old dart `d`, the block `B(d)` is
inserted.

* `isBlock_exists`, `isBlock_unique`: every old dart has exactly one block (`firstRet_stageN`);
* `insCorner_iff`: `d` is an insertion corner exactly when its block is non-empty;
* `InsAt`, `insAt_unique`: **(a)** and **(b)**: at most one block per vertex, at a top dart of `T`;
* `glue_ins_fn`: the vertex function `v ↦ some (corner, block)`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- the block of new-only darts inserted after the old dart `d` -/
def IsBlock (T S : KState) (d : ℕ) (B : List ℕ) : Prop :=
  (∀ i (hi : i < B.length), S.rotIter? (i + 1) d = some B[i] ∧ 2 * T.E.length ≤ B[i]) ∧
    S.rotIter? (B.length + 1) d = T.leftNb d

theorem rotIter_one (S : KState) (d : ℕ) : S.rotIter? 1 d = S.leftNb d := by
  simp [rotIter?]

theorem isBlock_exists {T S : KState} (hT : Good T) (hFR : SameStart.FirstRet T S) {d : ℕ}
    (hd : d < 2 * T.E.length) : ∃ B, IsBlock T S d B := by
  obtain ⟨m, hm, hr, hmin⟩ := hFR d hd
  have hTl : ∃ y, T.leftNb d = some y := ⟨_, leftNb_eq_rot hT ⟨d, hd⟩⟩
  obtain ⟨y, hy⟩ := hTl
  have hex : ∀ i, i ≤ m → ∃ w, S.rotIter? i d = some w := fun i hi =>
    rotIter_some_of_le hi (by rw [hr, hy])
  refine ⟨(List.range (m - 1)).map (fun i => (S.rotIter? (i + 1) d).getD 0), ?_, ?_⟩
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    obtain ⟨w, hw⟩ := hex (i + 1) (by omega)
    have hnl := hmin (i + 1) (by omega) (by omega) w hw
    simp only [List.getElem_map, List.getElem_range, hw, Option.getD_some]
    exact ⟨trivial, by omega⟩
  · simp only [List.length_map, List.length_range]
    rw [show m - 1 + 1 = m by omega, hr]

theorem isBlock_unique {T S : KState} {d : ℕ} {B B' : List ℕ} (hT : Good T) (hd : d < 2 * T.E.length)
    (h : IsBlock T S d B) (h' : IsBlock T S d B') : B = B' := by
  have hlt : ∀ {C C' : List ℕ}, IsBlock T S d C → IsBlock T S d C' → ¬ C.length < C'.length := by
    intro C C' hC hC' hlt
    obtain ⟨h1, h2⟩ := hC'.1 C.length hlt
    have h3 := hC.2
    rw [h1] at h3
    have h4 : T.leftNb d = some C'[C.length] := h3.symm
    have := leftNb_lt hT hd h4
    omega
  have hl : B.length = B'.length := by
    rcases lt_trichotomy B.length B'.length with h1 | h1 | h1
    · exact absurd h1 (hlt h h')
    · exact h1
    · exact absurd h1 (hlt h' h)
  refine List.ext_getElem hl (fun i hi hi' => ?_)
  have e1 := (h.1 i hi).1
  have e2 := (h'.1 i hi').1
  rw [e1] at e2
  exact Option.some.inj e2

theorem insBlock_iff {T S : KState} (hT : Good T) {d : ℕ} (hd : d < 2 * T.E.length) {B : List ℕ}
    (h : IsBlock T S d B) : S.leftNb d ≠ T.leftNb d ↔ B ≠ [] := by
  obtain ⟨y, hy⟩ : ∃ y, T.leftNb d = some y := ⟨_, leftNb_eq_rot hT ⟨d, hd⟩⟩
  have hyl := leftNb_lt hT hd hy
  constructor
  · intro hne hB
    subst hB
    apply hne
    have := h.2
    simpa [rotIter_one] using this
  · intro hB heq
    have hpos : 0 < B.length := List.length_pos_of_ne_nil hB
    obtain ⟨h1, h2⟩ := h.1 0 hpos
    rw [rotIter_one, heq, hy] at h1
    have := Option.some.inj h1
    omega

/-- the insertion at the vertex `v` of the later stage: corner dart `d` (an old dart at `v`) and the non-empty block `B`
of new darts that the rotation of `S` inserts after `d` -/
def InsAt (T S : KState) (v d : ℕ) (B : List ℕ) : Prop :=
  d < 2 * T.E.length ∧ S.vt d = v ∧ B ≠ [] ∧ IsBlock T S d B

theorem stage_isBlock_exists (ζ : ℕ → Step) (n j : ℕ) {d : ℕ} (hd : d < 2 * (stageN ζ n).E.length) :
    ∃ B, IsBlock (stageN ζ n) (stageN ζ (n + j)) d B :=
  isBlock_exists (good_stageN ζ n) (firstRet_stageN ζ n j) hd

theorem stage_insCorner_iff (ζ : ℕ → Step) (n j : ℕ) {d : ℕ} (hd : d < 2 * (stageN ζ n).E.length)
    {B : List ℕ} (h : IsBlock (stageN ζ n) (stageN ζ (n + j)) d B) :
    InsCorner (stageN ζ n) (stageN ζ (n + j)) d ↔ B ≠ [] :=
  ⟨fun hc => (insBlock_iff (good_stageN ζ n) hd h).1 hc.2,
    fun hB => ⟨hd, (insBlock_iff (good_stageN ζ n) hd h).2 hB⟩⟩

/-- **(a)**: at most one block per vertex (the corner and the block are determined by the vertex). -/
theorem insAt_unique (ζ : ℕ → Step) (n j : ℕ) {v d d' : ℕ} {B B' : List ℕ}
    (h : InsAt (stageN ζ n) (stageN ζ (n + j)) v d B)
    (h' : InsAt (stageN ζ n) (stageN ζ (n + j)) v d' B') : d = d' ∧ B = B' := by
  have c1 := (stage_insCorner_iff ζ n j h.1 h.2.2.2).2 h.2.2.1
  have c2 := (stage_insCorner_iff ζ n j h'.1 h'.2.2.2).2 h'.2.2.1
  have hdd : d = d' := ins_vt_inj ζ n j c1 c2 (h.2.1.trans h'.2.1.symm)
  subst hdd
  exact ⟨rfl, isBlock_unique (good_stageN ζ n) h.1 h.2.2.2 h'.2.2.2⟩

/-- **(b)**: the corner of an insertion is a top dart, hence on the outer cycle of `T` -/
theorem insAt_isTop (ζ : ℕ → Step) (n j : ℕ) {v d : ℕ} {B : List ℕ}
    (h : InsAt (stageN ζ n) (stageN ζ (n + j)) v d B) : IsTop (stageN ζ n) d :=
  ins_isTop ζ n j ((stage_insCorner_iff ζ n j h.1 h.2.2.2).2 h.2.2.1)

theorem insAt_mem_outer (ζ : ℕ → Step) (n j : ℕ) {v d : ℕ} {B : List ℕ}
    (h : InsAt (stageN ζ n) (stageN ζ (n + j)) v d B) : d ∈ (stageN ζ n).outerCycle :=
  IsTop.mem_outer (good_stageN ζ n) (insAt_isTop ζ n j h)

/-- the vertex function of the gluing: `v ↦ some (corner, block)` -/
theorem glue_ins_fn (ζ : ℕ → Step) (n j : ℕ) :
    ∃ ins : ℕ → Option (ℕ × List ℕ), ∀ v d B,
      ins v = some (d, B) ↔ InsAt (stageN ζ n) (stageN ζ (n + j)) v d B := by
  classical
  refine ⟨fun v => if h : ∃ p : ℕ × List ℕ, InsAt (stageN ζ n) (stageN ζ (n + j)) v p.1 p.2
    then some h.choose else none, fun v d B => ?_⟩
  by_cases h : ∃ p : ℕ × List ℕ, InsAt (stageN ζ n) (stageN ζ (n + j)) v p.1 p.2
  · simp only [h, dite_true, Option.some.injEq]
    have hs := h.choose_spec
    constructor
    · intro hp
      have h1 : h.choose.1 = d := congrArg Prod.fst hp
      have h2 : h.choose.2 = B := congrArg Prod.snd hp
      rw [← h1, ← h2]; exact hs
    · intro hI
      have := insAt_unique ζ n j hs hI
      exact Prod.ext this.1 this.2
  · simp only [h, dite_false]
    constructor
    · intro hp; exact absurd hp (by simp)
    · intro hI; exact absurd ⟨(d, B), hI⟩ h

end KState

end BipolarBusemann

end
