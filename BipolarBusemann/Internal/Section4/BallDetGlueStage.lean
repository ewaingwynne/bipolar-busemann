module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGluePerm
public import BipolarBusemann.Internal.Section4.BallDetBlock

/-!
# `BallDet`, G2: first returns of a later stage to `Old ∪ D` (packet BALLDET-F)

`T = stageN ζ n`, `S = stageN ζ (n + j)`, `D` a set of edge ids (the piece), `E = Old ∪ D` with
`Old = {e | e < |E(T)|}`.  The rotation of `S` satisfies `GlueSys` (`glueSys_stage`) with the old darts and the
top darts of `T`; hence the first return of `S` to `E` is computed from the rotation of `T`, the first return of
`S` to `D`, and the predicate "old dart":

* `stage_next_old`: from an old dart that is not a top dart of `T`: the successor in `T`;
* `stage_next_top`: from a top dart `d` of `T` with an anchor chain (`exists_anchor_chain`): the first return `y` of
  the anchor to `D` if `y` is new, the successor of `d` in `T` otherwise;
* `stage_next_new`: from a new dart `x` of `D` with first return `y` to `D`: `y` if `y` is new, the successor in
  `T` of the top dart at the vertex of `y` otherwise.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

open Internal.LocalLimit.Ball

/-- `StageNext` is the first return of the rotation permutation. -/
theorem stageNext_iff_fret {S : KState} (hS : Good S) (Q : Set ℕ) (D : Fin (2 * S.E.length)) (y : ℕ) :
    StageNext S Q D.1 y ↔ ∃ Y : Fin (2 * S.E.length), Y.1 = y ∧
      FRet (kmapCM S hS).rot (fun Z => Z.1 / 2 ∈ Q) D Y := by
  constructor
  · rintro ⟨m, hm, hr, -, hy2, hmin⟩
    rw [rotIter_eq_pow_bh3 hS m D] at hr
    have hy := Option.some.inj hr
    refine ⟨((kmapCM S hS).rot ^ m) D, hy, m, hm, rfl,
      by show (((kmapCM S hS).rot ^ m) D).1 / 2 ∈ Q; rw [hy]; exact hy2, fun j hj hjm hQ => ?_⟩
    exact hmin j hj hjm _ (rotIter_eq_pow_bh3 hS j D) ⟨(((kmapCM S hS).rot ^ j) D).2, hQ⟩
  · rintro ⟨Y, rfl, m, hm, rfl, hQ, hmin⟩
    refine ⟨m, hm, rotIter_eq_pow_bh3 hS m D, (((kmapCM S hS).rot ^ m) D).2, hQ, fun j hj hjm z hz hzQ => ?_⟩
    rw [rotIter_eq_pow_bh3 hS j D] at hz
    rw [← Option.some.inj hz] at hzQ
    exact hmin j hj hjm hzQ.2

variable (ζ : ℕ → Step) (n j : ℕ)

/-- the rotation of the later stage, the old darts and the top darts of the earlier stage form a `GlueSys` -/
theorem glueSys_stage :
    GlueSys (kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot
      (fun Z => Z.1 < 2 * (stageN ζ n).E.length) (fun Z => IsTop (stageN ζ n) Z.1) where
  topO x hx := IsTop.lt (good_stageN ζ n) hx
  step x hx hT := by
    have h1 := leftNb_stageN_eq_of_not_top ζ n j hx hT
    rw [leftNb_eq_rot (good_stageN ζ (n + j)) x, leftNb_eq_rot (good_stageN ζ n) ⟨x.1, hx⟩] at h1
    rw [Option.some.inj h1]
    exact Fin.isLt _
  uniq x x' hx hx' hsc := by
    have hv := Good.vt_sameCycle (good_stageN ζ (n + j)) hsc
    rw [(sameStart_stageN ζ n j).vt_eq (IsTop.lt (good_stageN ζ n) hx),
      (sameStart_stageN ζ n j).vt_eq (IsTop.lt (good_stageN ζ n) hx')] at hv
    exact Fin.ext (IsTop.vt_inj (good_stageN ζ n) hx hx' hv)

/-- the first return of the later stage to the old darts is the rotation of the earlier stage -/
theorem fret_old_stage {d y₀ : ℕ} (hd : d < 2 * (stageN ζ n).E.length)
    (hy : (stageN ζ n).leftNb d = some y₀) (hdS : d < 2 * (stageN ζ (n + j)).E.length)
    (hyS : y₀ < 2 * (stageN ζ (n + j)).E.length) :
    FRet (kmapCM (stageN ζ (n + j)) (good_stageN ζ (n + j))).rot
      (fun Z => Z.1 < 2 * (stageN ζ n).E.length) ⟨d, hdS⟩ ⟨y₀, hyS⟩ := by
  have hS := good_stageN ζ (n + j)
  obtain ⟨m, hm, hr, hmin⟩ := firstRet_stageN ζ n j d hd
  rw [hy, rotIter_eq_pow_bh3 hS m ⟨d, hdS⟩] at hr
  have hyl := leftNb_lt (good_stageN ζ n) hd hy
  refine ⟨m, hm, Fin.ext (Option.some.inj hr), hyl, fun i hi him hO => ?_⟩
  exact hmin i hi him _ (rotIter_eq_pow_bh3 hS i ⟨d, hdS⟩) hO

theorem mem_oldUnion {T : KState} {D : Set ℕ} {z : ℕ} :
    z / 2 ∈ {e | e < T.E.length} ∪ D ↔ (z < 2 * T.E.length ∨ z / 2 ∈ D) := by
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · left; omega
    · right; exact h
  · rintro (h | h)
    · left; omega
    · right; exact h

theorem fret_congr {β : Type*} {σ : Equiv.Perm β} {Q Q' : β → Prop} (h : ∀ z, Q z ↔ Q' z) {x y : β}
    (hf : FRet σ Q x y) : FRet σ Q' x y := by
  obtain ⟨m, hm, e, hQ, hmin⟩ := hf
  exact ⟨m, hm, e, (h _).1 hQ, fun i hi him hq => hmin i hi him ((h _).2 hq)⟩

/-- **From an old dart that is not a top dart.** -/
theorem stage_next_old (D : Set ℕ) {x y₀ : ℕ} (hx : x < 2 * (stageN ζ n).E.length)
    (hT : ¬ IsTop (stageN ζ n) x) (hy : (stageN ζ n).leftNb x = some y₀) :
    StageNext (stageN ζ (n + j)) ({e | e < (stageN ζ n).E.length} ∪ D) x y₀ := by
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hyl := leftNb_lt (good_stageN ζ n) hx hy
  refine ⟨1, Nat.one_pos, ?_, by omega, mem_oldUnion.2 (Or.inl hyl), fun i hi hi1 => by omega⟩
  rw [rotIter_one, leftNb_stageN_eq_of_not_top ζ n j hx hT, hy]

/-- the rotation iterates of the two stages agree along a chain of old darts that are not top darts -/
theorem rotIter_stage_eq {s : ℕ} (hs : s < 2 * (stageN ζ n).E.length) :
    ∀ a, (∀ i, i < a → ∀ z, (stageN ζ n).rotIter? i s = some z → ¬ IsTop (stageN ζ n) z) →
      (stageN ζ (n + j)).rotIter? a s = (stageN ζ n).rotIter? a s := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    have e := ih fun i hi => h i (by omega)
    obtain ⟨z, hz⟩ : ∃ z, (stageN ζ n).rotIter? a s = some z :=
      ⟨_, rotIter_eq_pow_bh3 (good_stageN ζ n) a ⟨s, hs⟩⟩
    have hzl := (Internal.Quadrant.rotIter_vt (good_stageN ζ n) a s hs z hz).1
    show ((stageN ζ (n + j)).rotIter? a s).bind _ = ((stageN ζ n).rotIter? a s).bind _
    rw [e, hz]
    simp only [Option.bind_some]
    exact leftNb_stageN_eq_of_not_top ζ n j hzl (h a (by omega) z hz)

/-- **From a top dart with an anchor chain.** -/
theorem stage_next_top (D : Set ℕ) {d y₀ s y a : ℕ} (hd : IsTop (stageN ζ n) d)
    (hy₀ : (stageN ζ n).leftNb d = some y₀) (hs : s < 2 * (stageN ζ n).E.length) (hsD : s / 2 ∈ D)
    (ha : (stageN ζ n).rotIter? a s = some d)
    (hnp : ∀ i, 0 < i → i ≤ a → ∀ z, (stageN ζ n).rotIter? i s = some z → z / 2 ∉ D)
    (hnt : ∀ i, i < a → ∀ z, (stageN ζ n).rotIter? i s = some z → ¬ IsTop (stageN ζ n) z)
    (hy : StageNext (stageN ζ (n + j)) D s y) :
    (2 * (stageN ζ n).E.length ≤ y →
        StageNext (stageN ζ (n + j)) ({e | e < (stageN ζ n).E.length} ∪ D) d y) ∧
      (y < 2 * (stageN ζ n).E.length →
        StageNext (stageN ζ (n + j)) ({e | e < (stageN ζ n).E.length} ∪ D) d y₀) := by
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hdl := IsTop.lt hT hd
  have hyl := leftNb_lt hT hdl hy₀
  have hsS : s < 2 * (stageN ζ (n + j)).E.length := by omega
  have hdS : d < 2 * (stageN ζ (n + j)).E.length := by omega
  have hyS : y₀ < 2 * (stageN ζ (n + j)).E.length := by omega
  obtain ⟨Y, rfl, hYf⟩ := (stageNext_iff_fret hS D ⟨s, hsS⟩ y).1 hy
  have hpow : ∀ i, i ≤ a → (stageN ζ n).rotIter? i s =
      some (((kmapCM (stageN ζ (n + j)) hS).rot ^ i) ⟨s, hsS⟩).1 := by
    intro i hi
    rw [← rotIter_stage_eq ζ n j hs i fun i' hi' => hnt i' (by omega)]
    exact rotIter_eq_pow_bh3 hS i ⟨s, hsS⟩
  have ha' : ((kmapCM (stageN ζ (n + j)) hS).rot ^ a) ⟨s, hsS⟩ = ⟨d, hdS⟩ := by
    apply Fin.ext
    have := hpow a le_rfl
    rw [ha] at this
    exact (Option.some.inj this).symm
  have key := (glueSys_stage ζ n j).fret_top (P := fun Z => Z.1 / 2 ∈ D) (d := ⟨d, hdS⟩)
    (y₀ := ⟨y₀, hyS⟩) (s := ⟨s, hsS⟩) (y := Y) hd (fret_old_stage ζ n j hdl hy₀ hdS hyS) hsD ha'
    (fun i hi hia => hnp i hi hia _ (hpow i hia)) hYf
  constructor
  · intro hYn
    refine (stageNext_iff_fret hS _ ⟨d, hdS⟩ Y.1).2 ⟨Y, rfl, ?_⟩
    exact fret_congr (fun z => mem_oldUnion.symm) (key.1 (by simpa using hYn))
  · intro hYo
    refine (stageNext_iff_fret hS _ ⟨d, hdS⟩ y₀).2 ⟨⟨y₀, hyS⟩, rfl, ?_⟩
    exact fret_congr (fun z => mem_oldUnion.symm) (key.2 hYo)

/-- **From a new dart of the piece.** -/
theorem stage_next_new (D : Set ℕ) {x y : ℕ} (hx : 2 * (stageN ζ n).E.length ≤ x)
    (hy : StageNext (stageN ζ (n + j)) D x y)
    (hxS : x < 2 * (stageN ζ (n + j)).E.length)
    (hanchor : ∀ d, IsTop (stageN ζ n) d → (stageN ζ (n + j)).vt d = (stageN ζ (n + j)).vt x →
      ∃ s, s < 2 * (stageN ζ n).E.length ∧ s / 2 ∈ D ∧ (stageN ζ n).vt s = (stageN ζ n).vt d) :
    (2 * (stageN ζ n).E.length ≤ y →
        StageNext (stageN ζ (n + j)) ({e | e < (stageN ζ n).E.length} ∪ D) x y) ∧
      (y < 2 * (stageN ζ n).E.length → ∃ d y₀, IsTop (stageN ζ n) d ∧
        (stageN ζ n).vt d = (stageN ζ n).vt y ∧ (stageN ζ n).leftNb d = some y₀ ∧
        StageNext (stageN ζ (n + j)) ({e | e < (stageN ζ n).E.length} ∪ D) x y₀) := by
  have hT := good_stageN ζ n
  have hS := good_stageN ζ (n + j)
  have hle := stageN_E_mono ζ (Nat.le_add_right n j)
  have hSS := sameStart_stageN ζ n j
  obtain ⟨Y, rfl, hYf⟩ := (stageNext_iff_fret hS D ⟨x, hxS⟩ y).1 hy
  have key := (glueSys_stage ζ n j).fret_new (P := fun Z => Z.1 / 2 ∈ D) (x := ⟨x, hxS⟩) (y := Y)
    (by simpa using hx) hYf (by
      intro d hd hsc
      have hv := Good.vt_sameCycle hS hsc
      obtain ⟨s, hs, hsD, hsv⟩ := hanchor d.1 hd hv.symm
      have hdl := IsTop.lt hT hd
      refine ⟨⟨s, by omega⟩, ?_, hs, hsD⟩
      apply (Good.vt_eq_iff hS).1
      rw [hSS.vt_eq hdl, hSS.vt_eq hs, hsv])
  constructor
  · intro hYn
    refine (stageNext_iff_fret hS _ ⟨x, hxS⟩ Y.1).2 ⟨Y, rfl, ?_⟩
    exact fret_congr (fun z => mem_oldUnion.symm) (key.1 (by simpa using hYn))
  · intro hYo
    obtain ⟨d, Y₀, hd, hsc, hY₀, hf⟩ := key.2 hYo
    have hdl := IsTop.lt hT hd
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, (stageN ζ n).leftNb d.1 = some y₀ := ⟨_, leftNb_eq_rot hT ⟨d.1, hdl⟩⟩
    have hyl := leftNb_lt hT hdl hy₀
    have hY₀' := fret_old_stage ζ n j hdl hy₀ d.2 (by omega)
    have hYY : Y₀ = ⟨y₀, by omega⟩ := hY₀.unique hY₀'
    subst hYY
    refine ⟨d.1, y₀, hd, ?_, hy₀, ?_⟩
    · have hv := Good.vt_sameCycle hS hsc
      rw [hSS.vt_eq hYo, hSS.vt_eq hdl] at hv
      exact hv.symm
    · refine (stageNext_iff_fret hS _ ⟨x, hxS⟩ y₀).2 ⟨⟨y₀, by omega⟩, rfl, ?_⟩
      exact fret_congr (fun z => mem_oldUnion.symm) hf

/-- **Anchor chains exist**: from a marked old dart at the vertex of a top dart `d`, the last marked dart before
`d` in the rotation of `T`. -/
theorem exists_anchor_chain {T : KState} (hT : Good T) {Q : ℕ → Prop} {d : ℕ} (hd : IsTop T d)
    (h : ∃ s, s < 2 * T.E.length ∧ Q s ∧ T.vt s = T.vt d) :
    ∃ s a, s < 2 * T.E.length ∧ Q s ∧ T.rotIter? a s = some d ∧
      (∀ i, 0 < i → i ≤ a → ∀ z, T.rotIter? i s = some z → ¬ Q z) ∧
      (∀ i, i < a → ∀ z, T.rotIter? i s = some z → ¬ IsTop T z) := by
  classical
  have hdl := IsTop.lt hT hd
  have hex : ∃ a s, s < 2 * T.E.length ∧ Q s ∧ T.rotIter? a s = some d := by
    obtain ⟨s, hs, hQ, hv⟩ := h
    have hsc : (kmapCM T hT).rot.SameCycle ⟨s, hs⟩ ⟨d, hdl⟩ := (Good.vt_eq_iff hT).1 hv
    obtain ⟨a, ha⟩ := hsc.exists_nat_pow_eq
    refine ⟨a, s, hs, hQ, ?_⟩
    rw [rotIter_eq_pow_bh3 hT a ⟨s, hs⟩, ha]
  obtain ⟨s, hs, hQ, ha⟩ := Nat.find_spec hex
  refine ⟨s, Nat.find hex, hs, hQ, ha, fun i hi hia z hz hQz => ?_, fun i hia z hz hTz => ?_⟩
  · have hzl := (Internal.Quadrant.rotIter_vt hT i s hs z hz).1
    have h2 : T.rotIter? (Nat.find hex - i) z = some d := by
      have := rotIter_add T i (Nat.find hex - i) s
      rw [show i + (Nat.find hex - i) = Nat.find hex by omega, ha, hz] at this
      simpa using this.symm
    exact Nat.find_min hex (show Nat.find hex - i < Nat.find hex by omega) ⟨z, hzl, hQz, h2⟩
  · have hzv := (Internal.Quadrant.rotIter_vt hT i s hs z hz).2
    have hdv := (Internal.Quadrant.rotIter_vt hT _ s hs d ha).2
    have hzd : z = d := IsTop.vt_inj hT hTz hd (hzv.trans hdv.symm)
    exact Nat.find_min hex hia ⟨s, hs, hQ, hzd ▸ hz⟩

end KState

end BipolarBusemann

end
