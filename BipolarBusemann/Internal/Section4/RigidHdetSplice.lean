module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidTkSlice
public import BipolarBusemann.Internal.Section4.GeoMeasSameFirst
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab2
public import BipolarBusemann.Internal.Infinite.EmbRun

/-!
# The first-return splice at old corners (packet RigidTk, G1 of the `hdet` plan)

At a stage `n + j` of `ζ`, the darts of the stage `n` ("old") keep their rotation order
(`firstRet_stageN`), and new darts are inserted between them.  Consequently:

* `splice_firstRet_old`: from an old dart, the stage-`n + j` rotation returns to `Old ∪ D'` (for any set of
  edge ids `D'`), a first return exists;
* `splice_firstRet_old_spec`: that first return is either the old successor `leftNb d` of the stage `n`
  (reached at the time of the first return to `Old`), or a `D'`-dart reached strictly before it.  So the
  first return of the stage to `Old ∪ D'` is the old rotation with, at each corner, the first `D'`-dart of
  the block of new darts inserted there.
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball

/-- **G1 (splice, existence).**  From an old dart `d` of the stage `n`, the rotation of the stage `n + j`
returns to the darts of `Old ∪ D'`. -/
theorem splice_firstRet_old (ζ : ℕ → Step) (n j : ℕ) (D' : Set ℕ) {d : ℕ}
    (hd : d < 2 * (stageN ζ n).E.length) :
    ∃ m, 0 < m ∧ ∃ y, (stageN ζ (n + j)).rotIter? m d = some y ∧
      (y / 2 ∈ D' ∨ y < 2 * (stageN ζ n).E.length) ∧
      ∀ i, 0 < i → i < m → ∀ z, (stageN ζ (n + j)).rotIter? i d = some z →
        ¬ (z / 2 ∈ D' ∨ z < 2 * (stageN ζ n).E.length) := by
  have hle : (stageN ζ n).E.length ≤ (stageN ζ (n + j)).E.length := stageN_E_mono ζ (Nat.le_add_right n j)
  have hdl : d < 2 * (stageN ζ (n + j)).E.length := by omega
  let hs := good_stageN ζ (n + j)
  let x : Fin (2 * (stageN ζ (n + j)).E.length) := ⟨d, hdl⟩
  obtain ⟨j0, hj0, hP, hmin⟩ := exists_first_return (kRF (stageN ζ (n + j)) hs x).rot
    (fun y => y.1 / 2 ∈ D' ∨ y.1 < 2 * (stageN ζ n).E.length) x (Or.inr hd)
  have hit : ∀ i, (stageN ζ (n + j)).rotIter? i d = some (((kRF (stageN ζ (n + j)) hs x).rot ^ i) x).1 := by
    intro i
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Internal.Quadrant.rotIter_kRF hs x i x
  refine ⟨j0, hj0, _, hit j0, hP, ?_⟩
  intro i hi hij z hz
  rw [hit i] at hz
  have := Option.some.inj hz
  rw [← this]
  exact hmin i hi hij

/-- **G1 (splice, shape).**  The first return of the stage `n + j` from an old dart `d` to `Old ∪ D'` is
either the old successor `y₀ = leftNb d` of the stage `n`, reached at the time `m₀` of the first return to
`Old` (`firstRet_stageN`), or a `D'`-dart reached strictly before `m₀`. -/
theorem splice_firstRet_old_spec (ζ : ℕ → Step) (n j : ℕ) (D' : Set ℕ) {d : ℕ}
    (hd : d < 2 * (stageN ζ n).E.length) :
    ∃ y₀ m₀, (stageN ζ n).leftNb d = some y₀ ∧ y₀ < 2 * (stageN ζ n).E.length ∧ 0 < m₀ ∧
      (stageN ζ (n + j)).rotIter? m₀ d = some y₀ ∧
      ∃ m, 0 < m ∧ ∃ y, (stageN ζ (n + j)).rotIter? m d = some y ∧
        (y / 2 ∈ D' ∨ y < 2 * (stageN ζ n).E.length) ∧
        (∀ i, 0 < i → i < m → ∀ z, (stageN ζ (n + j)).rotIter? i d = some z →
          ¬ (z / 2 ∈ D' ∨ z < 2 * (stageN ζ n).E.length)) ∧
        ((m = m₀ ∧ y = y₀) ∨ (m < m₀ ∧ y / 2 ∈ D' ∧ ¬ y < 2 * (stageN ζ n).E.length)) := by
  obtain ⟨m, hm, y, hy, hQ, hmin⟩ := splice_firstRet_old ζ n j D' hd
  obtain ⟨m0, hm0, hr0, hmin0⟩ := firstRet_stageN ζ n j d hd
  have hl := leftNb_eq_rot (good_stageN ζ n) ⟨d, hd⟩
  set y₀ := ((kmapCM (stageN ζ n) (good_stageN ζ n)).rot ⟨d, hd⟩) with hy₀
  have hy₀l : y₀.1 < 2 * (stageN ζ n).E.length := y₀.2
  rw [hl] at hr0
  refine ⟨y₀.1, m0, hl, hy₀l, hm0, hr0, m, hm, y, hy, hQ, hmin, ?_⟩
  rcases lt_trichotomy m m0 with hlt | heq | hgt
  · right
    have hno := hmin0 m hm hlt y hy
    exact ⟨hlt, hQ.resolve_right hno, hno⟩
  · left
    subst heq
    rw [hy] at hr0
    exact ⟨rfl, Option.some.inj hr0⟩
  · exact absurd (Or.inr hy₀l) (hmin m0 hm0 hgt y₀.1 hr0)

end BipolarBusemann

end
