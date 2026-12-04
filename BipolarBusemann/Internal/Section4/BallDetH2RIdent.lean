module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetGlueSpec
public import BipolarBusemann.Internal.Section4.BallDetGlueStage

/-!
# `h2`: identification of two piece isomorphisms along a shared chain (packet H2-rest, gap 3, abstract form)

* `FRet.pred_unique`, `StageNext.pred_unique`: the first return map of a restriction is injective (the predecessor of
  a dart is unique).
* `chain_ident`: let `fC`, `fA` be the dart maps of two partial isomorphisms of the pieces `C`, `A` (`RestrSpec`)
  from a stage `S` to a stage `S'`.  If `e 0, e 1, …, e I` (resp. `e'`) are edges such that in `C` the first return from
  the reverse dart of `e i` is the forward dart of `e (i+1)`, in `A` the first return from the forward dart of
  `e (i+1)` is the reverse dart of `e i`, the first return in `A` from the forward dart of `e 0` is the root dart of
  `A`, and the root dart of `C` is the forward dart of `e 0`, the same for `S'`, then both `fC` and `fA` map the
  darts of `e i` to those of `e' i`.  (The chain rules are `chain_C`, `chain_A` of `BallDetH2Chain` and `ChainA`.)
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball Equiv

theorem FRet.pred_unique {β : Type*} {σ : Perm β} {Q : β → Prop} {x x' y : β} (h : FRet σ Q x y)
    (h' : FRet σ Q x' y) (hx : Q x) (hx' : Q x') : x = x' := by
  obtain ⟨m, hm, hmy, hQ, hmin⟩ := h
  obtain ⟨m', hm', hmy', hQ', hmin'⟩ := h'
  have key : ∀ {a b : β} {m m' : ℕ}, (σ ^ m) a = (σ ^ m') b → 0 < m → m ≤ m' → Q a → 
      (∀ j, 0 < j → j < m' → ¬ Q ((σ ^ j) b)) → a = b ∨ False := by
    intro a b m m' hab hm0 hle hQa hminb
    obtain ⟨d, rfl⟩ : ∃ d, m' = m + d := ⟨m' - m, by omega⟩
    have : a = (σ ^ d) b := by
      have h1 : (σ ^ m) a = (σ ^ m) ((σ ^ d) b) := by
        rw [hab, ← Perm.mul_apply, ← pow_add, add_comm]
      exact (σ ^ m).injective h1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · left; simpa using this
    · right
      exact hminb d hd (by omega) (this ▸ hQa)
  rcases le_total m m' with hle | hle
  · rcases key (hmy.trans hmy'.symm) hm hle hx hmin' with h | h
    · exact h
    · exact h.elim
  · rcases key (hmy'.trans hmy.symm) hm' hle hx' hmin with h | h
    · exact h.symm
    · exact h.elim

/-- the predecessor of a dart in the first-return map of a restriction is unique -/
theorem StageNext.pred_unique {S : KState} (hS : Good S) {D : Set ℕ} {d d' y : ℕ}
    (h : StageNext S D d y) (h' : StageNext S D d' y) (hd : d < 2 * S.E.length)
    (hd' : d' < 2 * S.E.length) (hdD : d / 2 ∈ D) (hdD' : d' / 2 ∈ D) : d = d' := by
  have h1 := (stageNext_iff_fret hS D ⟨d, hd⟩ y).1 h
  have h2 := (stageNext_iff_fret hS D ⟨d', hd'⟩ y).1 h'
  obtain ⟨Y, rfl, f1⟩ := h1
  obtain ⟨Y', hY', f2⟩ := h2
  have hYY : Y' = Y := Fin.ext hY'
  subst hYY
  have := FRet.pred_unique f1 f2 (Q := fun Z : Fin (2 * S.E.length) => Z.1 / 2 ∈ D) hdD hdD'
  exact congrArg Fin.val this

/-- **Identification along a chain (abstract form).**  `e i` (resp. `e' i`), `i ≤ I`, are edges of the stage
`S` (resp. `S'`) such that, in the piece `C`, the first return from the reverse dart of `e i` is the forward dart of
`e (i+1)`, in the piece `A` the first return from the forward dart of `e (i+1)` is the reverse dart of `e i`, and the
first return in `A` from the forward dart of `e 0` is the root of `A`; the root of `C` is the forward dart of `e 0`.
If the piece isomorphisms `fC`, `fA` (of the specifications `SpC`, `SpA`) are defined on these darts and the same
holds in `S'`, then both map `e i` to `e' i`, forward and backward. -/
theorem chain_ident {S S' : KState} (hS' : Good S') {R : ℕ} {C Xc A C' Xc' A' : Set ℕ}
    {ρC ρA ρC' ρA' : ℕ} {fC fA : ℕ → ℕ}
    (SpC : RestrSpec R S S' C Xc C' Xc' ρC ρC' fC) (SpA : RestrSpec R S S' A ∅ A' ∅ ρA ρA' fA)
    (e e' : ℕ → ℕ) (I : ℕ) (hρC : ρC = 2 * e 0) (hρC' : ρC' = 2 * e' 0)
    (hC : ∀ i, i < I → StageNext S C (2 * e i + 1) (2 * e (i + 1)))
    (hC' : ∀ i, i < I → StageNext S' C' (2 * e' i + 1) (2 * e' (i + 1)))
    (hA : ∀ i, i < I → StageNext S A (2 * e (i + 1)) (2 * e i + 1))
    (hA' : ∀ i, i < I → StageNext S' A' (2 * e' (i + 1)) (2 * e' i + 1))
    (hA0 : StageNext S A (2 * e 0) ρA) (hA0' : StageNext S' A' (2 * e' 0) ρA')
    (hrC : ∀ i, i ≤ I → SideReachId S C Xc ρC R (2 * e i))
    (hrC1 : ∀ i, i ≤ I → SideReachId S C Xc ρC R (2 * e i + 1))
    (hrA : ∀ i, i ≤ I → SideReachId S A ∅ ρA R (2 * e i))
    (hdA' : ∀ i, i ≤ I → 2 * e' i < 2 * S'.E.length ∧ e' i ∈ A') :
    ∀ i, i ≤ I → fC (2 * e i) = 2 * e' i ∧ fC (2 * e i + 1) = 2 * e' i + 1 ∧
      fA (2 * e i) = 2 * e' i ∧ fA (2 * e i + 1) = 2 * e' i + 1 := by
  have xo : ∀ a : ℕ, (2 * a) ^^^ 1 = 2 * a + 1 := fun a => by rw [KState.xor1_even]
  -- the piece `C`
  have hCid : ∀ i, i ≤ I → fC (2 * e i) = 2 * e' i := by
    intro i
    induction i with
    | zero => intro _; rw [← hρC, SpC.root, hρC']
    | succ i ih =>
      intro hi
      have h0 := ih (by omega)
      have h1 : fC (2 * e i + 1) = 2 * e' i + 1 := by
        rw [← xo, SpC.inv _ (hrC i (by omega)), h0, xo]
      have hn := SpC.next _ (hrC1 i (by omega)) _ (hC i (by omega))
      rw [h1] at hn
      exact hn.unique (hC' i (by omega))
  have hAid : ∀ i, i ≤ I → fA (2 * e i) = 2 * e' i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hn := SpA.next _ (hrA 0 (by omega)) _ hA0
      rw [SpA.root] at hn
      have hm := SpA.mem _ (hrA 0 (by omega))
      exact hn.pred_unique hS' hA0' hm.1 (hdA' 0 (by omega)).1 hm.2 (by
        rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact (hdA' 0 (by omega)).2)
    | succ i ih =>
      intro hi
      have h0 := ih (by omega)
      have h1 : fA (2 * e i + 1) = 2 * e' i + 1 := by
        rw [← xo, SpA.inv _ (hrA i (by omega)), h0, xo]
      have hn := SpA.next _ (hrA (i + 1) hi) _ (hA i (by omega))
      rw [h1] at hn
      have hm := SpA.mem _ (hrA (i + 1) hi)
      exact hn.pred_unique hS' (hA' i (by omega)) hm.1 (hdA' (i + 1) hi).1 hm.2 (by
        rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact (hdA' (i + 1) hi).2)
  intro i hi
  refine ⟨hCid i hi, ?_, hAid i hi, ?_⟩
  · rw [← xo, SpC.inv _ (hrC i hi), hCid i hi, xo]
  · rw [← xo, SpA.inv _ (hrA i hi), hAid i hi, xo]

end BipolarBusemann

end
