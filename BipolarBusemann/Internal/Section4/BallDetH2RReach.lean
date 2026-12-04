module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2RIdent

/-!
# `h2`: reach of the shared chain inside the pieces (packet H2-rest, gap 4 tools, abstract form)

* `SideReachId.next_rev`: if `y` is in the radius-`j` reach of a restriction and `y` is the first return of the
  dart `d` of the restriction, then `d` is in the radius-`j` reach (orbits are the finite rotation cycles of the
  stage).
* `chain_reach`: along a chain of shared edges (as in `chain_ident`) the forward dart of `e i` is in the radius-`i`
  reach of both pieces and its reverse dart in the radius-`(i+1)` reach.  Hence the chain `e 0, …, e I` lies in the
  radius-`(I+1)` reach.
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball Equiv

/-- going backwards along a first return stays in the same reach (the orbits of a restriction are the stage
rotation cycles, which are finite) -/
theorem SideReachId.next_rev {S : KState} (hS : Good S) {D X : Set ℕ} {ρ j d y : ℕ}
    (h : SideReachId S D X ρ j y) (hn : StageNext S D d y) (hd : d < 2 * S.E.length)
    (hdD : d / 2 ∈ D) : SideReachId S D X ρ j d := by
  classical
  have hy := h.lt
  obtain ⟨Y, hY, m, hm, hmY, -, -⟩ := (stageNext_iff_fret hS D ⟨d, hd⟩ y).1 hn
  set σ := (kmapCM S hS).rot with hσ
  have hYy : Y = ⟨y, hy.1⟩ := Fin.ext hY
  rw [hYy] at hmY
  have key : (σ ^ ((orderOf σ - 1) * m)) ⟨y, hy.1⟩ = ⟨d, hd⟩ := by
    rw [← hmY, ← Perm.mul_apply, ← pow_add]
    have : (orderOf σ - 1) * m + m = orderOf σ * m := by
      have := orderOf_pos σ
      cases hh : orderOf σ with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_mul]
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  refine h.orbit (t := (orderOf σ - 1) * m) ?_ hd hdD
  rw [rotIter_eq_pow_bh3 hS _ ⟨y, hy.1⟩, key]

/-- **The chain lies in the balls of its own radius (abstract form).**  The `i`-th shared edge is in the radius-`i`
reach of both pieces (forward dart) and its reverse dart in the radius-`(i+1)` reach. -/
theorem chain_reach {S : KState} (hS : Good S) {C Xc A : Set ℕ} {ρC ρA : ℕ}
    (hrC : SideReachId S C Xc ρC 0 ρC) (hrA : SideReachId S A ∅ ρA 0 ρA)
    (e : ℕ → ℕ) (I : ℕ) (hρC : ρC = 2 * e 0)
    (hC : ∀ i, i < I → StageNext S C (2 * e i + 1) (2 * e (i + 1)))
    (hA : ∀ i, i < I → StageNext S A (2 * e (i + 1)) (2 * e i + 1))
    (hA0 : StageNext S A (2 * e 0) ρA)
    (hbA : ∀ i, i ≤ I → 2 * e i < 2 * S.E.length ∧ e i ∈ A) :
    ∀ i, i ≤ I → SideReachId S C Xc ρC i (2 * e i) ∧ SideReachId S C Xc ρC (i + 1) (2 * e i + 1) ∧
      SideReachId S A ∅ ρA i (2 * e i) ∧ SideReachId S A ∅ ρA (i + 1) (2 * e i + 1) := by
  have xo : ∀ a : ℕ, (2 * a) ^^^ 1 = 2 * a + 1 := fun a => by rw [KState.xor1_even]
  have hdiv : ∀ i, i ≤ I → (2 * e i) / 2 ∈ A := fun i hi => by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact (hbA i hi).2
  intro i
  induction i with
  | zero =>
    intro _
    have c0 : SideReachId S C Xc ρC 0 (2 * e 0) := hρC ▸ hrC
    have a0 : SideReachId S A ∅ ρA 0 (2 * e 0) :=
      hrA.next_rev hS hA0 (hbA 0 (by omega)).1 (hdiv 0 (by omega))
    exact ⟨c0, by simpa [xo] using c0.xor, a0, by simpa [xo] using a0.xor⟩
  | succ i ih =>
    intro hi
    obtain ⟨c1, c2, a1, a2⟩ := ih (by omega)
    have c0 : SideReachId S C Xc ρC (i + 1) (2 * e (i + 1)) := c2.next (hC i (by omega))
    have a0 : SideReachId S A ∅ ρA (i + 1) (2 * e (i + 1)) :=
      a2.next_rev hS (hA i (by omega)) (hbA (i + 1) hi).1 (hdiv (i + 1) hi)
    exact ⟨c0, by simpa [xo] using c0.xor, a0, by simpa [xo] using a0.xor⟩

end BipolarBusemann

end
