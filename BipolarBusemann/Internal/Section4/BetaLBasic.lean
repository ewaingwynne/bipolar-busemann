module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.BetaLMain

/-!
# Lemma 4.2 helpers (packet B2-pre): determinism of the leftmost paths `β^L`

`betaL_succ` (R-L1) and `betaL_tail_eq` (R-L2): the continuation of `β_n^L` after an edge depends
only on that edge ("uniqueness of the leftmost directed path").
-/

@[expose] public section

namespace BipolarBusemann

/-- (R-L1) `β^L_n(k+1)` is the leftmost in-edge at the tail of `β^L_n(k)`. -/
theorem betaL_succ (ξ : ℤ → Step) (n : ℤ) (k : ℕ+) :
    betaL ξ n (k + 1) = (betaL ξ n k).bind fun t => leftInPlane ξ t false := by
  unfold betaL
  have hk := k.pos
  have : (((k + 1 : ℕ+) : ℕ) - 1) = ((k : ℕ) - 1) + 1 := by simp; omega
  rw [this, leftInPathPlane_succ']

/-- (R-L2) determinism ("uniqueness of the leftmost path"): a common edge forces a common tail. -/
theorem betaL_tail_eq (ξ : ℤ → Step) {m n : ℤ} {j j' : ℕ+} {t : ℤ}
    (hm : betaL ξ m j = some t) (hn : betaL ξ n j' = some t) (i : ℕ+) :
    betaL ξ m (j + i) = betaL ξ n (j' + i) := by
  induction i using PNat.recOn with
  | one => rw [betaL_succ, betaL_succ, hm, hn]
  | succ i ih => rw [← add_assoc, ← add_assoc, betaL_succ, betaL_succ, ih]

end BipolarBusemann

end
