module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CommonCut
public import BipolarBusemann.Internal.Section4.QBusFin

/-!
# Finite distances in `M_{0,∞}` from `x_l` (packet B7, S16.3 ingredient)

* `dist_finite_hat`: for `n = τ_l` (`HatCtx ξ n`), every vertex `w` of `M_{0,∞}` reachable from `x_l = hatSrc ξ n`
  has a finite distance `XDP(x_l, w) ∈ ℕ`, in the carrier `HalfPlane (shiftSeq ξ 0)` (the finite bead chain of
  `M̂_{τ_l,∞}`, QB1 `qb_dist_finite`, transferred by `hat_dist_half0`);
* `exists_nat_of_add`: a finite sum `a + y = n` in `WithBot ℕ∞` forces `y` to be a natural number.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

theorem dist_finite_hat (c : HatCtx ξ n) (X : XDPKind) {w : HalfPlane (shiftSeq ξ 0)}
    (h : Nonempty (Quiver.Path (hatSrc ξ n) w)) :
    ∃ k : ℕ, XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatSrc ξ n) w =
      (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨p⟩ := h
  obtain ⟨b, q, hbw, -⟩ := lift_path_hat c p
  have e1 := hat_dist_half0 c.hL c.hR c.hlink c.hO c.hV c.hA c.h213 c.hmin X (hatRoot ξ n) b
    (hatRoot_mem c)
  have u1 := (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).dist X (hatRoot ξ n) b
  have hsrc := hatSrc_eq_root c
  have hfin := qb_dist_finite c.hg X (qbCreated_of_used (hatRoot ξ n)) (qbCreated_of_used b)
    ⟨(usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).mapPath q⟩
  rw [← hbw, ← hsrc]
  change ∃ k : ℕ, XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hatToHalf0 ξ n (hatRoot ξ n)).1
    (hatToHalf0 ξ n b).1 = _
  rw [← e1, ← u1]
  exact hfin

theorem exists_nat_of_add {a m : ℕ} {y : WithBot ℕ∞}
    (h : (((a : ℕ) : ℕ∞) : WithBot ℕ∞) + y = (((m : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ∃ b : ℕ, y = (((b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  induction y using WithBot.recBotCoe with
  | bot => simp at h
  | coe t =>
    induction t using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : (((a : ℕ) : ℕ∞) + ⊤ : ℕ∞) = ((m : ℕ) : ℕ∞) := by
        rw [← WithBot.coe_inj]; push_cast; exact h
      simp at h2
    | coe b => exact ⟨b, rfl⟩

end BipolarBusemann.Internal.Section4

end
