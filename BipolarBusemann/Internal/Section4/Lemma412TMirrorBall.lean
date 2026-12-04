module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412TMirrorClass
public import BipolarBusemann.Internal.Mirror.Local

/-!
# `HTransportQuad` (packet T6bF-2), part T3: mirror partial isomorphisms from mirror ball limits

`exists_mirrorRestrPartIso_of_ballOfSub_eq`: the mirror analogue of `exists_restrPartIso_of_ballOfSub_eq`.  If
the ball limit of the restriction of `ζ'` to `D'` rooted at `e'` is the mirror of the ball limit of the
restriction of `ζ` to `D` rooted at `e`, there are, for all late stages, mirror partial isomorphisms of every
radius `r` between the restrictions.  The ball limits are produced by `planeSubBall_mirror` (`MirrorClassMain`) and
the half-plane/quadrant comparisons (`ballOfSub_hat_half0`, `ballOfSub_shift`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball Filter

theorem exists_mirrorRestrPartIso_of_ballOfSub_eq {ζ ζ' : ℕ → Step} {D X D' X' : Set ℕ} {e e' : ℕ}
    {c : LocalMap} (h : ballOfSub ζ D X e = some c) (h' : ballOfSub ζ' D' X' e' = some c.mirror) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ∃ f : ℕ → ℕ,
      MirrorRestrPartIso r (stageN ζ k) (stageN ζ' k') D X D' X' (2 * e) (2 * e') f ∧ f (2 * e) = 2 * e' := by
  classical
  filter_upwards [ballOfSub_some_spec h r] with k hk
  filter_upwards [ballOfSub_some_spec h' r] with k' hk'
  obtain ⟨N, A, ⟨K⟩, hA⟩ := hk
  obtain ⟨N', A', ⟨K'⟩, hA'⟩ := hk'
  have hAm : ballCls A' r = ballCls A.mirror r := by
    rw [hA', ballCls_mirror, hA]
    rfl
  obtain ⟨ι, hι⟩ := exists_partIso_of_ballCls_eq (A := A.mirror) (B := A') (r := r) hAm
  let f : ℕ → ℕ := fun d =>
    if hd : ∃ x, (K.e x).1 = d then (K'.e (ι hd.choose)).1 else 0
  have hf : ∀ x, f (K.e x).1 = (K'.e (ι x)).1 := by
    intro x
    have hd : ∃ y, (K.e y).1 = (K.e x).1 := ⟨x, rfl⟩
    have : hd.choose = x := K.e.injective (Subtype.ext hd.choose_spec)
    simp only [f, dif_pos hd, this]
  refine ⟨f, ⟨N, N', A, A', K, K', ι, hι, fun x _ => (hf x).symm⟩, ?_⟩
  have := hf A.root
  rw [K.root] at this
  rw [this]
  have hr : ι A.root = A'.root := hι.root
  rw [hr, K'.root]

end BipolarBusemann

end
