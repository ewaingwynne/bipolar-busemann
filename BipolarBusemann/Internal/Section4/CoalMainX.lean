module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalMain
public import BipolarBusemann.Frozen.Quadrant.thetaX

/-!
# Coalescence of q-most geodesics (packet B8a-2), part 2: coalescence and `θ_k`

* `ae_qgeod_coalesce`: almost surely any two q-most geodesics from boundary vertices `x_k`, `x_{k'}` coalesce;
* `ae_qGeod_isSome`: `P^q_{x_k}` exists for every `k`;
* `ae_thetaX_spec`, `ae_thetaX_isSome`: the coalescence numbers `θ_k = (θ_k^-, θ_k)` exist and are the
  componentwise smallest pair.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

/-- **Coalescence of q-most geodesics from boundary vertices.** -/
theorem ae_qgeod_coalesce (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' : ℤ) (x x' : ℕ) (p p' : ℕ → ℕ),
      xk (shiftSeq ξ 0) k = some x → xk (shiftSeq ξ 0) k' = some x' →
      IsQMostGeodesic left X (shiftSeq ξ 0) x p → IsQMostGeodesic left X (shiftSeq ξ 0) x' p' →
      ∃ a b : ℕ, ∀ t, p (t + a) = p' (t + b) := by
  filter_upwards [ae_infGeodesic_visits_cut W X, ae_qgeod_merge W X left] with ξ hvis hmerge
    k k' x x' p p' hx hx' hp hp'
  obtain ⟨v, -, hv⟩ := hvis (max k.natAbs k'.natAbs)
  obtain ⟨i, hi⟩ := hv k x (by omega) (by omega) hx p hp.1 0
  obtain ⟨j, hj⟩ := hv k' x' (by omega) (by omega) hx' p' hp'.1 0
  have hi' : edgeEnd (shiftSeq ξ 0) (p (i + 1)) false = some (hpNat (v 0)) := by
    rw [← (hp.1.2.1 i).2]; exact hi
  have hj' : edgeEnd (shiftSeq ξ 0) (p' (j + 1)) false = some (hpNat (v 0)) := by
    rw [← (hp'.1.2.1 j).2]; exact hj
  have := hmerge k k' x x' p p' hx hx' hp hp' (i + 1) (j + 1) _ hi' hj'
  exact ⟨i + 1, j + 1, fun t => by
    have h := this t
    rwa [Nat.add_comm (i + 1) t, Nat.add_comm (j + 1) t] at h⟩

/-- `P^q_{x_k}` exists for every `k`, almost surely. -/
theorem ae_qGeod_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (qGeod left X (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_existsUnique_xk W X left, ae_tauK_isSome W] with ξ hex htau k
  obtain ⟨n, hn⟩ := htau k
  obtain ⟨x, hx, -⟩ := tauK_spec hn
  obtain ⟨p, hp, hu⟩ := hex k x hx
  unfold qGeod
  rw [hx, Option.bind_some, qGeodFrom_eq_some hp hu]
  rfl

/-- **The coalescence numbers `θ_k` of (4.4).**  Almost surely, for every `k`, the q-most geodesics `p`
from `x_{k-1}` and `q` from `x_k` coalesce, and `thetaX` is their componentwise smallest coalescence pair. -/
theorem ae_thetaX_spec (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ), ∃ (x x' : ℕ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      xk (shiftSeq ξ 0) (k - 1) = some x ∧ xk (shiftSeq ξ 0) k = some x' ∧
      IsQMostGeodesic left X (shiftSeq ξ 0) x p ∧ IsQMostGeodesic left X (shiftSeq ξ 0) x' q ∧
      thetaX left X (shiftSeq ξ 0) k = some θ ∧ (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by
  filter_upwards [ae_existsUnique_xk W X left, ae_tauK_isSome W, ae_qgeod_coalesce W X left] with ξ hex
    htau hco k
  obtain ⟨n, hn⟩ := htau (k - 1)
  obtain ⟨n', hn'⟩ := htau k
  obtain ⟨x, hx, -⟩ := tauK_spec hn
  obtain ⟨x', hx', -⟩ := tauK_spec hn'
  obtain ⟨p, hp, hup⟩ := hex (k - 1) x hx
  obtain ⟨q, hq, huq⟩ := hex k x' hx'
  obtain ⟨a, b, hab⟩ := hco (k - 1) k x x' p q hx hx' hp hq
  obtain ⟨θ, hθ⟩ := coalescence_isSome_of_injective (isInfGeodesic_injective hp.1)
    (isInfGeodesic_injective hq.1) ⟨a, b, hab⟩
  obtain ⟨h1, h2⟩ := coalescence_spec hθ
  refine ⟨x, x', p, q, θ, hx, hx', hp, hq, ?_, h1, h2⟩
  unfold thetaX qGeod
  rw [hx, hx', Option.bind_some, Option.bind_some, qGeodFrom_eq_some hp hup,
    qGeodFrom_eq_some hq huq, Option.bind_some, Option.bind_some, hθ]

/-- The coalescence numbers exist for every `k`, almost surely. -/
theorem ae_thetaX_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (thetaX left X (shiftSeq ξ 0) k).isSome := by
  filter_upwards [ae_thetaX_spec W X left] with ξ h k
  obtain ⟨-, -, -, -, θ, -, -, -, -, hθ, -, -⟩ := h k
  rw [hθ]
  rfl

end BipolarBusemann.Internal.Section4

end
