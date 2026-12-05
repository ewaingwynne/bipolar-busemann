module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RestS1Quad

/-!
# `SideMirror`: assembly from the mirror identity of the side edge times

* `tauN ξ`: `τ₁` as a natural number;
* `SideTimesMirror W xdp left`: the planar core (S2 + S3 of `review/plans/rest-interface.md`): almost surely, every
  mirror plane isomorphism `I` of `ξ` and `Ψ ξ` with window data carries the plane times of the closed left side
  of the q-most geodesic `P̂` of the quadrant `M̂_{τ₁,∞}(ξ)` onto those of the closed right side of the q̄-most
  geodesic of `M̂_{τ̄₁,∞}(Ψ ξ)`, and the first edge to the first edge;
* `sideMirror_of_sideTimesMirror`: `SideTimesMirror W xdp left → SideMirror W xdp left` (conditional helper):
  `ae_qSide_right_eq_hat` at `W.dual`, S4 (`ae_qSide_quad_eq_planeSub`) on both sides, `planeSubBall_mirror`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust

/-- `τ₁` as a natural number (`0` off the event where it exists). -/
def tauN (ξ : ℤ → Step) : ℕ := (tauK (shiftSeq ξ 0) 1).getD 0

theorem tauN_of_tauK {ξ : ℤ → Step} {n : ℕ} (hn : tauK (shiftSeq ξ 0) 1 = some n) : tauN ξ = n := by
  simp [tauN, hn]

theorem tau1Z_eq_tauN (ξ : ℤ → Step) : tau1Z ξ = (tauN ξ : ℤ) := rfl

/-- **The planar core of `SideMirror`** (S2 + S3): the mirror carries the closed left side of `P̂` in
`M̂_{τ₁,∞}(ξ)` onto the closed right side of the q̄-most geodesic of `M̂_{τ̄₁,∞}(Ψ ξ)`, as sets of plane edge times,
and the first edge to the first edge. -/
def SideTimesMirror (W : Weights) (xdp : XDPKind) (left : Bool) : Prop :=
  ∀ᵐ ξ ∂W.lawZ, ∀ (x : LocalMap) (I : MirrorPlaneIso ξ (Transport.Psi ξ)),
    ballOfPlane ξ 0 = some x → ballOfPlane (Transport.Psi ξ) 0 = some x.mirror →
    (∀ (j : ℤ) (σ : Bool), TmData ξ (Transport.Psi ξ) j σ (I.tm j)) →
    (∀ (j : ℤ) (σ : Bool), TmData (Transport.Psi ξ) ξ j σ (I.tm.symm j)) →
    I.tm '' sideTimes ξ (tauN ξ) left xdp true =
        sideTimes (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (!left) xdp false ∧
      I.tm (sideRoot ξ (tauN ξ) left xdp) = sideRoot (Transport.Psi ξ) (tauN (Transport.Psi ξ)) (!left) xdp

/-- **`SideMirror` from its planar core** (conditional helper). -/
theorem sideMirror_of_sideTimesMirror (W : Weights) (xdp : XDPKind) (left : Bool)
    (hcore : SideTimesMirror W xdp left) : SideMirror W xdp left := by
  have tr : ∀ {p : (ℤ → Step) → Prop}, (∀ᵐ η ∂W.dual.lawZ, p η) → ∀ᵐ ξ ∂W.lawZ, p (Transport.Psi ξ) :=
    fun h => ae_of_ae_map (Transport.aemeasurable_Psi W) (by rw [Transport.coup_law]; exact h)
  filter_upwards [ae_vertexExh W, Transport.coup_iso W, tr (ae_vertexExh W.dual),
    ae_qSide_quad_eq_planeSub W xdp left true, tr (ae_qSide_quad_eq_planeSub W.dual xdp (!left) false),
    tr (ae_qSide_right_eq_hat W.dual xdp (!left)), ae_tauK_isSome W, tr (ae_tauK_isSome W.dual), hcore]
    with ξ hV hiso hVΨ hS4 hS4' hstep hτ hτ' hc
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  obtain ⟨I, htm, htm'⟩ := exists_mirrorPlaneIso_data hV hVΨ hx hiso
  obtain ⟨hset, hroot⟩ := hc x I hx hiso htm htm'
  obtain ⟨n, hn⟩ := hτ 1
  obtain ⟨n', hn'⟩ := hτ' 1
  rw [tauN_of_tauK hn, tauN_of_tauK hn'] at hset hroot
  have e1 := hstep 1 n' (by exact_mod_cast hn')
  have e2 := hS4' 1 n' (by exact_mod_cast hn')
  have e3 := hS4 1 n (by exact_mod_cast hn)
  have e4 := planeSubBall_mirror hV hVΨ hx hiso I.tm htm htm' (sideTimes ξ n left xdp true) ∅
    (sideRoot ξ n left xdp)
  rw [Set.image_empty, hset, hroot] at e4
  rw [tau1Z_eq_tauN, tauN_of_tauK hn, e3, ← e4, ← e2, ← e1]
  rfl

end BipolarBusemann.Internal.Section4

end
