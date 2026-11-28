module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorSel
public import BipolarBusemann.Internal.Transport.Coupling
public import BipolarBusemann.Internal.LocalLimit.ExhaustMain
public import BipolarBusemann.Frozen.Infinite.leftPathPlane
public import BipolarBusemann.Frozen.Infinite.rightPathPlane
public import BipolarBusemann.Frozen.Infinite.leftInPathPlane
public import BipolarBusemann.Frozen.Infinite.betaR
public import BipolarBusemann.Frozen.Infinite.betaV
public import BipolarBusemann.Frozen.Infinite.betaL

/-!
# The mirror selector isomorphism and its path corollaries (packet LL-T4d1)

* `rightInPathPlane`: the mirror of the frozen `leftInPathPlane`;
* `MirrorSel ξ η`: a time bijection `tm` with `tm 0 = 0` exchanging the leftmost and rightmost outgoing
  and incoming selectors (the `glue_iff` field of the design's `MirrorPlaneIso` is left to packet T4d2,
  which will define `MirrorPlaneIso` as an extension of `MirrorSel`);
* `mirrorSel_of_ballOfPlane_eq`: the deterministic core of II-1;
* `MirrorSel.leftPath`, `rightPath`, `leftInPath`, `rightInPath`: paths are exchanged;
* `MirrorSel.betaV_rightPath`, `betaR_leftPath`, `betaL_rightInPath`: the `beta` corollaries;
* `ae_mirrorSel`: almost surely `ξ` and `Ψ ξ` are related by a `MirrorSel`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The times of the edges of the rightmost directed path from `-∞` to the vertex `p` (mirror of the
frozen `leftInPathPlane`). -/
def rightInPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ
  | 0, p => rightInPlane ξ p.1 p.2
  | n + 1, p => (rightInPlane ξ p.1 p.2).bind fun t => rightInPathPlane ξ n (t, false)

/-- A mirror correspondence of the selectors of `ξ` and `η`: a time bijection fixing `0` that exchanges
the leftmost and rightmost outgoing selectors and the leftmost and rightmost incoming selectors. -/
structure MirrorSel (ξ η : ℤ → Step) where
  tm : ℤ ≃ ℤ
  tm_zero : tm 0 = 0
  leftOut : ∀ (j : ℤ) (σ : Bool), (leftOutPlane ξ j σ).map tm = rightOutPlane η (tm j) σ
  rightOut : ∀ (j : ℤ) (σ : Bool), (rightOutPlane ξ j σ).map tm = leftOutPlane η (tm j) σ
  leftIn : ∀ (j : ℤ) (σ : Bool), (leftInPlane ξ j σ).map tm = rightInPlane η (tm j) σ
  rightIn : ∀ (j : ℤ) (σ : Bool), (rightInPlane ξ j σ).map tm = leftInPlane η (tm j) σ

section Transport

variable {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
  (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
  (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j))
include h1 h2 htm

theorem leftOutPlane_transport (j : ℤ) (σ : Bool) :
    (leftOutPlane ξ j σ).map tm = rightOutPlane η (tm j) σ :=
  planeSel_transport h1 h2 htm KState.leftOut KState.rightOut @RFMapOn.isLeftOut @RFMapOn.isRightOut
    (fun {_} => KState.leftOut_iff_isSel)
    (fun {_} => KState.rightOut_iff_isSel)
    (fun ξ j σ _ _ ha hk hint => leftOutPlane_eq_of_interior ξ j σ ha hk hint)
    (fun ξ j σ _ _ ha hk hint => rightOutPlane_eq_of_interior ξ j σ ha hk hint)
    (fun A d0 d => (A.isSel_mirror_rightOut d0 d).symm)
    (fun h d hd => h.isRightOut_eq hd) j σ

theorem rightOutPlane_transport (j : ℤ) (σ : Bool) :
    (rightOutPlane ξ j σ).map tm = leftOutPlane η (tm j) σ :=
  planeSel_transport h1 h2 htm KState.rightOut KState.leftOut @RFMapOn.isRightOut @RFMapOn.isLeftOut
    (fun {_} => KState.rightOut_iff_isSel)
    (fun {_} => KState.leftOut_iff_isSel)
    (fun ξ j σ _ _ ha hk hint => rightOutPlane_eq_of_interior ξ j σ ha hk hint)
    (fun ξ j σ _ _ ha hk hint => leftOutPlane_eq_of_interior ξ j σ ha hk hint)
    (fun A d0 d => (A.isSel_mirror d0 d).symm)
    (fun h d hd => h.isLeftOut_eq hd) j σ

theorem leftInPlane_transport (j : ℤ) (σ : Bool) :
    (leftInPlane ξ j σ).map tm = rightInPlane η (tm j) σ :=
  planeSel_transport h1 h2 htm KState.leftIn KState.rightIn @RFMapOn.isLeftIn @RFMapOn.isRightIn
    (fun {_} => KState.leftIn_iff_isSel)
    (fun {_} => KState.rightIn_iff_isSel)
    (fun ξ j σ _ _ ha hk hint => leftInPlane_eq_of_interior ξ j σ ha hk hint)
    (fun ξ j σ _ _ ha hk hint => rightInPlane_eq_of_interior ξ j σ ha hk hint)
    (fun A d0 d => (A.isSel_mirror_rightIn d0 d).symm)
    (fun h d hd => h.isRightIn_eq hd) j σ

theorem rightInPlane_transport (j : ℤ) (σ : Bool) :
    (rightInPlane ξ j σ).map tm = leftInPlane η (tm j) σ :=
  planeSel_transport h1 h2 htm KState.rightIn KState.leftIn @RFMapOn.isRightIn @RFMapOn.isLeftIn
    (fun {_} => KState.rightIn_iff_isSel)
    (fun {_} => KState.leftIn_iff_isSel)
    (fun ξ j σ _ _ ha hk hint => rightInPlane_eq_of_interior ξ j σ ha hk hint)
    (fun ξ j σ _ _ ha hk hint => leftInPlane_eq_of_interior ξ j σ ha hk hint)
    (fun A d0 d => (A.isSel_mirror_leftIn d0 d).symm)
    (fun h d hd => h.isLeftIn_eq hd) j σ

end Transport

/-- **II-1, deterministic core (selector part).**  If `ξ` has plane map `x` and `η` has `x.mirror`
(both with exhausted vertices), the mirror selector correspondence exists. -/
theorem mirrorSel_of_ballOfPlane_eq {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η)
    {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    Nonempty (MirrorSel ξ η) := by
  obtain ⟨tm, h0, htm⟩ := exists_tm hξ hη h1 h2
  have htm' : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j) := htm
  exact ⟨⟨tm, h0, leftOutPlane_transport h1 h2 htm', rightOutPlane_transport h1 h2 htm',
    leftInPlane_transport h1 h2 htm', rightInPlane_transport h1 h2 htm'⟩⟩

namespace MirrorSel

variable {ξ η : ℤ → Step} (I : MirrorSel ξ η)

/-- Leftmost forward paths are sent to rightmost forward paths. -/
theorem leftPath (n : ℕ) (p : ℤ × Bool) :
    (leftPathPlane ξ n p).map I.tm = rightPathPlane η n (I.tm p.1, p.2) := by
  induction n generalizing p with
  | zero => exact I.leftOut p.1 p.2
  | succ n ih =>
    simp only [leftPathPlane, rightPathPlane]
    have h := I.leftOut p.1 p.2
    cases hl : leftOutPlane ξ p.1 p.2 with
    | none => rw [hl] at h; simp only [Option.map_none] at h; simp [← h]
    | some t =>
      rw [hl] at h; simp only [Option.map_some] at h
      simp only [Option.bind_some, ← h]
      exact ih (t, true)

/-- Rightmost forward paths are sent to leftmost forward paths. -/
theorem rightPath (n : ℕ) (p : ℤ × Bool) :
    (rightPathPlane ξ n p).map I.tm = leftPathPlane η n (I.tm p.1, p.2) := by
  induction n generalizing p with
  | zero => exact I.rightOut p.1 p.2
  | succ n ih =>
    simp only [leftPathPlane, rightPathPlane]
    have h := I.rightOut p.1 p.2
    cases hl : rightOutPlane ξ p.1 p.2 with
    | none => rw [hl] at h; simp only [Option.map_none] at h; simp [← h]
    | some t =>
      rw [hl] at h; simp only [Option.map_some] at h
      simp only [Option.bind_some, ← h]
      exact ih (t, true)

/-- Leftmost backward paths are sent to rightmost backward paths. -/
theorem leftInPath (n : ℕ) (p : ℤ × Bool) :
    (leftInPathPlane ξ n p).map I.tm = rightInPathPlane η n (I.tm p.1, p.2) := by
  induction n generalizing p with
  | zero => exact I.leftIn p.1 p.2
  | succ n ih =>
    simp only [leftInPathPlane, rightInPathPlane]
    have h := I.leftIn p.1 p.2
    cases hl : leftInPlane ξ p.1 p.2 with
    | none => rw [hl] at h; simp only [Option.map_none] at h; simp [← h]
    | some t =>
      rw [hl] at h; simp only [Option.map_some] at h
      simp only [Option.bind_some, ← h]
      exact ih (t, false)

/-- Rightmost backward paths are sent to leftmost backward paths. -/
theorem rightInPath (n : ℕ) (p : ℤ × Bool) :
    (rightInPathPlane ξ n p).map I.tm = leftInPathPlane η n (I.tm p.1, p.2) := by
  induction n generalizing p with
  | zero => exact I.rightIn p.1 p.2
  | succ n ih =>
    simp only [leftInPathPlane, rightInPathPlane]
    have h := I.rightIn p.1 p.2
    cases hl : rightInPlane ξ p.1 p.2 with
    | none => rw [hl] at h; simp only [Option.map_none] at h; simp [← h]
    | some t =>
      rw [hl] at h; simp only [Option.map_some] at h
      simp only [Option.bind_some, ← h]
      exact ih (t, false)

/-- `β_n` (leftmost path from `λ_n^-`) is sent to the rightmost path from the tail of the image edge. -/
theorem betaV_rightPath (n : ℤ) (k : ℕ+) :
    (betaV ξ n k).map I.tm = rightPathPlane η ((k : ℕ) - 1) (I.tm n, false) :=
  I.leftPath _ (n, false)

/-- `β_n^R` (rightmost path from `λ_n^+`) is sent to the leftmost path from the head of the image edge. -/
theorem betaR_leftPath (n : ℤ) (k : ℕ+) :
    (betaR ξ n k).map I.tm = leftPathPlane η ((k : ℕ) - 1) (I.tm n, true) :=
  I.rightPath _ (n, true)

/-- `β_n^L` (leftmost path from `-∞` to `λ_n^-`) is sent to the rightmost such path. -/
theorem betaL_rightInPath (n : ℤ) (k : ℕ+) :
    (betaL ξ n k).map I.tm = rightInPathPlane η ((k : ℕ) - 1) (I.tm n, false) :=
  I.leftInPath _ (n, false)

end MirrorSel

/-- Almost surely, the plane sequence `ξ` and its mirror coupling `Ψ ξ` are related by a `MirrorSel`. -/
theorem ae_mirrorSel (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, Nonempty (MirrorSel ξ (Transport.Psi ξ)) := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hV hiso hVΨ
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  exact mirrorSel_of_ballOfPlane_eq hV hVΨ hx hiso

end BipolarBusemann

end
