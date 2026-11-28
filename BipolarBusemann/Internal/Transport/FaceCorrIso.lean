module

public import Mathlib
public import BipolarBusemann.Internal.Transport.FaceCorrMirror
public import BipolarBusemann.Internal.Transport.MirrorVtx

/-!
# Mirror plane isomorphisms with their window data (packet LL-T4e1, part 4)

`MirrorPlaneIso` forgets the window data that defines its time bijection.  The face correspondence
`faceSide_mirror` needs it, so this file proves that a `MirrorPlaneIso` with window data exists.

* `exists_tm_data`: a time bijection with `TmData` in both directions;
* `exists_mirrorPlaneIso_data`: a `MirrorPlaneIso ξ η` whose time bijection has `TmData` in both directions;
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- A time bijection `tm` with `TmData` for `(ξ, η)` and for the swapped pair with `tm.symm`. -/
theorem exists_tm_data {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ tm : ℤ ≃ ℤ, tm 0 = 0 ∧ (∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) ∧
      ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (tm.symm j) := by
  have h1' : ballOfPlane ξ 0 = some x.mirror.mirror := by rw [LocalMap.mirror_mirror]; exact h1
  obtain ⟨f, hf⟩ := exists_tmGood hξ hη h1 h2
  obtain ⟨g, hg⟩ := exists_tmGood hη hξ h2 h1'
  refine ⟨⟨f, g, tm_symm h1 h2 hf hg, fun j => tm_symm h2 h1' hg hf j⟩, hf.1, hf.2, hg.2⟩

/-- **A mirror plane isomorphism with window data.** -/
theorem exists_mirrorPlaneIso_data {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ)
    (hη : VertexExh η) (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ I : MirrorPlaneIso ξ η, (∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j)) ∧
      ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j) := by
  obtain ⟨tm, h0, htm, htm'⟩ := exists_tm_data hξ hη h1 h2
  have htm2 : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ ((tm : ℤ → ℤ) j) := htm
  exact ⟨⟨⟨tm, h0, leftOutPlane_transport h1 h2 htm2, rightOutPlane_transport h1 h2 htm2,
    leftInPlane_transport h1 h2 htm2, rightInPlane_transport h1 h2 htm2⟩,
    glue_iff_of_tmData hξ hη h1 h2 htm2⟩, htm, htm'⟩

end BipolarBusemann

end
