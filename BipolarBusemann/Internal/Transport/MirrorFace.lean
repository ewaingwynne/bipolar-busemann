module

public import Mathlib
public import BipolarBusemann.Internal.Transport.FaceCorrIso
public import BipolarBusemann.Internal.Transport.MirrorVtx
public import BipolarBusemann.Internal.Boundary.FaceEx

/-!
# The mirror face map (packet LL-T4e2, part 1)

* `faceTimes ξ`: the times of the faces of the plane map `ξ`;
* `MirrorFaceMap I`: a bijection `fm` between the face times of `ξ` and `η` that sends the left (right) face
  of the edge `t` of `ξ` to the right (left) face of the edge `I.tm t` of `η`;
* `exists_mirrorFaceMap_of_tmData`: existence, for a `MirrorPlaneIso` whose time bijection has window data
  (`TmData`) in both directions (a bare `MirrorPlaneIso` forgets this data);
* `exists_mirrorFaceMap`: existence of a `MirrorPlaneIso` with a `MirrorFaceMap`;
* `ae_mirrorFaceMap`: the almost sure version for `η = Psi ξ`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The times of the faces of the plane map `ξ`: those that are the left or right face of some edge. -/
def faceTimes (ξ : ℤ → Step) : Set ℤ :=
  {j | ∃ t, faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j}

theorem mem_faceTimes_iff {ξ : ℤ → Step} {j : ℤ} :
    j ∈ faceTimes ξ ↔ ∃ (t : ℤ) (σ : Bool), faceSidePlane ξ t σ = some j := by
  constructor
  · rintro ⟨t, h | h⟩
    · exact ⟨t, false, h⟩
    · exact ⟨t, true, h⟩
  · rintro ⟨t, σ, h⟩
    cases σ
    · exact ⟨t, Or.inl h⟩
    · exact ⟨t, Or.inr h⟩

/-- **The mirror face map.**  A bijection between the face times of `ξ` and of `η` under which the left face
of the edge `t` of `ξ` is the right face of the edge `I.tm t` of `η`, and conversely. -/
structure MirrorFaceMap {ξ η : ℤ → Step} (I : MirrorPlaneIso ξ η) where
  fm : ℤ → ℤ
  fm_bij : Set.BijOn fm (faceTimes ξ) (faceTimes η)
  faceLeft : ∀ t j, faceLeftOf ξ t = some j → faceRightOf η (I.tm t) = some (fm j)
  faceRight : ∀ t j, faceRightOf ξ t = some j → faceLeftOf η (I.tm t) = some (fm j)

/-- Existence of the face map, for a mirror plane isomorphism whose time bijection has window data in both
directions. -/
theorem exists_mirrorFaceMap_of_tmData {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ)
    (hη : VertexExh η) (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror)
    (I : MirrorPlaneIso ξ η) (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (I.tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (I.tm.symm j)) :
    Nonempty (MirrorFaceMap I) := by
  classical
  have htm2 : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ ((I.tm : ℤ → ℤ) j) := htm
  -- the image face of a face time
  have hex : ∀ j : ℤ, j ∈ faceTimes ξ → ∃ k : ℤ, ∃ t σ, faceSidePlane ξ t σ = some j ∧
      faceSidePlane η (I.tm t) (!σ) = some k := by
    intro j hj
    obtain ⟨t, σ, h⟩ := mem_faceTimes_iff.1 hj
    obtain ⟨k, -, hk, -, -⟩ := faceSide_mirror hξ hη h1 h2 htm2 h h
    exact ⟨k, t, σ, h, hk⟩
  let fm : ℤ → ℤ := fun j => if h : j ∈ faceTimes ξ then (hex j h).choose else 0
  -- the key property
  have key : ∀ (t : ℤ) (σ : Bool) (j : ℤ), faceSidePlane ξ t σ = some j →
      faceSidePlane η (I.tm t) (!σ) = some (fm j) := by
    intro t σ j hj
    have hmem : j ∈ faceTimes ξ := mem_faceTimes_iff.2 ⟨t, σ, hj⟩
    have hfm : fm j = (hex j hmem).choose := by simp only [fm, hmem, dite_true]
    obtain ⟨t0, σ0, h0, hk0⟩ := (hex j hmem).choose_spec
    obtain ⟨k, k', hk, hk', hiff⟩ := faceSide_mirror hξ hη h1 h2 htm2 hj h0
    have hkk : k = k' := hiff.1 rfl
    rw [hfm]
    rw [hk0] at hk'
    rw [hk]
    rw [hkk]
    exact congrArg some (Option.some.inj hk').symm
  refine ⟨⟨fm, ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨t, σ, h⟩ := mem_faceTimes_iff.1 hj
    exact mem_faceTimes_iff.2 ⟨I.tm t, !σ, key t σ j h⟩
  · intro j hj j' hj' hjj
    obtain ⟨t, σ, h⟩ := mem_faceTimes_iff.1 hj
    obtain ⟨t', σ', h'⟩ := mem_faceTimes_iff.1 hj'
    obtain ⟨k, k', hk, hk', hiff⟩ := faceSide_mirror hξ hη h1 h2 htm2 h h'
    have e1 := key t σ j h
    have e2 := key t' σ' j' h'
    rw [hk] at e1
    rw [hk'] at e2
    have hk1 : k = fm j := Option.some.inj e1
    have hk2 : k' = fm j' := Option.some.inj e2
    exact hiff.2 (by rw [hk1, hk2, hjj])
  · intro k hk
    obtain ⟨s, τ, h⟩ := mem_faceTimes_iff.1 hk
    obtain ⟨i, -, hi, -, -⟩ := faceSide_mirror_symm hξ hη h1 h2 htm' h h
    have hi' : i ∈ faceTimes ξ := mem_faceTimes_iff.2 ⟨_, _, hi⟩
    refine ⟨i, hi', ?_⟩
    have := key _ _ i hi
    simp only [Equiv.apply_symm_apply, Bool.not_not] at this
    rw [h] at this
    exact (Option.some.inj this).symm
  · intro t j hj
    exact key t false j hj
  · intro t j hj
    exact key t true j hj

/-- **Existence of the mirror face map.**  There is a mirror plane isomorphism of `ξ` and `η` (with window
data) together with a mirror face map for it.  (A bare `MirrorPlaneIso` does not determine the faces by
itself, so the isomorphism is built from the window data.) -/
theorem exists_mirrorFaceMap {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ I : MirrorPlaneIso ξ η, Nonempty (MirrorFaceMap I) := by
  obtain ⟨tm, h0, htm, htm'⟩ := exists_tm_data hξ hη h1 h2
  have htm2 : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ ((tm : ℤ → ℤ) j) := htm
  let I : MirrorPlaneIso ξ η := ⟨⟨tm, h0, leftOutPlane_transport h1 h2 htm2,
    rightOutPlane_transport h1 h2 htm2, leftInPlane_transport h1 h2 htm2,
    rightInPlane_transport h1 h2 htm2⟩, glue_iff_of_tmData hξ hη h1 h2 htm2⟩
  exact ⟨I, exists_mirrorFaceMap_of_tmData hξ hη h1 h2 I htm htm'⟩

/-- Almost surely, `ξ` and its mirror coupling `Psi ξ` have a mirror plane isomorphism with a face map. -/
theorem ae_mirrorFaceMap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), Nonempty (MirrorFaceMap I) := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hV hiso hVΨ
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  exact exists_mirrorFaceMap hV hVΨ hx hiso

end BipolarBusemann

end
