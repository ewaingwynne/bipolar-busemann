module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorFaceImage
public import BipolarBusemann.Internal.Transport.MirrorVtxBeta
public import BipolarBusemann.Internal.Section4.BetaIn
public import BipolarBusemann.Internal.Section4.BetaMain
public import BipolarBusemann.Frozen.Infinite.pathTimes

/-!
# The plane objects under the mirror isomorphism (packet T3a, part 1: sets and faces)

For `I : MirrorPlaneIso ξ η` (which keeps `tail` and `σ`, AUTO-28) the image of
* `β_n^L` (leftmost in-path to `λ_n^-`) is the rightmost in-path to `λ_{tm n}^-`: `betaRLSet`;
* `β_n` (leftmost path from `λ_n^-`) is the rightmost path from `λ_{tm n}^-`: `betaRVSet`;
* `β_n^R` (rightmost path from `λ_n^+`) is the leftmost path from `λ_{tm n}^+`: `betaLRSet`;
* `pathTimes ξ n` is `pathTimesM η (tm n)`.

The face statements use a `MirrorFaceMap`: left faces of a set of edges go to the right faces of the
image edges and conversely (`image_hatFaces`, `image_hatFaces'`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The times of the edges of the rightmost in-path to `λ_m^-`: the mirror of `betaLSet`. -/
def betaRLSet (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | ∃ k : ℕ+, rightInPathPlane η ((k : ℕ) - 1) (m, false) = some t}

/-- The times of the edges of the rightmost path from `λ_m^-`: the mirror of `betaVSet`. -/
def betaRVSet (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | ∃ k : ℕ+, rightPathPlane η ((k : ℕ) - 1) (m, false) = some t}

/-- The times of the edges of the leftmost path from `λ_m^+`: the image of `β_n^R`. -/
def betaLRSet (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | ∃ k : ℕ+, leftPathPlane η ((k : ℕ) - 1) (m, true) = some t}

/-- The mirror of `pathTimes ξ n`, with `m = tm n`. -/
def pathTimesM (η : ℤ → Step) (m : ℤ) : Set ℤ := betaRLSet η m ∪ {m} ∪ betaLRSet η m

/-- The set of values of a family of options. -/
theorem image_optionRange {tm : ℤ → ℤ} {f g : ℕ+ → Option ℤ}
    (h : ∀ k, (f k).map tm = g k) :
    tm '' {t | ∃ k, f k = some t} = {t | ∃ k, g k = some t} := by
  ext s
  constructor
  · rintro ⟨t, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [← h k, hk]; rfl⟩
  · rintro ⟨k, hk⟩
    rw [← h k] at hk
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨t, ⟨k, ht⟩, e⟩

/-- `pathTimes` as a union. -/
theorem pathTimes_eq_union (ξ : ℤ → Step) (n : ℤ) :
    pathTimes ξ n = betaLSet ξ n ∪ {n} ∪ {t | ∃ k : ℕ+, betaR ξ n k = some t} := by
  ext t
  simp only [pathTimes, betaLSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  tauto

namespace MirrorPlaneIso

variable {ξ η : ℤ → Step} (I : MirrorPlaneIso ξ η)

theorem image_betaLSet (n : ℤ) : I.tm '' betaLSet ξ n = betaRLSet η (I.tm n) :=
  image_optionRange (fun k => I.betaL_rightInPath n k)

theorem image_betaVSet (n : ℤ) : I.tm '' betaVSet ξ n = betaRVSet η (I.tm n) :=
  image_optionRange (fun k => I.betaV_rightPath n k)

theorem image_betaRSet (n : ℤ) :
    I.tm '' {t | ∃ k : ℕ+, betaR ξ n k = some t} = betaLRSet η (I.tm n) :=
  image_optionRange (fun k => I.betaR_leftPath n k)

/-- **The image of `pathTimes`**. -/
theorem image_pathTimes (n : ℤ) : I.tm '' pathTimes ξ n = pathTimesM η (I.tm n) := by
  rw [pathTimes_eq_union ξ n, Set.image_union, Set.image_union, I.image_betaLSet, I.image_betaRSet,
    Set.image_singleton]
  rfl

/-- `β_n^R` goes to `β_m` for `λ_m^- = λ_{tm n}^+` (AUTO-28-correct form, set version). -/
theorem image_betaRSet_betaVSet (n : ℤ) {m : ℤ} (hm : Glue η (m, false) (I.tm n, true)) :
    I.tm '' {t | ∃ k : ℕ+, betaR ξ n k = some t} = betaVSet η m :=
  image_optionRange (fun k => I.betaR_betaV n hm k)

/-- `β_n` goes to `β_m^R` for `λ_m^+ = λ_{tm n}^-`. -/
theorem image_betaVSet_betaRSet (n : ℤ) {m : ℤ} (hm : Glue η (m, true) (I.tm n, false)) :
    I.tm '' betaVSet ξ n = {t | ∃ k : ℕ+, betaR η m k = some t} :=
  image_optionRange (fun k => I.betaV_betaR n hm k)

end MirrorPlaneIso

namespace MirrorFaceMap

variable {ξ η : ℤ → Step} {I : MirrorPlaneIso ξ η} (F : MirrorFaceMap I)

theorem rtg_mem_faceTimes {P : Set ℤ} {a b : ℤ} (ha : a ∈ faceTimes ξ)
    (h : Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) a b) :
    b ∈ faceTimes ξ := by
  induction h with
  | refl => exact ha
  | tail _ hbc =>
    rcases hbc with h | h
    · exact (adj_mem h).2
    · exact (adj_mem h).1

theorem leftFaces_subset (P : Set ℤ) : LeftFacesPlane ξ P ⊆ faceTimes ξ := by
  rintro j ⟨t, -, j0, hl, hr⟩
  exact rtg_mem_faceTimes (mem_faceTimes_left hl) hr

theorem rightFaces_subset (P : Set ℤ) : RightFacesPlane ξ P ⊆ faceTimes ξ := by
  rintro j ⟨t, -, j0, hl, hr⟩
  exact rtg_mem_faceTimes (mem_faceTimes_right hl) hr

/-- An edge borders a face of `S` iff its image borders a face of `fm '' S` (sides exchanged). -/
theorem edge_face_iff (hξ : VertexExh ξ) {S : Set ℤ} (hS : S ⊆ faceTimes ξ) (t : ℤ) :
    (∃ j ∈ S, faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j) ↔
      ∃ k ∈ F.fm '' S, faceLeftOf η (I.tm t) = some k ∨ faceRightOf η (I.tm t) = some k := by
  constructor
  · rintro ⟨j, hj, hl | hr⟩
    · exact ⟨F.fm j, ⟨j, hj, rfl⟩, Or.inr (F.faceLeft t j hl)⟩
    · exact ⟨F.fm j, ⟨j, hj, rfl⟩, Or.inl (F.faceRight t j hr)⟩
  · rintro ⟨k, ⟨j, hj, rfl⟩, hl | hr⟩
    · obtain ⟨j0, hj0⟩ := faceRightOf_exists hξ t
      have e := F.faceRight t j0 hj0
      rw [hl] at e
      have : j = j0 := F.fm_bij.injOn (hS hj) (mem_faceTimes_right hj0) (Option.some.inj e)
      subst this
      exact ⟨j, hj, Or.inr hj0⟩
    · obtain ⟨j0, hj0⟩ := faceLeftOf_exists hξ t
      have e := F.faceLeft t j0 hj0
      rw [hr] at e
      have : j = j0 := F.fm_bij.injOn (hS hj) (mem_faceTimes_left hj0) (Option.some.inj e)
      subst this
      exact ⟨j, hj, Or.inl hj0⟩

/-- **Faces to the right of `β_n^L ∪ β_n` go to faces to the left of the mirrored paths.** -/
theorem image_hatFaces (hξ : VertexExh ξ) (n : ℤ) :
    F.fm '' RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) =
      LeftFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n)) := by
  rw [F.rightFaces hξ, Set.image_union, I.image_betaLSet, I.image_betaVSet]

/-- **Faces to the left of `β_n^L ∪ β_n` go to faces to the right of the mirrored paths.** -/
theorem image_hatFaces' (hξ : VertexExh ξ) (n : ℤ) :
    F.fm '' LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) =
      RightFacesPlane η (betaRLSet η (I.tm n) ∪ betaRVSet η (I.tm n)) := by
  rw [F.leftFaces hξ, Set.image_union, I.image_betaLSet, I.image_betaVSet]

end MirrorFaceMap

end BipolarBusemann

end
