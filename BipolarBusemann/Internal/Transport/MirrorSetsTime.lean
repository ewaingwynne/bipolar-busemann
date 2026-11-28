module

public import Mathlib
public import BipolarBusemann.Internal.Transport.MirrorSets

/-!
# The plane objects under the mirror isomorphism (packet T3a, part 2: the time order)

`futureM η m` is the set of times of `η` that are the images of `{t ≥ n}` (with `m = tm n`) and
`pastM η m` the images of `{t ≤ n}`:

* `MirrorPlaneIso.image_future`: `tm '' {t | n ≤ t} = futureM η (tm n)`;
* `MirrorPlaneIso.image_past`: `tm '' {t | t ≤ n} = pastM η (tm n)`.

Both transport the two time-order descriptions of `Sub213` (`lemma_2_13_submap`) through the time
bijection, the set images of `MirrorSets` and `MirrorFaceMap.leftFaces`/`rightFaces`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The mirrored time-order set: the edges of `η` that are the image of `{t ≥ n}`, `m = tm n`. -/
def futureM (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | (t = m ∨ t ∈ betaLRSet η m) ∨ (t ∉ betaRLSet η m ∧
    ∃ j ∈ RightFacesPlane η (betaRLSet η m ∪ {m} ∪ betaLRSet η m),
      faceLeftOf η t = some j ∨ faceRightOf η t = some j)}

/-- The mirrored past set: the edges of `η` that are the image of `{t ≤ n}`, `m = tm n`. -/
def pastM (η : ℤ → Step) (m : ℤ) : Set ℤ :=
  {t | (t = m ∨ t ∈ betaRLSet η m) ∨ (t ∉ betaLRSet η m ∧
    ∃ j ∈ LeftFacesPlane η (betaRLSet η m ∪ {m} ∪ betaLRSet η m),
      faceLeftOf η t = some j ∨ faceRightOf η t = some j)}

namespace MirrorPlaneIso

variable {ξ η : ℤ → Step} (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I)

include F in
/-- **The image of the future under the mirror.** -/
theorem image_future (hξ : VertexExh ξ) (n : ℤ) (h : Sub213 ξ n) :
    I.tm '' {t | n ≤ t} = futureM η (I.tm n) := by
  ext s
  obtain ⟨t, rfl⟩ := I.tm.surjective s
  rw [I.tm.injective.mem_set_image]
  have key := Set.ext_iff.1 h.2.2.1 t
  simp only [Set.mem_ofPred_eq] at key
  have hpt : RightFacesPlane η (betaRLSet η (I.tm n) ∪ {I.tm n} ∪ betaLRSet η (I.tm n)) =
      F.fm '' LeftFacesPlane ξ (pathTimes ξ n) := by
    rw [F.leftFaces hξ, I.image_pathTimes]; rfl
  have hface := F.edge_face_iff hξ (MirrorFaceMap.leftFaces_subset (pathTimes ξ n)) t
  have hL : I.tm t ∈ betaRLSet η (I.tm n) ↔ ∃ k : ℕ+, betaL ξ n k = some t := by
    rw [← I.image_betaLSet n, I.tm.injective.mem_set_image]; rfl
  have hR : I.tm t ∈ betaLRSet η (I.tm n) ↔ ∃ k : ℕ+, betaR ξ n k = some t := by
    rw [← I.image_betaRSet n, I.tm.injective.mem_set_image]; rfl
  change n ≤ t ↔ (I.tm t = I.tm n ∨ I.tm t ∈ betaLRSet η (I.tm n)) ∨
    (I.tm t ∉ betaRLSet η (I.tm n) ∧ ∃ j ∈ RightFacesPlane η
      (betaRLSet η (I.tm n) ∪ {I.tm n} ∪ betaLRSet η (I.tm n)),
      faceLeftOf η (I.tm t) = some j ∨ faceRightOf η (I.tm t) = some j)
  rw [hpt, ← hface, hL, hR, I.tm.injective.eq_iff]
  exact key

include F in
/-- **The image of the past under the mirror.** -/
theorem image_past (hξ : VertexExh ξ) (n : ℤ) (h : Sub213 ξ n) :
    I.tm '' {t | t ≤ n} = pastM η (I.tm n) := by
  ext s
  obtain ⟨t, rfl⟩ := I.tm.surjective s
  rw [I.tm.injective.mem_set_image]
  have key := Set.ext_iff.1 h.2.2.2.1 t
  simp only [Set.mem_ofPred_eq] at key
  have hpt : LeftFacesPlane η (betaRLSet η (I.tm n) ∪ {I.tm n} ∪ betaLRSet η (I.tm n)) =
      F.fm '' RightFacesPlane ξ (pathTimes ξ n) := by
    rw [F.rightFaces hξ, I.image_pathTimes]; rfl
  have hface := F.edge_face_iff hξ (MirrorFaceMap.rightFaces_subset (pathTimes ξ n)) t
  have hL : I.tm t ∈ betaRLSet η (I.tm n) ↔ ∃ k : ℕ+, betaL ξ n k = some t := by
    rw [← I.image_betaLSet n, I.tm.injective.mem_set_image]; rfl
  have hR : I.tm t ∈ betaLRSet η (I.tm n) ↔ ∃ k : ℕ+, betaR ξ n k = some t := by
    rw [← I.image_betaRSet n, I.tm.injective.mem_set_image]; rfl
  change t ≤ n ↔ (I.tm t = I.tm n ∨ I.tm t ∈ betaRLSet η (I.tm n)) ∨
    (I.tm t ∉ betaLRSet η (I.tm n) ∧ ∃ j ∈ LeftFacesPlane η
      (betaRLSet η (I.tm n) ∪ {I.tm n} ∪ betaLRSet η (I.tm n)),
      faceLeftOf η (I.tm t) = some j ∨ faceRightOf η (I.tm t) = some j)
  rw [hpt, ← hface, hL, hR, I.tm.injective.eq_iff]
  exact key

end MirrorPlaneIso

end BipolarBusemann

end
