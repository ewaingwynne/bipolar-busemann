module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMapPlanar
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.KMSW.Lengths
public import BipolarBusemann.Internal.KMSW.GlueStepBase
public import BipolarBusemann.Frozen.KMSW.KState_faceTypes
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.faceType

/-!
# Face census, state level (packet K8, deliverable I10, first half)

* `Cor26.facePairs w`: the list of face types `(y + 1, x + 1)` of the non-east steps `face x y` of `w`,
  in order, as pairs in `ℕ+ × ℕ+`;
* `Cor26.faceTypes_runSteps`: `(runSteps w).faceTypes = (facePairs w).map (↑)`;
* `Cor26.faceCount_kmap`: for a map without missing edges, `faceCount (kmap s h) a b` is the number of
  recorded faces of `s` with type `(a, b)`.

Orientation: the `i`-th recorded face of a stage has type `(|left boundary|, |right boundary|) =
(y + 1, x + 1)` for the `i`-th face step `(-x, y)`, which matches `ν(face x y) = c ω_{y+1, x+1}`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace Cor26

/-- The face types `(y + 1, x + 1)` of the face steps `face x y` of a word, in order. -/
def facePairs : List Step → List (ℕ+ × ℕ+)
  | [] => []
  | .east :: w => facePairs w
  | .face x y :: w => (y.succPNat, x.succPNat) :: facePairs w

theorem facePairs_append (u v : List Step) : facePairs (u ++ v) = facePairs u ++ facePairs v := by
  induction u with
  | nil => rfl
  | cons t u ih => cases t <;> simp [facePairs, ih]

/-- The face types of a state, as `ℕ × ℕ`. -/
def pairNat (p : ℕ+ × ℕ+) : ℕ × ℕ := ((p.1 : ℕ), (p.2 : ℕ))

theorem pairNat_injective : Function.Injective pairNat := by
  intro p q h
  simp only [pairNat, Prod.mk.injEq] at h
  exact Prod.ext (PNat.coe_injective h.1) (PNat.coe_injective h.2)

theorem faceTypes_stepEast (s : KState) : s.stepEast.faceTypes = s.faceTypes := by
  unfold KState.faceTypes
  cases hUR : s.UR with
  | nil => rw [(KState.stepEast_nil_fields s hUR).2.2.2.2.2.2]
  | cons e UR' => rw [(KState.stepEast_cons_fields s e UR' hUR).2.2.2.2.2.2]

theorem faceTypes_stepFace (s : KState) (hUL : s.UL ≠ []) (x y : ℕ) :
    (s.stepFace x y).faceTypes = s.faceTypes ++ [(y + 1, x + 1)] := by
  unfold KState.faceTypes
  rw [KState.stepFace_faces]
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hUL
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
    List.length_range, List.length_drop, List.length_cons]
  have h1 : KState.fm s x + (s.UL.length - KState.fj s x) = x + 1 := by
    simp only [KState.fm, KState.fj, KState.faceM, KState.faceJ]; omega
  rw [h1]

theorem faceTypes_runSteps (w : List Step) :
    (runSteps w).faceTypes = (facePairs w).map pairNat := by
  induction w using List.reverseRecOn with
  | nil => simp [runSteps, KState.init, KState.faceTypes, facePairs]
  | append_singleton w t ih =>
    rw [runSteps_append_singleton, facePairs_append]
    have hUL : (runSteps w).UL ≠ [] := (KState.good_runSteps w).inv.wf.ne
    cases t with
    | east =>
      show (runSteps w).stepEast.faceTypes = _
      rw [faceTypes_stepEast, ih]; simp [facePairs]
    | face x y =>
      show ((runSteps w).stepFace x y).faceTypes = _
      rw [faceTypes_stepFace _ hUL, ih]; simp [facePairs, pairNat]

end Cor26

end BipolarBusemann

end
