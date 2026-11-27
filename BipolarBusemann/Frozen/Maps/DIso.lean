/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.Probability.BSLocalCylinderMeasurable

/-!
# `DIso`: An isomorphism of finite directed maps with missing edges
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

/-- An isomorphism of finite directed maps with missing edges (Definitions 2.1 and 2.2 together
with the conventions of S1-P3): a bijection of darts commuting with the edge involution and the
rotation (hence orientation preserving), preserving the `missing` flag and the orientation (`tail`
darts), and mapping the external face onto the external face.  `outer` compares FACES (the marked
dart of the carrier is irrelevant): `e` maps the `faceSucc`-orbit of the marked dart of `M` onto the
orbit of the marked dart of `M'`.  Isomorphism classes of maps with `n` edges are the maps of the
paper up to orientation-preserving homeomorphism of the plane preserving edge orientations
(`paper.txt:L82`, `paper.txt:L102-110`, `paper.txt:L547-556`). -/
structure DIso {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N')) where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (M.edgeInv d) = M'.edgeInv (e d)
  rot : ∀ d, e (M.rot d) = M'.rot (e d)
  missing : ∀ d, M.missing d ↔ M'.missing (e d)
  tail : ∀ d, M.tail d ↔ M'.tail (e d)
  outer : ∀ d, M.IsOuter d ↔ M'.IsOuter (e d)

end BipolarBusemann

end

end
