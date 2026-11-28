/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideBdy
public import BipolarBusemann.Frozen.Infinite.eastVtx
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx
public import BipolarBusemann.Frozen.Infinite.ulEntry
public import BipolarBusemann.Frozen.Infinite.lrEntry
public import BipolarBusemann.Frozen.Maps.MapWM_ofRel
public import BipolarBusemann.Frozen.KMSW.KSubDM

/-!
# Prop 3.7, geometry, step 8: the finite sides `M^L_s`, `M^R_s` (packet G5b; S37.6; AUTO-26)

[BG25, §4.3]: `M̂^L_s` is the submap of the left side `M̂^L` of `P̂` consisting of the vertices that can be joined
to the `s`-th vertex of the left boundary of `M̂^L` by a directed path in `M̂^L`, with the edges (and faces) of
`M̂^L` all of whose vertices are of this type; the same on the right with the right boundary.  The `s`-th
vertex of the left (right) boundary is `leftBdyVtx ζ s` (`eastVtx ζ s`), `s = 0` being the source.

* `DsetZ ζ side p s`: the edge ids of that submap, `p` the q-most geodesic;
* `sideMapZ side q X s ζ : Option MapWM`: its class, as a `MapWM.ofRel` of the stage restrictions `KSubDM`
  (the pattern of `firstBead`), marked at the first edge of the boundary (`ulEntry ζ 0`, resp. the reverse
  dart of `lrEntry ζ 0`) so that the external face is the face of the boundary;
* the finite counterpart on a bipolar map `A` (the left or right part of `M̂(T_{m_k})`):
  `dslF A side s` (darts of the submap reaching the `s`-th boundary vertex), `sideMapF side s : Option MAll →
  Option MapWM`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-! ### The infinite map -/

/-- The `s`-th vertex of the left (`side = true`) or right (`side = false`) boundary of `M_{0,∞}`. -/
def bdyVtxZ (ζ : ℕ → Step) (side : Bool) (s : ℕ) : Option ℕ :=
  if side then leftBdyVtx ζ s else eastVtx ζ s

/-- The edge ids of `M̂^side_s`: edges of the closed side of `P` with both endpoints joined to the `s`-th
boundary vertex by a directed path of edges of the side. -/
def DsetZ (ζ : ℕ → Step) (side : Bool) (p : ℕ → ℕ) (s : ℕ) : Set ℕ :=
  {e | e ∈ SideEdgesHalf ζ (Set.range p) side ∧ IsActiveEdge ζ e ∧
    ∃ a b u, edgeEnd ζ e false = some a ∧ edgeEnd ζ e true = some b ∧ bdyVtxZ ζ side s = some u ∧
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ (Set.range p) side)) a u ∧
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ (Set.range p) side)) b u}

/-- The marker edge and dart of the side map: the first edge of the boundary and its dart on the external
face. -/
def markEdgeZ (ζ : ℕ → Step) (side : Bool) : Option ℕ := if side then ulEntry ζ 0 else lrEntry ζ 0

/-- **`M̂^L_s` (`side = true`) and `M̂^R_s` (`side = false`)** of the proof of [BG25, Prop. 4.7] (AUTO-26):
the class in `MapWM` of the restriction of the stage maps to `DsetZ`, rooted at the boundary. -/
def sideMapZ (side q : Bool) (X : XDPKind) (s : ℕ) (ζ : ℕ → Step) : Option MapWM :=
  (qGeod q X ζ 0).bind fun p =>
    MapWM.ofRel fun _ M => ∃ e0, markEdgeZ ζ side = some e0 ∧
      ∀ᶠ k in Filter.atTop,
        Nonempty (KSubDM (stageN ζ k) (DsetZ ζ side p s) ∅ (2 * e0 + (if side then 0 else 1)) M)

/-! ### A finite bipolar map -/

section Fin

variable {n : ℕ}

/-- One step of vertices along a present forward dart. -/
def ancF (A : DirectedMapWithMissing (Fin n)) (a b : MapVertex A) : Prop :=
  ∃ d, A.tail d ∧ ¬ A.missing d ∧ dartTailVertex A d = a ∧ dartHeadVertex A d = b

/-- The first dart of the left boundary (external, forward, leaving the source; `side = true`), resp. the
reverse of the first dart of the right boundary (external, backward, entering the source). -/
def bdyDartF (side : Bool) (A : DirectedMapWithMissing (Fin n)) (y : Fin n) : Prop :=
  A.IsOuter y ∧ ¬ A.missing y ∧
    if side then A.tail y ∧ IsSourceV A (dartTailVertex A y)
    else ¬ A.tail y ∧ IsSourceV A (dartHeadVertex A y)

/-- The `s`-th vertex of the left (`side = true`: tail along `φ`) or right (`side = false`: head along `φ⁻¹`)
boundary. -/
def bdyVtxF (A : DirectedMapWithMissing (Fin n)) (side : Bool) (s : ℕ) (u : MapVertex A) : Prop :=
  ∃ y, bdyDartF side A y ∧
    u = if side then dartTailVertex A ((A.toCombinatorialMap.faceSucc)^[s] y)
      else dartHeadVertex A ((A.toCombinatorialMap.faceSucc.symm)^[s] y)

/-- The darts of the finite submap: edges with both ends joined to the `s`-th boundary vertex. -/
def dslF (A : DirectedMapWithMissing (Fin n)) (side : Bool) (s : ℕ) : Set (Fin n) :=
  {d | ∃ f, (f = d ∨ f = A.edgeInv d) ∧ A.tail f ∧ ¬ A.missing f ∧ ∃ u, bdyVtxF A side s u ∧
    Relation.ReflTransGen (ancF A) (dartTailVertex A f) u ∧
    Relation.ReflTransGen (ancF A) (dartHeadVertex A f) u}

end Fin

/-- The relation selecting the restrictions of a representative of `x` to the side submap. -/
def sideRel (x : MAll) (side : Bool) (s : ℕ) :
    (N : ℕ) → DirectedMapWithMissing (Fin N) → Prop := fun N M =>
  ∃ (A : Rep x.1 x.2.1 x.2.2.1) (_ : x.2.2.2 = Quotient.mk (isoSetoid _ _ _) A)
    (ι : Fin N ↪ Fin (2 * x.1)), IsRestriction A.1 M ι ∧
      Set.range ι = dslF A.1 side s ∧ bdyDartF side A.1 (ι M.outer)

/-- The class of the finite side submap of a class `x ∈ MAll` (a left or right part). -/
def sideMapF (side : Bool) (s : ℕ) : Option MAll → Option MapWM
  | none => none
  | some x => MapWM.ofRel (sideRel x side s)

end BipolarBusemann.Internal.Quadrant

end
