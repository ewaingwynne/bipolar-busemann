import BipolarBusemann.Frozen.Quadrant.IsInfGeodesic
import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane
open BipolarBusemann
namespace R6
def IsInfGeodesic' (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  edgeEnd ζ (p 0) false = some x ∧
  (∀ i, IsActiveEdge ζ (p i) ∧ edgeEnd ζ (p i) true = edgeEnd ζ (p (i + 1)) false) ∧
  ∀ a b : ℕ, a ≤ b → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
    XDPKind.dist (V := HalfPlane ζ) X u v = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
end R6
set_option pp.explicit true in
#print R6.IsInfGeodesic'
-- original text with the instance in scope:
namespace R6
def IsInfGeodesicOrig (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
    X.dist (u : HalfPlane ζ) (v : HalfPlane ζ) = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
end R6
set_option pp.explicit true in
#print R6.IsInfGeodesicOrig
