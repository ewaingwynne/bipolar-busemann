module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BR2QPlane
public import BipolarBusemann.Internal.Section4.ContainPath

/-!
# BR2 at the quiver level (packet BR2+), part 5: containment in the plane quiver

* `subRestrQEmb`: for `E ⊆ E'`, `PlaneSubV ξ E` embeds in the restriction of `PlaneSubV ξ E'` to the arrows with
  time in `E` (`PlaneArrowIn`), and in fact is isomorphic to it.
* `hatReach_outClosed`: for `n : ℕ` such that no edge `λ_s`, `0 ≤ s < n`, starts at `λ_n^-`, the set
  `hatReachSet ξ n` of plane vertices reachable from `λ_n^-` inside `M̂_{n,∞}` is out-closed in
  `PlaneSubV ξ {t | 0 ≤ t}` for the arrows with time in `hatEdges ξ n` (plane form of BG25 Lemma 5.2,
  from `hat_reach_no_past`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The arrows of `PlaneSubV ξ E'` with time in `E`. -/
def PlaneArrowIn (ξ : ℤ → Step) (E' E : Set ℤ) :
    ∀ {a b : PlaneSubV ξ E'}, (a ⟶ b) → Prop := fun e => e.1 ∈ E

/-- The identity `PlaneSubV ξ E → PlaneSubV ξ E'` on vertices. -/
def planeSubOf (ξ : ℤ → Step) {E : Set ℤ} (E' : Set ℤ) (a : PlaneSubV ξ E) : PlaneSubV ξ E' := a

/-- `PlaneSubV ξ E` embeds in the restriction of `PlaneSubV ξ E'` to the arrows with times in `E`. -/
def subRestrQEmb (ξ : ℤ → Step) {E E' : Set ℤ} (hE : E ⊆ E') :
    QEmb (PlaneSubV ξ E) (RestrQ (PlaneSubV ξ E') (PlaneArrowIn ξ E' E)) where
  f a := RestrQ.mk (PlaneArrowIn ξ E' E) (planeSubOf ξ E' a)
  inj := fun a b h => h
  hom a b :=
    { toFun := fun e => Subtype.mk (⟨e.1, hE e.2.1, e.2.2⟩ : planeSubOf ξ E' a ⟶ planeSubOf ξ E' b)
        e.2.1
      invFun := fun e => ⟨e.1.1, e.2, e.1.2.2⟩
      left_inv := fun e => rfl
      right_inv := fun e => rfl }
  surj_inc := fun w _ => ⟨w, rfl⟩

/-- The plane vertices reachable from `λ_n^-` inside `M̂_{n,∞}`. -/
def hatReachSet (ξ : ℤ → Step) (n : ℤ) : Set (PlaneSubV ξ {t | (0 : ℤ) ≤ t}) :=
  {w | ReflTransGen (HatStep ξ n) (Quot.mk (Glue ξ) (n, false)) w}

/-- **Containment in the plane.**  Arrows of `PlaneSubV ξ {t | 0 ≤ t}` leaving `hatReachSet ξ n` are edges of
`M̂_{n,∞}` and end in `hatReachSet ξ n`, provided no edge `λ_s` with `0 ≤ s < n` starts at `λ_n^-`. -/
theorem hatReach_outClosed {ξ : ℤ → Step} {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h : Sub213 ξ n)
    (hmin : ∀ s : ℤ, 0 ≤ s → s < n → (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) (n, false)) :
    OutClosedRestr (PlaneArrowIn ξ {t | (0 : ℤ) ≤ t} (hatEdges ξ n)) (hatReachSet ξ n) := by
  intro a ha b e
  obtain ⟨j, hj0, h1, h2⟩ := e
  have hjn : n ≤ j := by
    by_contra hlt
    push Not at hlt
    have heq := hat_reach_no_past hO hV hA h hlt h1 ha
    exact hmin j hj0 hlt (h1.trans heq)
  have hjE : j ∈ hatEdges ξ n := by
    refine (lemma42_edges hO hV hA n h (t := j)).2 ⟨hjn, ?_⟩
    rw [h1]
    exact hatReach_pStep ha
  exact ⟨hjE, ha.tail ⟨j, hjE, h1, h2⟩⟩

end BipolarBusemann.Internal.Section4

end
