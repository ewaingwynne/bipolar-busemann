/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideVert
public import BipolarBusemann.Internal.Quadrant.RegenAdd
public import BipolarBusemann.Internal.LocalLimit.ExhaustRun

/-!
# Prop 3.7, local finiteness of the quadrant map (packet G6b; G2)

For a cut stage `m` of a good sample path put `cutInt ζ m v` for "`v` is a vertex of the bead
`M̂_{0,m}` other than its sink (the cut vertex `λ̂_{m+1}^-`)".  We prove:

* `edge_of_cutInt`: an active edge with an end `v` satisfying `cutInt ζ m v` is an old edge
  (`e < m + 1`) and both its ends lie in the bead;
* `lt_cutInt`: a vertex of the bead of a cut stage `m` satisfies `cutInt ζ m'` for every later cut
  stage `m' ≥ m + 1`;
* `GBall ζ r`: the vertices at graph distance `≤ r` from the source of the quadrant map;
* `gball_cutInt`: for every radius `r` the ball `GBall ζ r` lies in `cutInt ζ m'` for all large cut
  stages `m'` (so every vertex of the ball has finitely many edges, all of them old).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

variable {ζ : ℕ → Step}

/-- `v` is a vertex of the bead of the cut stage `m` other than the cut vertex. -/
def cutInt (ζ : ℕ → Step) (m v : ℕ) : Prop :=
  v < (stageN ζ m).nv ∧ v ≠ endId ζ (m + 1) false

/-- An active edge with an end at a non-sink vertex of the bead is an old edge of the bead. -/
theorem edge_of_cutInt (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {e a b : ℕ}
    (he : IsActiveEdge ζ e) (ha : edgeEnd ζ e false = some a) (hb : edgeEnd ζ e true = some b)
    (h : cutInt ζ m a ∨ cutInt ζ m b) :
    a < (stageN ζ m).nv ∧ b < (stageN ζ m).nv ∧ e < m + 1 := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hg.1 hc.1
  have hboth : a < (stageN ζ m).nv ∧ b < (stageN ζ m).nv := by
    rcases h with ⟨hal, hac⟩ | ⟨hbl, hbc⟩
    · refine ⟨hal, ?_⟩
      by_contra hb'
      exact hac (edge_split hg.1 hUR hz hc.2 he ha hb hal (not_lt.mp hb'))
    · refine ⟨?_, hbl⟩
      exact ancestor_lt hg hc (S := Set.univ)
        (Relation.ReflTransGen.single ⟨e, Set.mem_univ _, he, ha, hb⟩) hbl
  exact ⟨hboth.1, hboth.2, edge_lt_of_ends_lt hg hc he ha hb hboth.1 hboth.2⟩

/-- Every vertex of the bead of a cut stage `m` is a non-sink vertex of the bead of every later cut
stage. -/
theorem lt_cutInt (hg : BeadGood ζ) {m m' : ℕ} (hc : IsCut ζ m) (hc' : IsCut ζ m')
    (hle : m + 1 ≤ m') {v : ℕ} (hv : v < (stageN ζ m).nv) : cutInt ζ m' v := by
  have h1 := nv_le_endId_of_later hg.1 hc.1 hc.2 hc'.1 hle
  obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hg.1 hc'.1
  exact ⟨by omega, by omega⟩

/-- The vertices at graph distance `≤ r` from the source `0` of the quadrant map. -/
def GBall (ζ : ℕ → Step) : ℕ → ℕ → Prop
  | 0, v => v = 0
  | j + 1, v => GBall ζ j v ∨ ∃ u e a b, GBall ζ j u ∧ IsActiveEdge ζ e ∧ edgeEnd ζ e false = some a ∧
      edgeEnd ζ e true = some b ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

/-- **Ball stabilisation at the vertex level.**  For each radius `r` there is a stage `M` such that
the ball `GBall ζ r` of the source consists of non-sink vertices of the bead of every cut stage
`m' ≥ M`. -/
theorem gball_cutInt (hg : BeadGood ζ) (r : ℕ) :
    ∃ M : ℕ, ∀ m', IsCut ζ m' → M ≤ m' → ∀ v, GBall ζ r v → cutInt ζ m' v := by
  induction r with
  | zero =>
    obtain ⟨m0, -, hc0⟩ := exists_cut_ge hg 0
    refine ⟨m0 + 1, fun m' hc' hm' v hv => ?_⟩
    have hv0 : v = 0 := hv
    subst hv0
    obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hg.1 hc0.1
    have h1 := nv_le_endId_of_later hg.1 hc0.1 hc0.2 hc'.1 hm'
    obtain ⟨-, -, -, hcN', -⟩ := lemma_3_8_second hg.1 hc'.1
    exact ⟨by omega, by omega⟩
  | succ r ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m'', hm'', hc''⟩ := exists_cut_ge hg M
    refine ⟨m'' + 1, fun m' hc' hm' v hv => ?_⟩
    rcases hv with hv | ⟨u, e, a, b, hu, he, ha, hb, huv⟩
    · exact lt_cutInt hg hc'' hc' hm' (hM m'' hc'' hm'' v hv).1
    · have hu' := hM m'' hc'' hm'' u hu
      have hedge := edge_of_cutInt hg hc'' he ha hb (by
        rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact Or.inl hu'
        · exact Or.inr hu')
      refine lt_cutInt hg hc'' hc' hm' ?_
      rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hedge.2.1
      · exact hedge.1

end BipolarBusemann.Internal.Quadrant

end
