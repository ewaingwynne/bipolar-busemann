module

public import BipolarBusemann.Internal.CutGlue.SeparationColouring

/-!
# The arc closures `Lset`, `Rset` of a source-sink path: cover and disjointness (packet CG2)

`Lset M P` (resp. `Rset M P`) is the closure of `ulDarts ∪ P` (resp. `lrDarts ∪ α P`) under the face
permutation on internal darts, the face permutation inside the outer arc, and the edge involution
off the seam `P ∪ α P`.  This is the arc closure of the DLQG1 path cut
(`pathCutLeftDarts`/`pathCutRightDarts`, Apache-2.0), on the general-face carrier.

* `lset_rset_cover`: every dart lies in `Lset` or `Rset` (connectedness of the map);
* `lset_inter_rset`: the two closures are disjoint (colouring);
* `lset_rset_disjoint`: in particular they are disjoint off the seam.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N : ℕ} {M : DirectedMapWithMissing (Fin N)}

/-- One step of the left closure. -/
def LStep (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (d e : Fin N) : Prop :=
  (e = M.toCombinatorialMap.faceSucc d ∧
      (¬ M.IsOuter d ∨ (d ∈ M.ulDarts ∧ e ∈ M.ulDarts))) ∨
    (e = M.edgeInv d ∧ ¬ (d ∈ P ∨ M.edgeInv d ∈ P))

/-- One step of the right closure. -/
def RStep (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) (d e : Fin N) : Prop :=
  (e = M.toCombinatorialMap.faceSucc d ∧
      (¬ M.IsOuter d ∨ (d ∈ M.lrDarts ∧ e ∈ M.lrDarts))) ∨
    (e = M.edgeInv d ∧ ¬ (d ∈ P ∨ M.edgeInv d ∈ P))

/-- The left arc closure of `ulDarts ∪ P`. -/
def Lset (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Set (Fin N) :=
  {d | ∃ a, (a ∈ M.ulDarts ∨ a ∈ P) ∧ Relation.ReflTransGen (LStep M P) a d}

/-- The right arc closure of `lrDarts ∪ α P`. -/
def Rset (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Set (Fin N) :=
  {d | ∃ a, (a ∈ M.lrDarts ∨ ∃ p ∈ P, a = M.edgeInv p) ∧
    Relation.ReflTransGen (RStep M P) a d}

/-- The properties of the colouring of `side_coloring`. -/
def IsSideColouring (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N))
    (side : Fin N → Bool) : Prop :=
  (∀ d, d ∈ M.ulDarts ∨ d ∈ P → side d = true) ∧
  (∀ d, d ∈ M.lrDarts ∨ M.edgeInv d ∈ P → side d = false) ∧
  (∀ d, ¬ M.IsOuter d → side (M.toCombinatorialMap.faceSucc d) = side d) ∧
  (∀ d, ¬ (d ∈ P ∨ M.edgeInv d ∈ P) → side (M.edgeInv d) = side d)

theorem exists_sideColouring (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    ∃ side, IsSideColouring M P side := side_coloring hB hP

theorem outer_mem_arcs (hm : ∀ d, ¬ M.missing d) {d : Fin N} (hd : M.IsOuter d) :
    d ∈ M.ulDarts ∨ d ∈ M.lrDarts := by
  by_cases h : M.tail d
  · exact Or.inl ⟨hm d, h, hd⟩
  · exact Or.inr ⟨hm d, h, hd⟩

theorem lset_subset {P : List (Fin N)} {side : Fin N → Bool} (h : IsSideColouring M P side)
    {d : Fin N} (hd : d ∈ Lset M P) : side d = true := by
  obtain ⟨a, ha, hr⟩ := hd
  induction hr with
  | refl => exact h.1 a ha
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨rfl, hin | ⟨_, hn⟩⟩ | ⟨rfl, hseam⟩
    · exact (h.2.2.1 b hin).trans ih
    · exact h.1 _ (Or.inl hn)
    · exact (h.2.2.2 b hseam).trans ih

theorem rset_subset {P : List (Fin N)} {side : Fin N → Bool} (h : IsSideColouring M P side)
    {d : Fin N} (hd : d ∈ Rset M P) : side d = false := by
  obtain ⟨a, ha, hr⟩ := hd
  induction hr with
  | refl =>
    rcases ha with ha | ⟨p, hp, rfl⟩
    · exact h.2.1 a (Or.inl ha)
    · exact h.2.1 _ (Or.inr (by rw [M.edgeInv_invol]; exact hp))
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨rfl, hin | ⟨_, hn⟩⟩ | ⟨rfl, hseam⟩
    · exact (h.2.2.1 b hin).trans ih
    · exact h.2.1 _ (Or.inl hn)
    · exact (h.2.2.2 b hseam).trans ih

/-- The two arc closures are disjoint. -/
theorem lset_inter_rset (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    Disjoint (Lset M P) (Rset M P) := by
  obtain ⟨side, h⟩ := exists_sideColouring hB hP
  refine Set.disjoint_left.mpr fun d hl hr => ?_
  have := lset_subset h hl
  rw [rset_subset h hr] at this
  exact absurd this (by decide)

/-- Off the seam the two closures are disjoint (this is the form used by DLQG1). -/
theorem lset_rset_disjoint (hB : IsBipolar M) {P : List (Fin N)} (hP : IsSSPath M P) :
    Disjoint (Lset M P \ {d | d ∈ P ∨ M.edgeInv d ∈ P})
      (Rset M P \ {d | d ∈ P ∨ M.edgeInv d ∈ P}) :=
  (lset_inter_rset hB hP).mono Set.sdiff_subset Set.sdiff_subset

/-- A set of darts closed under `φ` and `α` on a connected map that is nonempty is everything. -/
theorem eq_all_of_closed (hconn : M.toCombinatorialMap.IsConnected) (X : Fin N → Prop)
    (hφ : ∀ x, X x → X (M.toCombinatorialMap.faceSucc x)) (hα : ∀ x, X x → X (M.edgeInv x))
    {x0 : Fin N} (h0 : X x0) : ∀ e, X e := by
  have hinv : ∀ z, X z → X (M.rot⁻¹ z) := by
    intro z hz
    have := hφ _ (hα _ hz)
    simpa [CombinatorialMap.faceSucc, M.edgeInv_invol] using this
  have hpow : ∀ (k : ℕ) z, X z → X (((M.rot⁻¹) ^ k) z) := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih => intro z hz; rw [pow_succ']; exact hinv _ (ih z hz)
  have hrot : ∀ z, X z → X (M.rot z) := by
    intro z hz
    have hs : (M.rot⁻¹).SameCycle z (M.rot z) :=
      Equiv.Perm.sameCycle_inv.mpr ((Equiv.Perm.SameCycle.refl _ _).apply_right)
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk]; exact hpow k z hz
  intro e
  induction hconn x0 e with
  | refl => exact h0
  | @tail b c _ hstep ih =>
    rcases hstep with rfl | rfl | rfl | rfl
    · exact hrot _ ih
    · exact hinv _ ih
    · exact hα _ ih
    · have : M.edgeInv.symm b = M.edgeInv b := by
        apply M.edgeInv.injective; simp [M.edgeInv_invol]
      rw [this]; exact hα _ ih

/-- Every dart is in `Lset` or `Rset`. -/
theorem lset_rset_cover (hB : IsBipolar M) {P : List (Fin N)} (_hP : IsSSPath M P) (d : Fin N) :
    d ∈ Lset M P ∨ d ∈ Rset M P := by
  have hm := hB.noMissing
  have seedL : ∀ x, x ∈ M.ulDarts ∨ x ∈ P → x ∈ Lset M P :=
    fun x hx => ⟨x, hx, Relation.ReflTransGen.refl⟩
  have seedR : ∀ x, x ∈ M.lrDarts → x ∈ Rset M P :=
    fun x hx => ⟨x, Or.inl hx, Relation.ReflTransGen.refl⟩
  have seedR' : ∀ p ∈ P, M.edgeInv p ∈ Rset M P :=
    fun p hp => ⟨M.edgeInv p, Or.inr ⟨p, hp, rfl⟩, Relation.ReflTransGen.refl⟩
  have hφ : ∀ x, (x ∈ Lset M P ∨ x ∈ Rset M P) →
      M.toCombinatorialMap.faceSucc x ∈ Lset M P ∨ M.toCombinatorialMap.faceSucc x ∈ Rset M P := by
    intro x hx
    by_cases ho : M.IsOuter x
    · have : M.IsOuter (M.toCombinatorialMap.faceSucc x) := (outer_faceSucc_iff x).mpr ho
      rcases outer_mem_arcs hm this with h | h
      · exact Or.inl (seedL _ (Or.inl h))
      · exact Or.inr (seedR _ h)
    · rcases hx with ⟨a, ha, hr⟩ | ⟨a, ha, hr⟩
      · exact Or.inl ⟨a, ha, hr.tail (Or.inl ⟨rfl, Or.inl ho⟩)⟩
      · exact Or.inr ⟨a, ha, hr.tail (Or.inl ⟨rfl, Or.inl ho⟩)⟩
  have hα : ∀ x, (x ∈ Lset M P ∨ x ∈ Rset M P) →
      M.edgeInv x ∈ Lset M P ∨ M.edgeInv x ∈ Rset M P := by
    intro x hx
    by_cases hs : x ∈ P ∨ M.edgeInv x ∈ P
    · rcases hs with hs | hs
      · exact Or.inr (seedR' x hs)
      · exact Or.inl (seedL _ (Or.inr hs))
    · rcases hx with ⟨a, ha, hr⟩ | ⟨a, ha, hr⟩
      · exact Or.inl ⟨a, ha, hr.tail (Or.inr ⟨rfl, hs⟩)⟩
      · exact Or.inr ⟨a, ha, hr.tail (Or.inr ⟨rfl, hs⟩)⟩
  have h0 : M.outer ∈ Lset M P ∨ M.outer ∈ Rset M P := by
    have ho : M.IsOuter M.outer := Equiv.Perm.SameCycle.refl _ _
    rcases outer_mem_arcs hm ho with h | h
    · exact Or.inl (seedL _ (Or.inl h))
    · exact Or.inr (seedR _ h)
  exact eq_all_of_closed hB.planar.1 (fun x => x ∈ Lset M P ∨ x ∈ Rset M P) hφ hα h0 d

end CutGlue

end BipolarBusemann

end
