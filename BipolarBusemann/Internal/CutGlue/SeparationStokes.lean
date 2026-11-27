module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# A potential and a discrete Stokes lemma for acyclic maps (packet CG2, part 1)

For an acyclic finite directed map `M` there is an integer potential `h` on the vertices that
strictly increases along every present oriented edge (`exists_potential`).  With the dart difference
`pdiff h y = h (head y) - h (tail y)` we prove a discrete Stokes lemma
(`stokes_tail`): for every integer function `A` on darts that is invariant under the face
permutation, `∑_{y forward} pdiff h y * (A y - A (edgeInv y)) = 0`.  It replaces the sector
analysis of the DLQG1 path-cut separation: the sign of the colouring on a path and the
connectedness of the sides (`LConn`) are both consequences of it.

We also record the telescoping sums of `pdiff` along a chain of darts, and the closure lemma
for sets of darts stable under the face permutation and the edge involution on a connected map.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open scoped Classical

variable {N : ℕ} (M : DirectedMapWithMissing (Fin N))

/-- Reachability along present oriented edges of the quotient has an integer potential. -/
theorem exists_potential (hA : M.IsAcyclic) :
    ∃ h : MapVertex M → ℤ, ∀ v w, M.directedStep v w → h v < h w := by
  classical
  refine ⟨fun v => ((Set.ncard {w : MapVertex M | Relation.TransGen M.directedStep w v} : ℕ) : ℤ),
    fun v w hvw => ?_⟩
  have hsub : {u : MapVertex M | Relation.TransGen M.directedStep u v} ⊂
      {u : MapVertex M | Relation.TransGen M.directedStep u w} := by
    refine ⟨fun u hu => hu.tail hvw, fun hsup => ?_⟩
    have : v ∈ {u : MapVertex M | Relation.TransGen M.directedStep u v} :=
      hsup (Relation.TransGen.single hvw)
    exact hA v this
  have := Set.ncard_lt_ncard hsub (Set.toFinite _)
  show ((_ : ℕ) : ℤ) < ((_ : ℕ) : ℤ)
  exact_mod_cast this

/-- The difference of a vertex function along a dart (head minus tail). -/
def pdiff {A : Type*} [AddCommGroup A] (h : MapVertex M → A) (y : Fin N) : A :=
  h (dartHeadVertex M y) - h (dartTailVertex M y)

variable {M}

theorem pdiff_edgeInv {A : Type*} [AddCommGroup A] (h : MapVertex M → A) (y : Fin N) :
    pdiff M h (M.edgeInv y) = - pdiff M h y := by
  unfold pdiff
  rw [FaceShape.head_edgeInv]
  have : dartTailVertex M (M.edgeInv y) = dartHeadVertex M y := rfl
  rw [this]; abel

theorem pdiff_faceSucc_tail {A : Type*} [AddCommGroup A] (h : MapVertex M → A) (y : Fin N) :
    h (dartTailVertex M (M.toCombinatorialMap.faceSucc y)) = h (dartHeadVertex M y) := by
  rw [FaceShape.vtx_phi]

theorem pdiff_pos {h : MapVertex M → ℤ} (hpot : ∀ v w, M.directedStep v w → h v < h w)
    (hm : ∀ d, ¬ M.missing d) {y : Fin N} (hy : M.tail y) : 0 < pdiff M h y := by
  have := hpot _ _ (FaceShape.step_of_tail hm hy)
  unfold pdiff; omega

theorem pdiff_neg {h : MapVertex M → ℤ} (hpot : ∀ v w, M.directedStep v w → h v < h w)
    (hm : ∀ d, ¬ M.missing d) {y : Fin N} (hy : ¬ M.tail y) : pdiff M h y < 0 := by
  have h1 : M.tail (M.edgeInv y) := by
    have := FaceShape.tail_edgeInv hm y
    tauto
  have := pdiff_pos hpot hm h1
  rw [pdiff_edgeInv] at this
  omega

/-- Discrete Stokes lemma: for a face-invariant integer function `A` on darts, the potential
differences weighted by the jump of `A` across forward darts sum to zero. -/
theorem stokes_tail (hm : ∀ d, ¬ M.missing d) (h : MapVertex M → ℤ) (A : Fin N → ℤ)
    (hA : ∀ y, A (M.toCombinatorialMap.faceSucc y) = A y) :
    ∑ z : Fin N, (if M.tail z then pdiff M h z * (A z - A (M.edgeInv z)) else 0) = 0 := by
  classical
  set φ := M.toCombinatorialMap.faceSucc with hφ
  -- first step: `∑ pdiff y * A y = 0`
  have h1 : ∑ y : Fin N, pdiff M h y * A y = 0 := by
    have e1 : ∑ y : Fin N, h (dartHeadVertex M y) * A y =
        ∑ y : Fin N, h (dartTailVertex M y) * A y := by
      calc ∑ y : Fin N, h (dartHeadVertex M y) * A y
          = ∑ y : Fin N, h (dartTailVertex M (φ y)) * A (φ y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [pdiff_faceSucc_tail h, hA]
        _ = ∑ y : Fin N, h (dartTailVertex M y) * A y :=
            Equiv.sum_comp φ (fun y => h (dartTailVertex M y) * A y)
    calc ∑ y : Fin N, pdiff M h y * A y
        = ∑ y : Fin N, h (dartHeadVertex M y) * A y -
            ∑ y : Fin N, h (dartTailVertex M y) * A y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold pdiff; ring
      _ = 0 := by rw [e1]; ring
  -- second step: `∑ pdiff y * A (α y) = 0`
  have h2 : ∑ y : Fin N, pdiff M h y * A (M.edgeInv y) = 0 := by
    have : ∑ y : Fin N, pdiff M h y * A (M.edgeInv y) =
        ∑ y : Fin N, pdiff M h (M.edgeInv y) * A (M.edgeInv (M.edgeInv y)) :=
      (Equiv.sum_comp M.toCombinatorialMap.edgeInv
        (fun y => pdiff M h y * A (M.edgeInv y))).symm
    rw [this]
    have : ∑ y : Fin N, pdiff M h (M.edgeInv y) * A (M.edgeInv (M.edgeInv y)) =
        - ∑ y : Fin N, pdiff M h y * A y := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pdiff_edgeInv, M.edgeInv_invol]; ring
    rw [this, h1]; simp
  have h3 : ∑ y : Fin N, pdiff M h y * (A y - A (M.edgeInv y)) = 0 := by
    have : ∑ y : Fin N, pdiff M h y * (A y - A (M.edgeInv y)) =
        ∑ y : Fin N, pdiff M h y * A y - ∑ y : Fin N, pdiff M h y * A (M.edgeInv y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, h1, h2]; simp
  -- split the sum into forward darts and their reverses
  set f : Fin N → ℤ := fun y => pdiff M h y * (A y - A (M.edgeInv y)) with hf
  have hfα : ∀ y, f (M.edgeInv y) = f y := by
    intro y
    simp only [hf, pdiff_edgeInv, M.edgeInv_invol]; ring
  have hnt : ∑ y : Fin N, (if M.tail y then (0 : ℤ) else f y) =
      ∑ z : Fin N, (if M.tail z then f (M.edgeInv z) else 0) := by
    calc ∑ y : Fin N, (if M.tail y then (0 : ℤ) else f y)
        = ∑ y : Fin N, (if M.tail (M.edgeInv y) then (0 : ℤ) else f (M.edgeInv y)) :=
          (Equiv.sum_comp M.toCombinatorialMap.edgeInv
            (fun y => if M.tail y then (0 : ℤ) else f y)).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have := FaceShape.tail_edgeInv hm z
          by_cases hz : M.tail z
          · have hn : ¬ M.tail (M.edgeInv z) := by tauto
            simp [hz, hn, hfα]
          · have : M.tail (M.edgeInv z) := by
              by_contra hc; exact hz (by
                have := FaceShape.tail_edgeInv hm (M.edgeInv z)
                rw [M.edgeInv_invol] at this
                tauto)
            simp [hz, this]
  have hsplit : ∑ y : Fin N, f y =
      ∑ z : Fin N, (if M.tail z then f z else 0) +
        ∑ z : Fin N, (if M.tail z then f z else 0) := by
    have e1 : ∑ y : Fin N, f y = ∑ y : Fin N, (if M.tail y then f y else 0) +
        ∑ y : Fin N, (if M.tail y then (0 : ℤ) else f y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : M.tail y <;> simp [hy]
    rw [e1, hnt]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : M.tail z <;> simp [hz, hfα]
  have hmain : ∑ z : Fin N, (if M.tail z then f z else 0) = 0 := by
    have := h3
    rw [show ∑ y : Fin N, pdiff M h y * (A y - A (M.edgeInv y)) = ∑ y : Fin N, f y from rfl,
      hsplit] at this
    omega
  simpa [hf] using hmain

end CutGlue

end BipolarBusemann

end
