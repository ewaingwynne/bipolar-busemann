module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.IsoFaces
public import BipolarBusemann.Internal.CutGlue.PiecesConn
public import BipolarBusemann.Internal.CutGlue.Relabel
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen

/-!
# `DIso` transport of bipolarity and of the boundary lengths (packet CG6, part 6)

For an isomorphism `h : DIso M M'`:

* `isBipolar_of_diso`: `IsBipolar M → IsBipolar M'`;
* `leftLen_diso`, `rightLen_diso`: the boundary lengths agree;
* `exists_rep_of_bipolar`: a bipolar map `M'` on `Fin N'` is isomorphic to a representative
  `Rep n ℓ r` (the dart count is even, as `edgeInv` has no fixed point).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

theorem mapConn_map (h : DIso M M') {a b : Fin N} (hab : MapConn M a b) :
    MapConn M' (h.e a) (h.e b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hstep with rfl | rfl | rfl | rfl
    · exact Or.inl (h.rot b)
    · exact Or.inr (Or.inl (by rw [Equiv.eq_symm_apply, ← h.rot, Equiv.apply_symm_apply]))
    · exact Or.inr (Or.inr (Or.inl (h.edgeInv b)))
    · exact Or.inr (Or.inr (Or.inr (by
        rw [Equiv.eq_symm_apply]
        change M'.edgeInv (h.e (M.edgeInv.symm b)) = _
        rw [← h.edgeInv]; simp)))

theorem isConnected_of_diso (h : DIso M M') (hc : M.toCombinatorialMap.IsConnected) :
    M'.toCombinatorialMap.IsConnected := by
  intro a b
  have h2 := mapConn_map h (hc (h.e.symm a) (h.e.symm b))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact h2

def edgeEquiv (h : DIso M M') :
    CombinatorialMap.EdgeQuotient M.toCombinatorialMap ≃
      CombinatorialMap.EdgeQuotient M'.toCombinatorialMap :=
  Quotient.congr h.e (fun a b => sameCycle_iff_of_semiconj h.e M.edgeInv M'.edgeInv h.edgeInv a b)

theorem numVertices_diso (h : DIso M M') :
    M.toCombinatorialMap.numVertices = M'.toCombinatorialMap.numVertices := by
  unfold CombinatorialMap.numVertices
  convert Fintype.card_congr (vtxEquiv h)

theorem numEdges_diso (h : DIso M M') :
    M.toCombinatorialMap.numEdges = M'.toCombinatorialMap.numEdges := by
  unfold CombinatorialMap.numEdges
  convert Fintype.card_congr (edgeEquiv h)

theorem numFaces_diso (h : DIso M M') :
    M.toCombinatorialMap.numFaces = M'.toCombinatorialMap.numFaces := by
  unfold CombinatorialMap.numFaces
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (faceEquiv h)

theorem isPlanar_of_diso (h : DIso M M') (hp : M.toCombinatorialMap.IsPlanar) :
    M'.toCombinatorialMap.IsPlanar := by
  refine ⟨isConnected_of_diso h hp.1, ?_⟩
  have := hp.2
  unfold CombinatorialMap.eulerChar at this ⊢
  rw [← numVertices_diso h, ← numEdges_diso h, ← numFaces_diso h]
  exact this

theorem isAcyclic_of_diso (h : DIso M M') (ha : M.IsAcyclic) : M'.IsAcyclic := by
  intro v hv
  have := Relation.TransGen.lift (vtxEquiv (dsymm h)) (fun a b hab =>
    (directedStep_iff (dsymm h) a b).mpr hab) _ _ hv
  exact ha _ this

theorem isBipolar_of_diso (h : DIso M M') (hb : IsBipolar M) : IsBipolar M' := by
  refine ⟨fun d => ?_, isPlanar_of_diso h hb.planar, isAcyclic_of_diso h hb.acyclic, ?_, ?_, ?_, ?_⟩
  · intro hd
    have := (h.missing (h.e.symm d)).mpr (by simpa using hd)
    exact hb.noMissing _ this
  · obtain ⟨v, hv, hu⟩ := hb.exists_source
    refine ⟨vtxEquiv h v, (isSourceV_iff h v).mpr hv, fun w hw => ?_⟩
    have := hu (vtxEquiv (dsymm h) w) ((isSourceV_iff (dsymm h) w).mpr hw)
    rw [← this, vtxEquiv_symm']
  · obtain ⟨v, hv, hu⟩ := hb.exists_sink
    refine ⟨vtxEquiv h v, (isSinkV_iff h v).mpr hv, fun w hw => ?_⟩
    have := hu (vtxEquiv (dsymm h) w) ((isSinkV_iff (dsymm h) w).mpr hw)
    rw [← this, vtxEquiv_symm']
  · intro v hv
    have hv' : IsSourceV M (vtxEquiv (dsymm h) v) := (isSourceV_iff (dsymm h) v).mpr hv
    obtain ⟨d, hd, hdv⟩ := hb.source_outer _ hv'
    refine ⟨h.e d, (h.outer d).mp hd, ?_⟩
    rw [← vtxEquiv_tail, hdv, vtxEquiv_symm']
  · intro v hv
    have hv' : IsSinkV M (vtxEquiv (dsymm h) v) := (isSinkV_iff (dsymm h) v).mpr hv
    obtain ⟨d, hd, hdv⟩ := hb.sink_outer _ hv'
    refine ⟨h.e d, (h.outer d).mp hd, ?_⟩
    rw [← vtxEquiv_tail, hdv, vtxEquiv_symm']

theorem leftLen_diso (h : DIso M M') : leftLen M' = leftLen M := by
  unfold leftLen
  refine Nat.card_congr (h.e.subtypeEquiv fun d => ?_).symm
  rw [← h.outer, ← h.missing, ← h.tail]

theorem rightLen_diso (h : DIso M M') : rightLen M' = rightLen M := by
  unfold rightLen
  refine Nat.card_congr (h.e.subtypeEquiv fun d => ?_).symm
  rw [← h.outer, ← h.missing, ← h.tail]

theorem even_card_of_edgeInv (M : DirectedMapWithMissing (Fin N)) : ∃ n, N = 2 * n := by
  let f : Function.End (Fin N) := ⇑M.edgeInv
  have hf : f ^ 2 ^ 1 = 1 := by
    have : f * f = 1 := funext M.edgeInv_invol
    rw [pow_one, pow_two]; exact this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1) hf
  have hfix : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => M.edgeInv_ne x hx⟩
  rw [hfix, Fintype.card_fin] at h2
  exact ⟨N / 2, by have := (Nat.modEq_zero_iff_dvd.mp h2); omega⟩

/-- A bipolar map is isomorphic to a representative. -/
theorem exists_rep_of_bipolar (hb : IsBipolar M') :
    ∃ (n : ℕ) (R : Rep n (leftLen M') (rightLen M')), Nonempty (DIso R.1 M') := by
  obtain ⟨n, hn⟩ := even_card_of_edgeInv M'
  subst hn
  exact ⟨n, ⟨M', hb, rfl, rfl⟩, ⟨drefl M'⟩⟩

end CutGlue

end BipolarBusemann

end
