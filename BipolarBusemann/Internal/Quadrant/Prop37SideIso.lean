/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideDict
public import BipolarBusemann.Internal.Quadrant.Prop37SideUniq
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Internal.CutGlue.PartsIso

/-!
# Prop 3.7, geometry, step 15: the side piece is invariant under isomorphism (packet G5b; S37.6)

For `h : DIso A B`: `bdyDartF`, `ancF`-chains, `bdyVtxF` and `dslF` are transported by `h`
(`dslF_map`, `dslF_iff`), and a restriction of `A` is a restriction of `B` (`isRestriction_of_diso`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue

variable {n n' : ℕ} {A : DirectedMapWithMissing (Fin n)} {B : DirectedMapWithMissing (Fin n')}

theorem bdyDartF_map (h : DIso A B) (side : Bool) {y : Fin n} (hy : bdyDartF side A y) :
    bdyDartF side B (h.e y) := by
  cases side
  · obtain ⟨o, hm, ht, hs⟩ := hy
    refine ⟨(h.outer y).mp o, fun hm' => hm ((h.missing y).mpr hm'), fun ht' => ht ((h.tail y).mpr ht'), ?_⟩
    rw [← vtxEquiv_head]
    exact (CutGlue.isSourceV_iff h _).mpr hs
  · obtain ⟨o, hm, ht, hs⟩ := hy
    refine ⟨(h.outer y).mp o, fun hm' => hm ((h.missing y).mpr hm'), (h.tail y).mp ht, ?_⟩
    rw [← vtxEquiv_tail]
    exact (CutGlue.isSourceV_iff h _).mpr hs

theorem rtg_ancF_map (h : DIso A B) {a b : MapVertex A}
    (hab : Relation.ReflTransGen (ancF A) a b) :
    Relation.ReflTransGen (ancF B) (vtxEquiv h a) (vtxEquiv h b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨d, ht, hm, rfl, rfl⟩ := hstep
    refine ih.tail ⟨h.e d, (h.tail d).mp ht, fun hm' => hm ((h.missing d).mpr hm'), ?_, ?_⟩
    · exact (vtxEquiv_tail h d).symm
    · exact (vtxEquiv_head h d).symm

theorem bdyVtxF_map (h : DIso A B) (side : Bool) (s : ℕ) {u : MapVertex A}
    (hu : bdyVtxF A side s u) : bdyVtxF B side s (vtxEquiv h u) := by
  obtain ⟨y, hy, rfl⟩ := hu
  refine ⟨h.e y, bdyDartF_map h side hy, ?_⟩
  have hφ : ∀ k, h.e ((A.toCombinatorialMap.faceSucc)^[k] y) =
      (B.toCombinatorialMap.faceSucc)^[k] (h.e y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e_faceSucc, ih]
  have hψ : ∀ k, h.e ((A.toCombinatorialMap.faceSucc.symm)^[k] y) =
      (B.toCombinatorialMap.faceSucc.symm)^[k] (h.e y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [Equiv.eq_symm_apply, ← e_faceSucc, Equiv.apply_symm_apply, ih]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vtxEquiv_head, hψ]
  · simp only [↓reduceIte]
    rw [vtxEquiv_tail, hφ]

theorem dslF_map (h : DIso A B) (side : Bool) (s : ℕ) {d : Fin n} (hd : d ∈ dslF A side s) :
    h.e d ∈ dslF B side s := by
  obtain ⟨f, hf, ht, hm, u, hu, h1, h2⟩ := hd
  refine ⟨h.e f, ?_, (h.tail f).mp ht, fun hm' => hm ((h.missing f).mpr hm'), vtxEquiv h u,
    bdyVtxF_map h side s hu, ?_, ?_⟩
  · rcases hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (h.edgeInv d)
  · rw [← vtxEquiv_tail]; exact rtg_ancF_map h h1
  · rw [← vtxEquiv_head]; exact rtg_ancF_map h h2

theorem dslF_iff (h : DIso A B) (side : Bool) (s : ℕ) (d : Fin n) :
    h.e d ∈ dslF B side s ↔ d ∈ dslF A side s := by
  refine ⟨fun hd => ?_, dslF_map h side s⟩
  have := dslF_map (dsymm h) side s hd
  simpa [dsymm] using this

theorem bdyDartF_iff (h : DIso A B) (side : Bool) (y : Fin n) :
    bdyDartF side B (h.e y) ↔ bdyDartF side A y := by
  refine ⟨fun hd => ?_, bdyDartF_map h side⟩
  have := bdyDartF_map (dsymm h) side hd
  simpa [dsymm] using this

/-- A restriction of `A` is a restriction of any isomorphic map `B`. -/
theorem isRestriction_of_diso {Nm : ℕ} {M : DirectedMapWithMissing (Fin Nm)} {ι : Fin Nm ↪ Fin n}
    (h : DIso A B) (hR : IsRestriction A M ι) :
    IsRestriction B M (ι.trans h.e.toEmbedding) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [hR.1, h.edgeInv]
  · intro d
    obtain ⟨k, hk, hrot, hmin⟩ := hR.2.1 d
    refine ⟨k, hk, ?_, ?_⟩
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      have hit : ∀ j x, B.rot^[j] (h.e x) = h.e (A.rot^[j] x) := by
        intro j
        induction j with
        | zero => intro x; rfl
        | succ j ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h.rot, ih]
      rw [hit, hrot]
    · intro j hj hjk hmem
      obtain ⟨w, hw⟩ := hmem
      apply hmin j hj hjk
      have hit : ∀ j x, B.rot^[j] (h.e x) = h.e (A.rot^[j] x) := by
        intro j
        induction j with
        | zero => intro x; rfl
        | succ j ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h.rot, ih]
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hw
      rw [hit] at hw
      exact ⟨w, h.e.injective hw⟩
  · intro d
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [hR.2.2.1, h.missing]
  · intro d
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [hR.2.2.2, h.tail]

end BipolarBusemann.Internal.Quadrant

end
