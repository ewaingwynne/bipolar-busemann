module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Census
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Frozen.Maps.weightRep
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Weights_c

/-!
# The weight of a class represented by a stage, and the product formula (packet K8)

* `Cor26.faceCount_diso`: `faceCount` is invariant under `DIso` (the same transport as in the proof that
  `weight` is well defined);
* `Cor26.weightRep_eq_of_kiso`: if `KIso (runSteps w) M.1` (`M` a representative of `M_{n,ℓ,r}`), then
  `weightRep ω M = ∏_{face steps (-x,y) of w} ω_{y+1, x+1}`.  This is the face census I10 with the
  convention `faceType = (|left|, |right|) = (y + 1, x + 1)`;
* `Cor26.prod_nuMass`: `∏_j ν{w_j} = c^{|w|} ∏_{face steps} ω_{y+1,x+1}` (in `ℝ≥0∞`).
-/

open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace Cor26

theorem faceCount_diso {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)}
    {M' : DirectedMapWithMissing (Fin N')} (hM : ∀ d, ¬ M.missing d) (hM' : ∀ d, ¬ M'.missing d)
    (h : DIso M M') (a b : ℕ) : faceCount M hM a b = faceCount M' hM' a b := by
  have hc : ∀ x, h.e (M.toCombinatorialMap.faceSucc x) = M'.toCombinatorialMap.faceSucc (h.e x) := by
    intro x
    simp only [CombinatorialMap.faceSucc, Equiv.Perm.mul_apply]
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
    simp [h.edgeInv]
  have key : ∀ x y : Fin N, M.toCombinatorialMap.faceSucc.SameCycle x y ↔
      M'.toCombinatorialMap.faceSucc.SameCycle (h.e x) (h.e y) := by
    have hg : M'.toCombinatorialMap.faceSucc = h.e.permCongrHom M.toCombinatorialMap.faceSucc := by
      ext z
      have := hc (h.e.symm z)
      simp only [Equiv.apply_symm_apply] at this
      simp [Equiv.permCongrHom, this]
    intro x y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [hg, ← map_zpow]
      simp [Equiv.permCongrHom]
    · rintro ⟨i, hi⟩
      refine ⟨i, h.e.injective ?_⟩
      rw [← hi, hg, ← map_zpow]
      simp [Equiv.permCongrHom]
  have hty : ∀ d, faceType M hM d = faceType M' hM' (h.e d) := by
    intro d
    unfold faceType
    congr 1
    · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
      rw [key, h.tail]
    · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
      rw [key, h.tail]
  unfold faceCount
  let eq : CombinatorialMap.FaceQuotient M.toCombinatorialMap ≃
      CombinatorialMap.FaceQuotient M'.toCombinatorialMap :=
    Quotient.congr h.e fun x y => key x y
  refine Nat.card_congr (eq.subtypeEquiv fun q => ?_)
  induction q using Quotient.inductionOn with
  | _ d0 =>
    constructor
    · rintro ⟨d, hd, ho, ht⟩
      refine ⟨h.e d, ?_, fun ho' => ho ((h.outer d).2 ho'), by rw [← hty d]; exact ht⟩
      have hd' : Quotient.mk _ d = Quotient.mk _ d0 := hd
      have := Quotient.exact hd'
      exact Quotient.sound ((key d d0).1 this)
    · rintro ⟨d', hd', ho', ht'⟩
      refine ⟨h.e.symm d', ?_, fun ho => ho' (by simpa using (h.outer (h.e.symm d')).1 ho), ?_⟩
      · have := Quotient.exact hd'
        refine Quotient.sound ((key _ _).2 ?_)
        rw [Equiv.apply_symm_apply]
        exact this
      · rw [hty]; simpa using ht'

open KState in
theorem weightRep_eq_of_kiso (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} (w : List Step) (M : Rep n ℓ r)
    (K : KIso (runSteps w) M.1) :
    weightRep ω M = ((facePairs w).map fun p => ω p.1 p.2).prod := by
  have hg := good_runSteps w
  have D := Thm25.kisoDiso hg K (kiso (runSteps w) hg)
  have hM' : ∀ d, ¬ (kmap (runSteps w) hg).missing d := fun d hd =>
    M.2.1.noMissing (D.e.symm d) ((D.missing _).mpr (by simpa using hd))
  have hcount : ∀ a b, faceCount M.1 M.2.1.noMissing a b = ((facePairs w).map pairNat).count (a, b) := by
    intro a b
    rw [faceCount_diso M.2.1.noMissing hM' D, faceCount_kmap hg hM', faceTypes_runSteps]
  unfold weightRep
  have h1 : ∀ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2 = (facePairs w).count p := by
    intro p
    rw [hcount, show ((p.1 : ℕ), (p.2 : ℕ)) = pairNat p from rfl,
      List.count_map_of_injective _ _ pairNat_injective]
  simp_rw [h1]
  classical
  rw [finprod_eq_prod_of_mulSupport_subset (s := (facePairs w).toFinset)]
  · exact (Finset.prod_list_map_count (facePairs w) (fun p => ω p.1 p.2)).symm
  · intro p hp
    simp only [Function.mem_mulSupport] at hp
    simp only [List.mem_toFinset, Finset.mem_coe]
    by_contra hnot
    exact hp (by rw [List.count_eq_zero_of_not_mem hnot, pow_zero])

theorem prod_nuMass (W : Weights) (w : List Step) :
    (w.map W.nuMass).prod =
      W.c ^ w.length * (((facePairs w).map fun p => (W.ω p.1 p.2 : ℝ≥0∞)).prod) := by
  induction w with
  | nil => simp [facePairs]
  | cons t w ih =>
    cases t with
    | east =>
      simp only [List.map_cons, List.prod_cons, facePairs, List.length_cons, ih, Weights.nuMass]
      ring
    | face x y =>
      simp only [List.map_cons, List.prod_cons, facePairs, List.length_cons, ih, Weights.nuMass]
      ring

end Cor26

end BipolarBusemann

end
