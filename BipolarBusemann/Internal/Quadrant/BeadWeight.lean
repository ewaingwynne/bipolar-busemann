/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Walk.Weights_nu
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# Lemma 3.14, the face weights (packet G8, step S314.5)

For the walk `w` of a bead `M` (`KIso (runSteps w) M.1`, `|w| = n - 1`) followed by the closing east step,
the free-walk weight is `ν(east)^(n - ∑ f) ∏ ν(face (b-1) (a-1))^{f_{a,b}}`, the right-hand side of the
frozen `lemma_3_14` (`paper.txt:L1932-1938`, (3.14)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Cor26 BipolarBusemann.Internal.Walk

theorem facePairs_length_le (w : List Step) : (facePairs w).length ≤ w.length := by
  induction w with
  | nil => simp [facePairs]
  | cons t w ih => cases t <;> simp [facePairs] <;> omega

open KState in
theorem faceCount_eq_count_of_kiso {n ℓ r : ℕ} (w : List Step) (M : Rep n ℓ r)
    (K : KIso (runSteps w) M.1) (p : ℕ+ × ℕ+) :
    faceCount M.1 M.2.1.noMissing p.1 p.2 = (facePairs w).count p := by
  have hg := good_runSteps w
  have D := Thm25.kisoDiso hg K (kiso (runSteps w) hg)
  have hM' : ∀ d, ¬ (kmap (runSteps w) hg).missing d := fun d hd =>
    M.2.1.noMissing (D.e.symm d) ((D.missing _).mpr (by simpa using hd))
  rw [faceCount_diso M.2.1.noMissing hM' D, faceCount_kmap hg hM', faceTypes_runSteps,
    show ((p.1 : ℕ), (p.2 : ℕ)) = pairNat p from rfl,
    List.count_map_of_injective _ _ pairNat_injective]

theorem nu_east_eq (W : Weights) : W.nu {Step.east} = W.c := by
  rw [nu_singleton]; rfl

theorem nu_facePair_eq (W : Weights) (p : ℕ+ × ℕ+) :
    W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} = W.c * (W.ω p.1 p.2 : ℝ≥0∞) := by
  rw [nu_singleton]
  exact nuMass_facePair W p

/-- The face weights of a bead given by its cone walk `w` (`KIso (runSteps w) M.1`, `|w| + 1 = n`):
`∏ ν(w ++ [east]) = ν(east)^(n - #F) ∏ ν(face (b-1) (a-1))^{f_{a,b}}`. -/
theorem prod_nu_cone_append_east (W : Weights) {n ℓ r : ℕ} (w : List Step) (hw : w.length + 1 = n)
    (M : Rep n ℓ r) (K : KIso (runSteps w) M.1) :
    ((w ++ [Step.east]).map fun s => W.nu {s}).prod =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^
          faceCount M.1 M.2.1.noMissing p.1 p.2 := by
  classical
  have hcnt := faceCount_eq_count_of_kiso w M K
  simp_rw [hcnt, nu_facePair_eq, nu_east_eq]
  have hsupp : ∀ f : ℕ+ × ℕ+ → ℝ≥0∞, ∀ g : ℕ+ × ℕ+ → ℕ, (∀ p, p ∉ (facePairs w).toFinset → g p = 0) →
      ∏ᶠ p, f p ^ g p = ∏ p ∈ (facePairs w).toFinset, f p ^ g p := by
    intro f g hg
    refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
    by_contra hn
    exact hp (by simp [hg p (by simpa using hn)])
  have hz : ∀ p, p ∉ (facePairs w).toFinset → (facePairs w).count p = 0 := fun p hp =>
    List.count_eq_zero_of_not_mem (by simpa using hp)
  have hF : ∑ᶠ p : ℕ+ × ℕ+, (facePairs w).count p = (facePairs w).length := by
    rw [finsum_eq_sum_of_support_subset (s := (facePairs w).toFinset)]
    · exact List.sum_toFinset_count_eq_length _
    · intro p hp
      by_contra hn
      exact hp (hz p (by simpa using hn))
  rw [hF, hsupp _ _ hz]
  have hle := facePairs_length_le w
  have hprod := prod_nuMass W w
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [List.map_congr_left (fun s _ => nu_singleton W s), hprod, nu_east_eq]
  have hlist : ((facePairs w).map fun p => (W.ω p.1 p.2 : ℝ≥0∞)).prod =
      ∏ p ∈ (facePairs w).toFinset, (W.ω p.1 p.2 : ℝ≥0∞) ^ (facePairs w).count p :=
    (Finset.prod_list_map_count (facePairs w) (fun p => (W.ω p.1 p.2 : ℝ≥0∞))).symm ▸ rfl
  rw [hlist]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, List.sum_toFinset_count_eq_length]
  have : n - (facePairs w).length + (facePairs w).length = w.length + 1 := by omega
  calc (W.c ^ w.length * ∏ p ∈ (facePairs w).toFinset, (W.ω p.1 p.2 : ℝ≥0∞) ^ (facePairs w).count p) * W.c
      = W.c ^ (w.length + 1) * ∏ p ∈ (facePairs w).toFinset, (W.ω p.1 p.2 : ℝ≥0∞) ^ (facePairs w).count p := by
        ring
    _ = _ := by rw [← this, pow_add]; ring

/-- A bipolar map has a present forward dart on the external face at its source. -/
theorem leftLen_pos {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (h : IsBipolar M) : 1 ≤ leftLen M := by
  obtain ⟨v, hv, -⟩ := h.exists_source
  obtain ⟨d, hd, hdv⟩ := h.source_outer v hv
  have ht : M.tail d := by
    by_contra hn
    have h1 : M.tail (M.edgeInv d) := by
      have := M.tail_iff (M.edgeInv d) (h.noMissing _)
      rw [M.edgeInv_invol] at this
      exact this.2 hn
    refine hv ⟨dartTailVertex M (M.edgeInv d), M.edgeInv d, h.noMissing _, h1, rfl, ?_⟩
    rw [M.edgeInv_invol]
    exact hdv
  unfold leftLen
  exact Nat.card_pos_iff.2 ⟨⟨⟨d, hd, h.noMissing d, ht⟩⟩, inferInstance⟩

theorem rightLen_pos {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (h : IsBipolar M) : 1 ≤ rightLen M := by
  obtain ⟨v, hv, -⟩ := h.exists_sink
  obtain ⟨d, hd, hdv⟩ := h.sink_outer v hv
  have ht : ¬ M.tail d := by
    intro hn
    exact hv ⟨dartTailVertex M (M.edgeInv d), d, h.noMissing _, hn, hdv, rfl⟩
  unfold rightLen
  exact Nat.card_pos_iff.2 ⟨⟨⟨d, hd, h.noMissing d, ht⟩⟩, inferInstance⟩

theorem one_le_left_right {n ℓ r : ℕ} (M : Rep n ℓ r) : 1 ≤ ℓ ∧ 1 ≤ r := by
  have h := M.2.1
  have e1 := M.2.2.1
  have e2 := M.2.2.2
  exact ⟨e1 ▸ leftLen_pos h, e2 ▸ rightLen_pos h⟩

/-- The cone walk of the class of a representative `M` and its weight: for every `M : Rep n ℓ r`,
the cone walk `w` of the class `⟦M⟧` (Theorem 2.5) satisfies
`∏ ν(w ++ [east]) = ν(east)^(n - #F) ∏ ν(face (b-1) (a-1))^{f_{a,b}(M)}`. -/
theorem exists_cone_walk_weight (W : Weights) {n ℓ r : ℕ} (M : Rep n ℓ r) :
    ∃ w : ConeWalk n ℓ r, w.1.length + 1 = n ∧ KReps (runSteps w.1) (Quotient.mk (isoSetoid n ℓ r) M) ∧
      ((w.1 ++ [Step.east]).map fun s => W.nu {s}).prod =
        W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
          ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^
            faceCount M.1 M.2.1.noMissing p.1 p.2 := by
  obtain ⟨hℓ, hr⟩ := one_le_left_right M
  let c : Mnlr n ℓ r := Quotient.mk (isoSetoid n ℓ r) M
  obtain ⟨M', hM', ⟨K⟩⟩ := Cor26.kreps_coneEquiv hℓ hr ((Cor26.coneEquiv hℓ hr).symm c)
  rw [Equiv.apply_symm_apply] at hM'
  refine ⟨(Cor26.coneEquiv hℓ hr).symm c, by have := ((Cor26.coneEquiv hℓ hr).symm c).2.1; omega,
    ⟨M', hM', ⟨K⟩⟩, ?_⟩
  have hiso : DIso M'.1 M.1 := (Quotient.exact hM').some
  rw [prod_nu_cone_append_east W _ (by have := ((Cor26.coneEquiv hℓ hr).symm c).2.1; omega) M' K]
  have hcnt : ∀ a b, faceCount M'.1 M'.2.1.noMissing a b = faceCount M.1 M.2.1.noMissing a b :=
    fun a b => Cor26.faceCount_diso _ _ hiso a b
  simp_rw [hcnt]

end BipolarBusemann.Internal.Quadrant

end
