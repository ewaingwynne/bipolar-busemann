/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37TailZ

/-!
# Prop 3.7, tail triviality, step 3: measurability and permutation invariance (packet G6; S37.7)

* `measurable_zPsi`: `zPsi X k` is measurable (discrete σ-algebra on words).
* `zPsi_perm`: if `σ` fixes every index `≥ N` and `zMk z k ≥ N`, then `zPsi X k (z ∘ σ) = zPsi X k z`:
  the generating variable of `F_k` is symmetric in the first `m_k` segments.
-/

@[expose] public section

noncomputable section

open scoped Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

section Meas

local instance instMSWords' : MeasurableSpace (List Step) := ⊤

local instance instDiscWords' : DiscreteMeasurableSpace (List Step) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem measurable_zWsum (m : ℕ) : Measurable fun z : ℕ → List Step => zWsum z m := by
  unfold zWsum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (Measurable.of_discrete (f := fun w : List Step => wordVec w)).comp (measurable_pi_apply j)

theorem measurable_zRho (m : ℕ) : Measurable fun z : ℕ → List Step => zRho z m := by
  unfold zRho
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (Measurable.of_discrete (f := fun w : List Step => (wordVec w).2)).comp (measurable_pi_apply j)

theorem measurable_zMk (k : ℕ) : Measurable fun z : ℕ → List Step => zMk z k := by
  unfold zMk
  refine measurable_sSup_nat_set (P := fun m => {z : ℕ → List Step | -(k : ℤ) ≤ zRho z m}) fun m => ?_
  exact measurableSet_le measurable_const (measurable_zRho m)

theorem measurable_zHs (X : XDPKind) (m : ℕ) :
    Measurable fun z : ℕ → List Step => zHs X z m := by
  unfold zHs
  by_cases h : m = 0
  · simp [h]
  · simp only [h, if_false]
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    exact (Measurable.of_discrete (f := fun w : List Step => hfun X w - 1)).comp (measurable_pi_apply j)

theorem measurable_shiftWords (m : ℕ) :
    Measurable fun z : ℕ → List Step => fun j => z (j + m) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (j + m)

theorem measurable_zPsi (X : XDPKind) (k : ℕ) : Measurable (zPsi X k) := by
  unfold zPsi
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_comp_nat (g := fun m z => wordsCat (fun j => z (j + m)))
      (measurable_zMk k) fun m => measurable_wordsCat.comp (measurable_shiftWords m)
  · exact measurable_comp_nat (g := fun m z => zWsum z m) (measurable_zMk k) measurable_zWsum
  · exact measurable_comp_nat (g := fun m z => zHs X z m) (measurable_zMk k) (measurable_zHs X)

end Meas

/-! ### Permutation invariance -/

theorem sum_comp_perm {σ : Equiv.Perm ℕ} {N : ℕ} (hσ : ∀ i, N ≤ i → σ i = i) {m : ℕ} (hm : N ≤ m)
    {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∑ j ∈ Finset.range m, f (σ j) = ∑ j ∈ Finset.range m, f j := by
  refine Equiv.Perm.sum_comp σ _ f ?_
  intro a ha
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact ha (hσ a (by omega))

theorem zMk_perm {σ : Equiv.Perm ℕ} {N : ℕ} (hσ : ∀ i, N ≤ i → σ i = i) {z : ℕ → List Step}
    {k : ℕ} (hN : N ≤ zMk z k) : zMk (fun i => z (σ i)) k = zMk z k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have : σ = 1 := Equiv.ext fun i => hσ i (Nat.zero_le _)
    subst this
    rfl
  have hρ : ∀ m, N ≤ m → zRho (fun i => z (σ i)) m = zRho z m := fun m hm =>
    sum_comp_perm hσ hm (fun j => (wordVec (z j)).2)
  set S := {m | -(k : ℤ) ≤ zRho z m} with hS
  set S' := {m | -(k : ℤ) ≤ zRho (fun i => z (σ i)) m} with hS'
  have hbdd : BddAbove S := by
    by_contra hb
    have : zMk z k = 0 := by unfold zMk; exact Nat.sSup_of_not_bddAbove hb
    omega
  have hne : S.Nonempty := by
    by_contra hne
    have : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have : zMk z k = 0 := by unfold zMk; rw [← hS, this]; exact csSup_empty
    omega
  have hm0 : zMk z k ∈ S := Nat.sSup_mem hne hbdd
  have hm0' : zMk z k ∈ S' := by
    simp only [hS', Set.mem_ofPred_eq]; rw [hρ _ hN]; exact hm0
  have hbdd' : BddAbove S' := by
    refine ⟨max N (zMk z k), fun m hm => ?_⟩
    by_cases hmN : N ≤ m
    · have : m ∈ S := by simp only [hS, Set.mem_ofPred_eq]; rw [← hρ m hmN]; exact hm
      exact le_max_of_le_right (le_csSup hbdd this)
    · exact le_max_of_le_left (by omega)
  show sSup S' = sSup S
  refine le_antisymm (csSup_le ⟨_, hm0'⟩ fun m hm => ?_) (le_csSup hbdd' hm0')
  by_cases hmN : N ≤ m
  · have : m ∈ S := by simp only [hS, Set.mem_ofPred_eq]; rw [← hρ m hmN]; exact hm
    exact le_csSup hbdd this
  · exact le_trans (by omega) hN

theorem zPsi_perm (X : XDPKind) {σ : Equiv.Perm ℕ} {N : ℕ} (hσ : ∀ i, N ≤ i → σ i = i)
    {z : ℕ → List Step} {k : ℕ} (hN : N ≤ zMk z k) :
    zPsi X k (fun i => z (σ i)) = zPsi X k z := by
  unfold zPsi
  rw [zMk_perm hσ hN]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show wordsCat _ = wordsCat _
    congr 1
    funext j
    exact congrArg z (hσ _ (by omega))
  · exact sum_comp_perm hσ hN (fun j => wordVec (z j))
  · show zHs X _ _ = zHs X _ _
    unfold zHs
    split_ifs with h
    · rfl
    · rw [sum_comp_perm hσ hN (fun j => hfun X (z j) - 1)]

end BipolarBusemann.Internal.Quadrant

end
