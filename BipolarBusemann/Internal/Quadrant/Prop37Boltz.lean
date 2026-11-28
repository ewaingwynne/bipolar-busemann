/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Cone
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Frozen.Maps.Weights_lawMLR
public import BipolarBusemann.Frozen.Maps.Weights_massMLR

/-!
# Prop 3.7, step 6: admissible past words and the Boltzmann map (packet G5; S37.4)

`clsAll u : Option MAll` is the class of `KMSW(u.dropLast)` of a past word `u`.  For each `ℓ, r ≥ 1`
the map `ι : MLR ℓ r → List Step`, `ω ↦ (cone walk of ω) ++ [east]` is an injection whose range is
the set of admissible past words of endpoint `(ℓ, -r)` (for `r ≤ k`), `clsAll (ι ω) = ω`, and
`ν(ι ω) = c^{|ω|} weight(ω)`: the weights of the past words are the Boltzmann weights of
Definition 2.17 (`tsum_pastWords`, the sum identity used with Lemma 2.19).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Cor26

theorem wNu_cone (W : Weights) {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (w : ConeWalk n ℓ r) :
    wNu W (w.1 ++ [Step.east]) = W.c ^ n * (weight W.ω (coneEquiv hℓ hr w) : ℝ≥0∞) := by
  have h1 := lawZ_cyl_cone W hℓ hr w
  rw [lawZ_cyl] at h1
  have h2 : wNu W w.1 = (w.1.map W.nuMass).prod := by
    unfold wNu
    rw [List.map_congr_left (fun s _ => BipolarBusemann.Internal.Walk.nu_singleton W s)]
  have h3 : W.nu {Step.east} = W.c := BipolarBusemann.Internal.Quadrant.nu_east_eq W
  unfold wNu at h2 ⊢
  rw [List.map_append, List.prod_append, h2, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- The class of `KMSW(u.dropLast)` of a past word `u`, as an element of `MAll`: the unique class with
`|u|` edges and boundary lengths read off `Ẑ(u)` that is represented by the state `runSteps u.dropLast`. -/
def clsAll (u : List Step) : Option MAll :=
  if h : ∃! x : MAll, x.1 = u.length ∧ x.2.1 = (wordVec u).1.toNat ∧
      x.2.2.1 = (-(wordVec u).2).toNat ∧ KReps (runSteps u.dropLast) x.2.2.2 then some h.choose
  else none

theorem wordVec_cone_append {n ℓ r : ℕ} {w : List Step} (hw : IsConeWalk n ℓ r w) :
    wordVec (w ++ [Step.east]) = ((ℓ : ℤ), -(r : ℤ)) :=
  (pastWord_of_cone (k := r) hw le_rfl).2.2

theorem clsAll_cone {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (w : ConeWalk n ℓ r) :
    clsAll (w.1 ++ [Step.east]) = some ⟨n, ℓ, r, coneEquiv hℓ hr w⟩ := by
  have hv := wordVec_cone_append w.2
  have hlen : (w.1 ++ [Step.east]).length = n := by simp [← w.2.1]
  have hdrop : (w.1 ++ [Step.east]).dropLast = w.1 := by simp
  have hx0 : (⟨n, ℓ, r, coneEquiv hℓ hr w⟩ : MAll).1 = (w.1 ++ [Step.east]).length ∧
      (⟨n, ℓ, r, coneEquiv hℓ hr w⟩ : MAll).2.1 = (wordVec (w.1 ++ [Step.east])).1.toNat ∧
      (⟨n, ℓ, r, coneEquiv hℓ hr w⟩ : MAll).2.2.1 = (-(wordVec (w.1 ++ [Step.east])).2).toNat ∧
      KReps (runSteps (w.1 ++ [Step.east]).dropLast)
        (⟨n, ℓ, r, coneEquiv hℓ hr w⟩ : MAll).2.2.2 := by
    refine ⟨hlen.symm, ?_, ?_, ?_⟩
    · rw [hv]; simp
    · rw [hv]; simp
    · rw [hdrop]; exact kreps_coneEquiv hℓ hr w
  have hex : ∃! x : MAll, x.1 = (w.1 ++ [Step.east]).length ∧
      x.2.1 = (wordVec (w.1 ++ [Step.east])).1.toNat ∧
      x.2.2.1 = (-(wordVec (w.1 ++ [Step.east])).2).toNat ∧
      KReps (runSteps (w.1 ++ [Step.east]).dropLast) x.2.2.2 := by
    refine ⟨⟨n, ℓ, r, coneEquiv hℓ hr w⟩, hx0, ?_⟩
    rintro ⟨n', ℓ', r', c'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    rw [hlen] at h1
    rw [hv] at h2 h3
    simp only [Int.toNat_natCast, neg_neg] at h2 h3
    subst h1 h2 h3
    rw [hdrop] at h4
    have := (kreps_iff_coneEquiv hℓ hr w c').1 h4
    rw [← this]
  unfold clsAll
  rw [dif_pos hex]
  congr 1
  exact (hex.choose_spec.2 _ hx0).symm

/-- The cone-walk word of a class `ω ∈ M_{ℓ,r}`. -/
def coneWord {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (ω : MLR ℓ r) : List Step :=
  ((coneEquiv hℓ hr (n := ω.1)).symm ω.2).1 ++ [Step.east]

theorem coneWord_eq {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (n : ℕ) (w : ConeWalk n ℓ r) :
    coneWord hℓ hr ⟨n, coneEquiv hℓ hr w⟩ = w.1 ++ [Step.east] := by
  simp [coneWord]

theorem coneWord_injective {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    Function.Injective (coneWord hℓ hr) := by
  rintro ⟨n, c⟩ ⟨n', c'⟩ h
  have h1 : ((coneEquiv hℓ hr (n := n)).symm c).1 = ((coneEquiv hℓ hr (n := n')).symm c').1 :=
    List.append_cancel_right h
  have hl := ((coneEquiv hℓ hr (n := n)).symm c).2.1
  have hl' := ((coneEquiv hℓ hr (n := n')).symm c').2.1
  have hlen := congrArg List.length h1
  have hnn : n = n' := by omega
  subst hnn
  have : (coneEquiv hℓ hr (n := n)).symm c = (coneEquiv hℓ hr (n := n)).symm c' := Subtype.ext h1
  have := (Equiv.injective _) this
  rw [this]

theorem coneWord_mem {ℓ r k : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hrk : r ≤ k) (ω : MLR ℓ r) :
    wordVec (coneWord hℓ hr ω) = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw k (coneWord hℓ hr ω) ∧
      Lok (coneWord hℓ hr ω) := by
  have hw := ((coneEquiv hℓ hr (n := ω.1)).symm ω.2).2
  have := pastWord_of_cone (k := k) hw hrk
  exact ⟨this.2.2, this.1, this.2.1⟩

/-- **Sum over admissible past words = sum over the classes of `M_{ℓ,r}`** with the Boltzmann weights. -/
theorem tsum_pastWords (W : Weights) {ℓ r k : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (F : Option MAll → ℝ≥0∞) :
    (∑' u : List Step, if wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw k u ∧ Lok u then
        wNu W u * F (clsAll u) else 0) =
      ∑' ω : MLR ℓ r, (W.c ^ ω.1 * (weight W.ω ω.2 : ℝ≥0∞)) * F (some ⟨ω.1, ℓ, r, ω.2⟩) := by
  set f : List Step → ℝ≥0∞ := fun u => if wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw k u ∧ Lok u then
        wNu W u * F (clsAll u) else 0 with hf
  have hcomp : ∀ ω : MLR ℓ r, f (coneWord hℓ hr ω) =
      (W.c ^ ω.1 * (weight W.ω ω.2 : ℝ≥0∞)) * F (some ⟨ω.1, ℓ, r, ω.2⟩) := by
    rintro ⟨n, c⟩
    have hc : c = coneEquiv hℓ hr (n := n) ((coneEquiv hℓ hr (n := n)).symm c) := by simp
    generalize (coneEquiv hℓ hr (n := n)).symm c = w at hc
    subst hc
    rw [coneWord_eq]
    have hmem := pastWord_of_cone (k := k) w.2 hrk
    have hn : 1 ≤ n := by have := w.2.1; omega
    simp only [hf]
    rw [if_pos ⟨hmem.2.2, hmem.1, hmem.2.1⟩, wNu_cone W hℓ hr hn w, clsAll_cone hℓ hr w]
  have hsupp : Function.support f ⊆ Set.range (coneWord hℓ hr) := by
    intro u hu
    have hu' : f u ≠ 0 := hu
    simp only [hf] at hu'
    by_cases hc : wordVec u = ((ℓ : ℤ), -(r : ℤ)) ∧ PastOKw k u ∧ Lok u
    · have hne : u ≠ [] := by
        rintro rfl
        have h1 := congrArg Prod.fst hc.1
        simp [wordVec] at h1
        omega
      obtain ⟨w, hw, hcone⟩ := cone_of_pastWord hne hc.2.1 hc.2.2 hc.1
      refine ⟨⟨u.length, coneEquiv hℓ hr (n := u.length) (⟨w, hcone⟩ : ConeWalk u.length ℓ r)⟩, ?_⟩
      exact (coneWord_eq hℓ hr u.length ⟨w, hcone⟩).trans hw.symm
    · rw [if_neg hc] at hu'
      exact absurd rfl hu'
  rw [← (coneWord_injective hℓ hr).tsum_eq hsupp]
  exact tsum_congr hcomp

end BipolarBusemann.Internal.Quadrant

end
