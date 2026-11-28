/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Indep

/-!
# Prop 3.7, step 8: conditional independence of the sides given `F_k` (packet G5; S37.5)

With `hf = hfun xdp` (the coded XDP length of the past map `M̂(T_{m_k})`), `F_k = qFilt (hfun xdp) k`,
and `SL`, `SR` the events that the left (right) part of the past map lies in `A` (`B`):

* `pastCond_eq`: `pastCond S g = NW(S) · NW(univ)⁻¹`;
* `condIndep_sides`: a.e. on `E_k(s) = {min(L̂(T_{m_k}), -R̂(T_{m_k})) ≥ s + 1}`,
  `E[1_{SL ∩ SR} | F_k] = E[1_{SL} | F_k] · E[1_{SR} | F_k]` (`bg25:lem4.14`);
* `Ek` is `F_k`-measurable.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

/-- The past map has its left part in `A`. -/
def SL (left : Bool) (xdp : XDPKind) (A : Set (Option MAll)) : Set (List Step) :=
  {u | (clsAll u).bind (partL left xdp) ∈ A}

/-- The past map has its right part in `B`. -/
def SR (left : Bool) (xdp : XDPKind) (B : Set (Option MAll)) : Set (List Step) :=
  {u | (clsAll u).bind (partR left xdp) ∈ B}

/-- `E_k(s) = {min(L̂(T_{m_k}), -R̂(T_{m_k})) ≥ s + 1}` (`bg25:eq4.13`). -/
def Ek (s k : ℕ) : Set (ℕ → Step) :=
  {ζ | (s : ℤ) + 1 ≤ (ZwalkN ζ (qT ζ k)).1 ∧ (ZwalkN ζ (qT ζ k)).2 ≤ -((s : ℤ) + 1)}

theorem measurableSet_Ek_filt (xdp : XDPKind) (s k : ℕ) :
    MeasurableSet[qFilt (hfun xdp) k] (Ek s k) := by
  refine ⟨{ψ | (s : ℤ) + 1 ≤ ψ.2.1.1 ∧ ψ.2.1.2 ≤ -((s : ℤ) + 1)}, ?_, rfl⟩
  exact (measurableSet_le measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd))).inter
    (measurableSet_le (measurable_snd.comp (measurable_fst.comp measurable_snd)) measurable_const)

theorem measurableSet_Ek (s k : ℕ) : MeasurableSet (Ek s k) := by
  have : Ek s k = {ζ | (s : ℤ) + 1 ≤ (ZwalkN ζ (qT ζ k)).1} ∩ {ζ | (ZwalkN ζ (qT ζ k)).2 ≤ -((s : ℤ) + 1)} := rfl
  rw [this]
  exact (measurableSet_le measurable_const (measurable_fst.comp (measurable_ZwalkN_qT k))).inter
    (measurableSet_le (measurable_snd.comp (measurable_ZwalkN_qT k)) measurable_const)

theorem pastN_eq_NW (W : Weights) (k : ℕ) (xdp : XDPKind) (z : ℤ × ℤ) (c0 : ℕ) :
    pastN W k (hfun xdp) (z, c0) = NW W k xdp z c0 (fun _ => True) := by
  unfold pastN NW
  refine tsum_congr fun u => ?_
  by_cases h : wordVec u = z ∧ hfun xdp u = c0 ∧ PastOKw k u ∧ Lok u
  · have h' : (wordVec u, hfun xdp u) = (z, c0) ∧ PastOKw k u ∧ Lok u :=
      ⟨Prod.ext h.1 h.2.1, h.2.2⟩
    rw [if_pos h', if_pos ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩]
  · have h' : ¬ ((wordVec u, hfun xdp u) = (z, c0) ∧ PastOKw k u ∧ Lok u) := fun ⟨a, b, c⟩ =>
      h ⟨(Prod.ext_iff.1 a).1, (Prod.ext_iff.1 a).2, b, c⟩
    rw [if_neg h', if_neg (fun ⟨a, b, c, d, _⟩ => h ⟨a, b, c, d⟩)]

theorem pastCond_eq (W : Weights) (k : ℕ) (xdp : XDPKind) (z : ℤ × ℤ) (c0 : ℕ)
    (Q : Option MAll → Prop) :
    pastCond W k (hfun xdp) {u | Q (clsAll u)} (z, c0) =
      NW W k xdp z c0 Q * (NW W k xdp z c0 (fun _ => True))⁻¹ := by
  have hN := pastN_eq_NW W k xdp z c0
  generalize NW W k xdp z c0 (fun _ => True) = N at hN ⊢
  unfold pastCond NW
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  by_cases h : wordVec u = z ∧ hfun xdp u = c0 ∧ PastOKw k u ∧ Lok u ∧ Q (clsAll u)
  · have hg : (wordVec u, hfun xdp u) = (z, c0) := Prod.ext h.1 h.2.1
    rw [if_pos ⟨hg, h.2.2.2.2⟩, if_pos h]
    unfold pastP
    rw [if_pos ⟨h.2.2.1, h.2.2.2.1⟩, hg, hN, div_eq_mul_inv]
  · by_cases hg : (wordVec u, hfun xdp u) = (z, c0) ∧ u ∈ {u | Q (clsAll u)}
    · rw [if_neg h, zero_mul]
      unfold pastP
      rw [if_pos hg]
      have : ¬ (PastOKw k u ∧ Lok u) := fun hP =>
        h ⟨(Prod.ext_iff.1 hg.1).1, (Prod.ext_iff.1 hg.1).2, hP.1, hP.2, hg.2⟩
      rw [if_neg this]
    · rw [if_neg hg, if_neg h, zero_mul]

/-- **Conditional independence of the two sides of `M̂(T_{m_k})` given `F_k`** (kernel-free
[BG25, Lemma 4.14], from Lemma 2.19): almost surely on `E_k(s)`,
`E[1_{L ∈ A, R ∈ B} | F_k] = E[1_{L ∈ A} | F_k] · E[1_{R ∈ B} | F_k]`, with
`F_k = qFilt (hfun xdp) k`, `L`, `R` the left and right parts of the past map `M̂(T_{m_k})` cut along its
leftmost (`left = true`) or rightmost XDP geodesic. -/
theorem condIndep_sides (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) {k : ℕ}
    (hk : 1 ≤ k) (left : Bool) (xdp : XDPKind) (A B : Set (Option MAll)) (s : ℕ) :
    ∀ᵐ ζ ∂μ, ζ ∈ Ek s k →
      μ[((fun ζ => qPast ζ k) ⁻¹' (SL left xdp A ∩ SR left xdp B)).indicator (fun _ => (1 : ℝ))
          | qFilt (hfun xdp) k] ζ =
        μ[((fun ζ => qPast ζ k) ⁻¹' SL left xdp A).indicator (fun _ => (1 : ℝ)) | qFilt (hfun xdp) k] ζ *
          μ[((fun ζ => qPast ζ k) ⁻¹' SR left xdp B).indicator (fun _ => (1 : ℝ))
            | qFilt (hfun xdp) k] ζ := by
  haveI := isProbabilityMeasure_of_quadrantLaw W hμ
  have h1 := condExp_past W hμ hk (hfun xdp) (SL left xdp A ∩ SR left xdp B)
  have h2 := condExp_past W hμ hk (hfun xdp) (SL left xdp A)
  have h3 := condExp_past W hμ hk (hfun xdp) (SR left xdp B)
  have h4 := condExp_past W hμ hk (hfun xdp) Set.univ
  have h5 : μ[((fun ζ => qPast ζ k) ⁻¹' (Set.univ : Set (List Step))).indicator (fun _ => (1 : ℝ))
      | qFilt (hfun xdp) k] =ᵐ[μ] fun _ => 1 := by
    rw [Set.preimage_univ, Set.indicator_univ]
    exact (condExp_const (qFilt_le (hfun xdp) k) (1 : ℝ)).eventuallyEq
  filter_upwards [h1, h2, h3, h4, h5] with ζ e1 e2 e3 e4 e5 hE
  rw [e1, e2, e3]
  rw [e4] at e5
  obtain ⟨hE1, hE2⟩ := hE
  set z := (qPhi (hfun xdp) k ζ).2.1 with hzdef
  set c0 := (qPhi (hfun xdp) k ζ).2.2 with hc0
  have hz1 : (s : ℤ) + 1 ≤ z.1 := hE1
  have hz2 : z.2 ≤ -((s : ℤ) + 1) := hE2
  have hz : z = ((z.1.toNat : ℤ), -(((-z.2).toNat : ℕ) : ℤ)) := by
    ext
    · simp; omega
    · simp; omega
  have hℓ : 1 ≤ z.1.toNat := by omega
  have hr : 1 ≤ (-z.2).toNat := by omega
  have eAB : pastCond W k (hfun xdp) (SL left xdp A ∩ SR left xdp B) (z, c0) =
      NW W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A ∧ o.bind (partR left xdp) ∈ B) *
        (NW W k xdp z c0 (fun _ => True))⁻¹ :=
    pastCond_eq W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A ∧ o.bind (partR left xdp) ∈ B)
  have eA : pastCond W k (hfun xdp) (SL left xdp A) (z, c0) =
      NW W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A) *
        (NW W k xdp z c0 (fun _ => True))⁻¹ :=
    pastCond_eq W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A)
  have eB : pastCond W k (hfun xdp) (SR left xdp B) (z, c0) =
      NW W k xdp z c0 (fun o => o.bind (partR left xdp) ∈ B) *
        (NW W k xdp z c0 (fun _ => True))⁻¹ :=
    pastCond_eq W k xdp z c0 (fun o => o.bind (partR left xdp) ∈ B)
  have eU : pastCond W k (hfun xdp) Set.univ (z, c0) =
      NW W k xdp z c0 (fun _ => True) * (NW W k xdp z c0 (fun _ => True))⁻¹ :=
    pastCond_eq W k xdp z c0 (fun _ => True)
  rw [eU] at e5
  rw [eAB, eA, eB]
  have key := NW_indep W left xdp (k := k) hℓ hr c0 A B
  rw [← hz] at key
  have hNle : NW W k xdp z c0 (fun _ => True) ≤ 1 := by
    rw [← pastN_eq_NW]; exact pastN_le_one W hμ k (hfun xdp) (z, c0)
  have hNt : NW W k xdp z c0 (fun _ => True) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hNle
  have hN0 : NW W k xdp z c0 (fun _ => True) ≠ 0 := by
    intro h; rw [h] at e5; simp at e5
  have hNN := ENNReal.mul_inv_cancel hN0 hNt
  rw [← ENNReal.toReal_mul]
  congr 1
  set N := NW W k xdp z c0 (fun _ => True)
  calc _ = NW W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A ∧ o.bind (partR left xdp) ∈ B) * N⁻¹ *
        (N * N⁻¹) := by rw [hNN, mul_one]
    _ = (NW W k xdp z c0 (fun o => o.bind (partL left xdp) ∈ A ∧ o.bind (partR left xdp) ∈ B) * N) *
        (N⁻¹ * N⁻¹) := by ring
    _ = _ := by rw [key]; ring

end BipolarBusemann.Internal.Quadrant

end
