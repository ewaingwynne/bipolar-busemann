/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Downward `L²` convergence of conditional expectations

For a probability measure `P`, an antitone sequence of sub-σ-algebras `F k` and `f ∈ L²(P)`,
`E[f | F k] → E[f | ⨅ k, F k]` in `L²`.  Mathlib has Lévy's upward theorem but not the downward
(reverse martingale) version; only the `L²` statement is needed here.

Proof (Pythagoras).  Let `K k = lpMeas (F k)` and `u k = P_k f` the orthogonal projections
(`condExpL2`).  For `k ≤ l` we have `u l ∈ K l ⊆ K k`, so `⟪u k - u l, u l⟫ = 0` and
`‖u k‖² = ‖u k - u l‖² + ‖u l‖²`.  Hence `‖u k‖²` is antitone, bounded below, convergent, and
`(u k)` is Cauchy with a limit `g`.  The limit lies in every `K k` (closedness), and `f - g` is
orthogonal to `⋂ K k`.  To see that `g` is `⨅ F`-measurable (the intersection of the `K k` is a
priori only a.e.-measurable for each `k`), extract an a.e. convergent subsequence of measurable
representatives and take its `limsup`, which is measurable for every `F k`, hence for `⨅ F`.
Then `g = P_∞ f`.

## Main statements

* `tendsto_condExpL2_iInf`: convergence of the `condExpL2` projections in `Lp ℝ 2 P`.
* `tendsto_eLpNorm_condExp_iInf`: the `condExp` form
  `eLpNorm (E[f | F k] - E[f | ⨅ F]) 2 P → 0` for `f ∈ L²(P)`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace BipolarBusemann.Infrastructure.ReverseMart

/-! ### The Hilbert-space step -/

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (K : ℕ → Submodule ℝ H) [∀ k, (K k).HasOrthogonalProjection]

/-- Along an antitone family of closed subspaces, the orthogonal projections of a fixed vector
converge to a point of every subspace which is the projection of `f` onto the intersection:
`f - g` is orthogonal to every vector lying in all the `K k`. -/
theorem exists_tendsto_starProjection (hK : Antitone K) (f : H) :
    ∃ g, Tendsto (fun k => (K k).starProjection f) atTop (𝓝 g) ∧ (∀ k, g ∈ K k) ∧
      ∀ w, (∀ k, w ∈ K k) → inner ℝ (f - g) w = 0 := by
  set u : ℕ → H := fun k => (K k).starProjection f with hu
  have hmem : ∀ k, u k ∈ K k := fun k => Submodule.starProjection_apply_mem _ _
  have hperp : ∀ k, ∀ w ∈ K k, inner ℝ (f - u k) w = 0 := fun k w hw =>
    Submodule.starProjection_inner_eq_zero f w hw
  have hperp2 : ∀ k l, k ≤ l → inner ℝ (u k - u l) (u l) = 0 := by
    intro k l hkl
    have h1 := hperp k (u l) (hK hkl (hmem l))
    have h2 := hperp l (u l) (hmem l)
    have : u k - u l = (f - u l) - (f - u k) := by abel
    rw [this, inner_sub_left, h1, h2]; simp
  have hpyth : ∀ k l, k ≤ l → ‖u k‖ ^ 2 = ‖u k - u l‖ ^ 2 + ‖u l‖ ^ 2 := by
    intro k l hkl
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u k - u l) (u l) (hperp2 k l hkl)
    have e : u k - u l + u l = u k := by abel
    rw [e] at h; simpa only [sq] using h
  set a : ℕ → ℝ := fun k => ‖u k‖ ^ 2 with ha
  have ha_anti : Antitone a := by
    intro k l hkl
    have := hpyth k l hkl
    simp only [ha]; nlinarith [sq_nonneg ‖u k - u l‖]
  have ha_conv : Tendsto a atTop (𝓝 (⨅ k, a k)) :=
    tendsto_atTop_ciInf ha_anti ⟨0, fun _ ⟨k, hk⟩ => hk ▸ sq_nonneg _⟩
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hL : (⨅ k, a k) < (⨅ k, a k) + ε ^ 2 := by nlinarith [pow_pos hε 2]
    obtain ⟨N, hN⟩ := (ha_conv.eventually (gt_mem_nhds hL)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have hbd : ∀ k, (⨅ i, a i) ≤ a k := fun k => ciInf_le ⟨0, fun _ ⟨k, hk⟩ => hk ▸ sq_nonneg _⟩ k
    have h1 := hpyth N n hn
    have h2 := hN N le_rfl
    have h3 := hbd n
    rw [dist_eq_norm, norm_sub_rev]
    have : ‖u N - u n‖ ^ 2 < ε ^ 2 := by
      simp only [ha] at h2 h3; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, hg, fun k => ?_, fun w hw => ?_⟩
  · rw [← Submodule.starProjection_eq_self_iff]
    have hcl : IsClosed {v : H | (K k).starProjection v = v} :=
      isClosed_eq (K k).starProjection.continuous continuous_id
    refine hcl.mem_of_tendsto (hg.comp (tendsto_add_atTop_nat k)) ?_
    exact Eventually.of_forall fun n =>
      (Submodule.starProjection_eq_self_iff).2 (hK (Nat.le_add_left k n) (hmem (n + k)))
  · have : Tendsto (fun k => inner ℝ (f - u k) w) atTop (𝓝 (inner ℝ (f - g) w)) :=
      (tendsto_const_nhds.sub hg).inner tendsto_const_nhds
    exact tendsto_nhds_unique this
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hperp k w (hw k)).symm))
end Hilbert

/-! ### Measurability of the limit and the `Lp` statement -/

section Lp
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℕ → MeasurableSpace Ω}

omit [IsProbabilityMeasure P] in
/-- An `L²` limit of `F k`-a.e.-measurable functions (`F` antitone) is `⨅ F`-a.e.-measurable. -/
theorem mem_lpMeas_iInf_of_tendsto (hanti : Antitone F)
    {s : ℕ → Lp ℝ 2 P} {g : Lp ℝ 2 P} (hs : ∀ k, AEStronglyMeasurable[F k] (s k) P)
    (hg : Tendsto s atTop (𝓝 g)) : AEStronglyMeasurable[⨅ k, F k] g P := by
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hφle : ∀ j, j ≤ φ j := hφ.id_le
  choose r hr hsr using fun j => hs (φ j)
  set h : Ω → ℝ := fun x => limsup (fun j => r j x) atTop with hh
  have hmeas : ∀ k, Measurable[F k] h := by
    intro k
    have : h = fun x => limsup (fun j => r (j + k) x) atTop := by
      funext x; simp only [hh]
      exact (limsup_nat_add (fun j => r j x) k).symm
    rw [this]
    let _ : MeasurableSpace Ω := F k
    refine Measurable.limsup ?_
    intro j
    have h1 : Measurable[F (φ (j + k))] (r (j + k)) := (hr (j + k)).measurable
    exact h1.mono (hanti ((le_add_self).trans (hφle _))) le_rfl
  have hmeas' : Measurable[⨅ k, F k] h := fun s hs =>
    MeasurableSpace.measurableSet_iInf.2 fun k => hmeas k hs
  have hae' : g =ᵐ[P] h := by
    have h1 : ∀ᵐ x ∂P, ∀ j, s (φ j) x = r j x := ae_all_iff.2 fun j => hsr j
    filter_upwards [hae, h1] with x hx1 hx2
    have : Tendsto (fun j => r j x) atTop (𝓝 (g x)) := by
      simpa only [hx2] using hx1
    exact (this.limsup_eq).symm
  let _ : MeasurableSpace Ω := ⨅ k, F k
  exact ⟨h, hmeas'.stronglyMeasurable, hae'⟩
end Lp

section Main
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℕ → MeasurableSpace Ω}

theorem iInf_le_m0 (hF : ∀ k, F k ≤ m0) : (⨅ k, F k) ≤ m0 := (iInf_le _ 0).trans (hF 0)

omit [IsProbabilityMeasure P] in
/-- **Downward `L²` convergence** for `condExpL2`. -/
theorem tendsto_condExpL2_iInf (hF : ∀ k, F k ≤ m0) (hanti : Antitone F) (f : Lp ℝ 2 P) :
    Tendsto (fun k => (condExpL2 ℝ ℝ (hF k) f : Lp ℝ 2 P)) atTop
      (𝓝 (condExpL2 ℝ ℝ (iInf_le_m0 hF) f : Lp ℝ 2 P)) := by
  have : ∀ k, Fact (F k ≤ m0) := fun k => ⟨hF k⟩
  have : Fact ((⨅ k, F k) ≤ m0) := ⟨iInf_le_m0 hF⟩
  let K : ℕ → Submodule ℝ (Lp ℝ 2 P) := fun k => lpMeas ℝ ℝ (F k) 2 P
  have hK : Antitone K := by
    intro k l hkl w hw
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hw ⊢
    exact hw.mono (hanti hkl)
  have hcond : ∀ k, (condExpL2 ℝ ℝ (hF k) f : Lp ℝ 2 P) = (K k).starProjection f := fun k => rfl
  have hcond' : (condExpL2 ℝ ℝ (iInf_le_m0 hF) f : Lp ℝ 2 P) =
      (lpMeas ℝ ℝ (⨅ k, F k) 2 P).starProjection f := rfl
  obtain ⟨g, hg, hgK, horth⟩ := exists_tendsto_starProjection K hK f
  have hgmeas : AEStronglyMeasurable[⨅ k, F k] g P := by
    refine mem_lpMeas_iInf_of_tendsto hanti (fun k => ?_) hg
    exact (mem_lpMeas_iff_aestronglyMeasurable.1 (Submodule.starProjection_apply_mem (K k) f))
  have hgmem : g ∈ lpMeas ℝ ℝ (⨅ k, F k) 2 P := mem_lpMeas_iff_aestronglyMeasurable.2 hgmeas
  have hproj : (lpMeas ℝ ℝ (⨅ k, F k) 2 P).starProjection f = g := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hgmem fun w hw => horth w fun k => ?_
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hw ⊢
    exact hw.mono (iInf_le _ k)
  simp only [hcond, hcond', hproj]
  exact hg

/-- **Downward `L²` convergence of conditional expectations** (reverse martingale
convergence in `L²`): for `f ∈ L²(P)` and antitone sub-σ-algebras `F k`,
`E[f | F k] → E[f | ⨅ k, F k]` in `L²(P)`. -/
theorem tendsto_eLpNorm_condExp_iInf (hF : ∀ k, F k ≤ m0) (hanti : Antitone F) {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    Tendsto (fun k => eLpNorm (condExp (F k) P f - condExp (⨅ i, F i) P f) 2 P) atTop (𝓝 0) := by
  have h := tendsto_condExpL2_iInf hF hanti hf.toLp
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  refine h.congr fun k => eLpNorm_congr_ae ?_
  have h1 := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hF k)
  have h2 := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (iInf_le_m0 hF)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Pi.sub_apply, hx1, hx2]
end Main

end BipolarBusemann.Infrastructure.ReverseMart
