module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45FinalCond

/-!
# Lemma 4.5, the glue functions from a determination statement (packet B9A-REST, Doob–Dynkin alternative)

The brief allows, instead of explicit glue functions `Γ₁, Γ₂, Γ₃`, a determination statement plus a measurable
factorisation.  This file provides the factorisation and the reduction; the determination statement itself
(the hypothesis `hdet`) is **not** proved here.

* `exists_measurable_factor_bool`, `exists_measurable_factor_stdBorel`: if `G` is rigid along `q` on a
  measurable set `T` (two points of `T` with the same `q`-value have the same `G`-value), then `G = Φ ∘ q` on
  `T` for a Borel map `Φ`; targets `Bool` (Lusin separation of two disjoint analytic sets) and any nonempty
  standard Borel space (coordinates of an injective measurable map to `ℕ → Bool`).
* `exists_factor_ae_family`: the almost sure version for a countable family `G k`, `Q k`, `k ∈ K ⊆ ℤ`, with
  `G k` only a.e. measurable and the rigidity only on a set of full measure.
* The determination statement (hypothesis `hdet` below, the content of the gluing of Figure 8): on a set of
  full measure, uniformly in `k`, the left side of `P^q_{x_k}` in `M_{0,∞}` is determined by
  `(past, M̂^L, M̂')` for `k ≥ 0` and by `(M̂', M̂^L)` for `k ≤ 0`, and the right side by `(past, M̂^R)` for
  `k ≤ 0`.
* `qSide_functions_of_determined`: **conditional helper** (not the statement `qSide_functions`): the glue
  functions exist if `Option LocalMap` is standard Borel, the two sides are a.e. measurable, and
  the determination statement `hdet` holds.
* `lemma45_of_determined`: **conditional helper** (not the statement `lemma45`), the conclusion of Lemma 4.5
  from these three hypotheses.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory Set

/-- Measurable factorisation of a `Bool`-valued map which is rigid along `q` on a measurable set. -/
theorem exists_measurable_factor_bool {Ω α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] {q : Ω → α} {G : Ω → Bool}
    (hq : Measurable q) (hG : Measurable G) (T : Set Ω) (hT : MeasurableSet T)
    (hrig : ∀ ω ∈ T, ∀ ω' ∈ T, q ω = q ω' → G ω = G ω') :
    ∃ Φ : α → Bool, Measurable Φ ∧ ∀ ω ∈ T, G ω = Φ (q ω) := by
  classical
  let _ := upgradeStandardBorel α
  have hA : ∀ b : Bool, AnalyticSet (q '' (T ∩ G ⁻¹' {b})) := fun b =>
    (hT.inter (hG (measurableSet_singleton b))).analyticSet_image hq
  have hdisj : Disjoint (q '' (T ∩ G ⁻¹' {true})) (q '' (T ∩ G ⁻¹' {false})) := by
    rw [Set.disjoint_left]
    rintro a ⟨ω, ⟨hω, hGω⟩, rfl⟩ ⟨ω', ⟨hω', hGω'⟩, h⟩
    have := hrig ω' hω' ω hω h
    simp only [mem_preimage, mem_singleton_iff] at hGω hGω'
    rw [hGω, hGω'] at this
    exact absurd this (by decide)
  obtain ⟨u, hsu, htu, hu⟩ := (hA true).measurablySeparable (hA false) hdisj
  refine ⟨fun a => if a ∈ u then true else false,
    Measurable.ite hu measurable_const measurable_const, fun ω hω => ?_⟩
  cases hb : G ω
  · have : q ω ∉ u := fun h => Set.disjoint_left.1 htu ⟨ω, ⟨hω, hb⟩, rfl⟩ h
    simp [this]
  · have : q ω ∈ u := hsu ⟨ω, ⟨hω, hb⟩, rfl⟩
    simp [this]

/-- Measurable factorisation of a map into a standard Borel space which is rigid along `q` on a measurable
set. -/
theorem exists_measurable_factor_stdBorel {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {q : Ω → α} {G : Ω → β} (hq : Measurable q) (hG : Measurable G) (T : Set Ω) (hT : MeasurableSet T)
    (hrig : ∀ ω ∈ T, ∀ ω' ∈ T, q ω = q ω' → G ω = G ω') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ ω ∈ T, G ω = Φ (q ω) := by
  classical
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool β) :=
    (MeasurableSpace.measurable_mapNatBool β).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool β)
  have hn : ∀ n : ℕ, ∃ Φ : α → Bool, Measurable Φ ∧
      ∀ ω ∈ T, MeasurableSpace.mapNatBool β (G ω) n = Φ (q ω) := fun n =>
    exists_measurable_factor_bool hq
      ((measurable_pi_apply n).comp ((MeasurableSpace.measurable_mapNatBool β).comp hG)) T hT
      (fun ω hω ω' hω' h =>
        congrArg (fun b => MeasurableSpace.mapNatBool β b n) (hrig ω hω ω' hω' h))
  choose Φn hΦm hΦ using hn
  refine ⟨fun a => he.invFun (fun n => Φn n a),
    he.measurable_invFun.comp (measurable_pi_iff.2 hΦm), fun ω hω => ?_⟩
  have : (fun n => Φn n (q ω)) = MeasurableSpace.mapNatBool β (G ω) := by
    funext n; exact (hΦ n ω hω).symm
  simp only [this]
  exact (he.leftInverse_invFun (G ω)).symm

/-- **Almost sure factorisation of a countable family.**  If on a set of full measure the value `G k ω` is
determined by `Q k ω` uniformly in `k ∈ K`, then there is one Borel map `Φ` with `G k = Φ ∘ Q k` almost surely
for all `k ∈ K`. -/
theorem exists_factor_ae_family {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (μ : Measure Ω) (K : Set ℤ) {G : ℤ → Ω → β} (hG : ∀ k, AEMeasurable (G k) μ)
    {Q : ℤ → Ω → α} (hQ : ∀ k, Measurable (Q k))
    (hrig : ∃ S : Set Ω, μ Sᶜ = 0 ∧ ∀ ω ∈ S, ∀ ω' ∈ S, ∀ k ∈ K, ∀ k' ∈ K,
      Q k ω = Q k' ω' → G k ω = G k' ω') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ᵐ ω ∂μ, ∀ k ∈ K, G k ω = Φ (Q k ω) := by
  classical
  obtain ⟨S, hS0, hS⟩ := hrig
  have hae : ∀ᵐ ω ∂μ, ∀ k, G k ω = (hG k).mk (G k) ω := ae_all_iff.2 fun k => (hG k).ae_eq_mk
  set S' : Set Ω := S ∩ {ω | ∀ k, G k ω = (hG k).mk (G k) ω} with hS'
  have hS'0 : μ S'ᶜ = 0 := by
    rw [hS', Set.compl_inter]
    exact measure_union_null hS0 hae
  set T₀ : Set Ω := (toMeasurable μ S'ᶜ)ᶜ with hT₀
  have hT₀m : MeasurableSet T₀ := (measurableSet_toMeasurable μ _).compl
  have hT₀S : T₀ ⊆ S' := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable μ _ h)
  have hT₀0 : μ T₀ᶜ = 0 := by rw [hT₀, compl_compl, measure_toMeasurable]; exact hS'0
  have hqm : Measurable fun p : Ω × ℤ => Q p.2 p.1 :=
    measurable_from_prod_countable_left (f := fun p : Ω × ℤ => Q p.2 p.1) fun k => hQ k
  have hGm : Measurable fun p : Ω × ℤ => (hG p.2).mk (G p.2) p.1 :=
    measurable_from_prod_countable_left (f := fun p : Ω × ℤ => (hG p.2).mk (G p.2) p.1)
      fun k => (hG k).measurable_mk
  have hTm : MeasurableSet (T₀ ×ˢ K : Set (Ω × ℤ)) := hT₀m.prod (MeasurableSet.of_discrete)
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_measurable_factor_stdBorel hqm hGm (T₀ ×ˢ K) hTm (by
    rintro ⟨ω, k⟩ ⟨hω, hk⟩ ⟨ω', k'⟩ ⟨hω', hk'⟩ h
    have h1 := hT₀S hω
    have h2 := hT₀S hω'
    show (hG k).mk (G k) ω = (hG k').mk (G k') ω'
    rw [← h1.2 k, ← h2.2 k']
    exact hS ω h1.1 ω' h2.1 k hk k' hk' h)
  refine ⟨Φ, hΦm, ?_⟩
  have hmem : ∀ᵐ ω ∂μ, ω ∈ T₀ := by
    rw [ae_iff]; exact hT₀0
  filter_upwards [hmem] with ω hω k hk
  rw [(hT₀S hω).2 k]
  exact hΦ (ω, k) ⟨hω, hk⟩

/-- The almost sure identification of the skeleton variables with their measurable representatives, for all
`k` at once. -/
theorem ae_skel_all (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, pastOf ξ k = skelP k ξ ∧
      (∀ side, qSideMap left X side (Zhat (shiftSeq ξ (tauZ ξ k))) 0 = skelA W X left side k ξ) ∧
      hatMap' (shiftSeq ξ (tauZ ξ k)) = skelC k ξ := by
  rw [ae_all_iff]
  intro k
  filter_upwards [ae_pastOf_eq_skelP W k, ae_qSide_eq_skelA W X left true k,
    ae_qSide_eq_skelA W X left false k, ae_hat'_eq_skelC W k] with ξ h1 h2 h3 h4
  refine ⟨h1, fun side => ?_, h4⟩
  cases side
  · exact h3
  · exact h2

/-- **The glue functions, conditional on the determination statement.**  (Conditional helper with a distinct
name; `[StandardBorelSpace (Option LocalMap)]` and the a.e. measurability of the sides are hypotheses.) -/
theorem qSide_functions_of_determined (W : Weights) (X : XDPKind) (left : Bool)
    [StandardBorelSpace (Option LocalMap)]
    (hmeas : ∀ (side : Bool) (k : ℤ),
      AEMeasurable (fun ξ => qSideMap left X side (shiftSeq ξ 0) k) W.lawZ)
    (hdet : ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
        (0 ≤ k → 0 ≤ k' → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X true (shiftSeq ξ 0) k = qSideMap left X true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 → pastOf ξ k = pastOf ξ' k' →
          qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left X false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left X false (shiftSeq ξ 0) k = qSideMap left X false (shiftSeq ξ' 0) k')) :
    ∃ (Γ₁ : List Step → Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₂ : Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₃ : List Step → Option LocalMap → Option LocalMap),
      (∀ l, Measurable fun a : Option LocalMap × Option LocalMap => Γ₁ l a.1 a.2) ∧
      Measurable (fun a : Option LocalMap × Option LocalMap => Γ₂ a.1 a.2) ∧ (∀ l, Measurable (Γ₃ l)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
        (0 ≤ k → qSideMap left X true (shiftSeq ξ 0) k =
          Γ₁ (pastOf ξ k) (qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0)
            (hatMap' (shiftSeq ξ (n : ℤ)))) ∧
        (k ≤ 0 → qSideMap left X true (shiftSeq ξ 0) k =
          Γ₂ (hatMap' (shiftSeq ξ (n : ℤ))) (qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0)) ∧
        (k ≤ 0 → qSideMap left X false (shiftSeq ξ 0) k =
          Γ₃ (pastOf ξ k) (qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0)) := by
  obtain ⟨S, hS0, hS⟩ := hdet
  have hE := ae_skel_all W X left
  set S' : Set (ℤ → Step) := S ∩ {ξ | ∀ k : ℤ, pastOf ξ k = skelP k ξ ∧
      (∀ side, qSideMap left X side (Zhat (shiftSeq ξ (tauZ ξ k))) 0 = skelA W X left side k ξ) ∧
      hatMap' (shiftSeq ξ (tauZ ξ k)) = skelC k ξ} with hS'
  have hS'0 : W.lawZ S'ᶜ = 0 := by
    rw [hS', Set.compl_inter]
    exact measure_union_null hS0 hE
  have hne : Nonempty (Option LocalMap) := ⟨none⟩
  -- `Γ₁`
  obtain ⟨Φ₁, hΦ₁m, hΦ₁⟩ := exists_factor_ae_family W.lawZ {k : ℤ | 0 ≤ k}
    (G := fun k ξ => qSideMap left X true (shiftSeq ξ 0) k) (hmeas true)
    (Q := fun k ξ => (skelP k ξ, skelA W X left true k ξ, skelC k ξ))
    (fun k => (measurable_skelP k).prodMk ((measurable_skelA W X left true k).prodMk
      (measurable_skelC k)))
    ⟨S', hS'0, by
      rintro ξ ⟨hξ, hEξ⟩ ξ' ⟨hξ', hEξ'⟩ k hk k' hk' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine (hS ξ hξ ξ' hξ' k k').1 hk hk' ?_ ?_ ?_
      · rw [(hEξ k).1, (hEξ' k').1]; exact h1
      · rw [(hEξ k).2.1 true, (hEξ' k').2.1 true]; exact h2
      · rw [(hEξ k).2.2, (hEξ' k').2.2]; exact h3⟩
  -- `Γ₂`
  obtain ⟨Φ₂, hΦ₂m, hΦ₂⟩ := exists_factor_ae_family W.lawZ {k : ℤ | k ≤ 0}
    (G := fun k ξ => qSideMap left X true (shiftSeq ξ 0) k) (hmeas true)
    (Q := fun k ξ => (skelC k ξ, skelA W X left true k ξ))
    (fun k => (measurable_skelC k).prodMk (measurable_skelA W X left true k))
    ⟨S', hS'0, by
      rintro ξ ⟨hξ, hEξ⟩ ξ' ⟨hξ', hEξ'⟩ k hk k' hk' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine (hS ξ hξ ξ' hξ' k k').2.1 hk hk' ?_ ?_
      · rw [(hEξ k).2.2, (hEξ' k').2.2]; exact h1
      · rw [(hEξ k).2.1 true, (hEξ' k').2.1 true]; exact h2⟩
  -- `Γ₃`
  obtain ⟨Φ₃, hΦ₃m, hΦ₃⟩ := exists_factor_ae_family W.lawZ {k : ℤ | k ≤ 0}
    (G := fun k ξ => qSideMap left X false (shiftSeq ξ 0) k) (hmeas false)
    (Q := fun k ξ => (skelP k ξ, skelA W X left false k ξ))
    (fun k => (measurable_skelP k).prodMk (measurable_skelA W X left false k))
    ⟨S', hS'0, by
      rintro ξ ⟨hξ, hEξ⟩ ξ' ⟨hξ', hEξ'⟩ k hk k' hk' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine (hS ξ hξ ξ' hξ' k k').2.2 hk hk' ?_ ?_
      · rw [(hEξ k).1, (hEξ' k').1]; exact h1
      · rw [(hEξ k).2.1 false, (hEξ' k').2.1 false]; exact h2⟩
  refine ⟨fun l a c => Φ₁ (l, a, c), fun c a => Φ₂ (c, a), fun l b => Φ₃ (l, b), ?_, ?_, ?_, ?_⟩
  · intro l
    exact hΦ₁m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  · exact hΦ₂m.comp (measurable_fst.prodMk measurable_snd)
  · intro l
    exact hΦ₃m.comp (measurable_const.prodMk measurable_id)
  · filter_upwards [hΦ₁, hΦ₂, hΦ₃, hE] with ξ g1 g2 g3 hEξ k n hn
    have htz : tauZ ξ k = (n : ℤ) := by simp [tauZ, hn]
    obtain ⟨e1, e2, e3⟩ := hEξ k
    rw [htz] at e2 e3
    refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
    · rw [e1, e2 true, e3]; exact g1 k hk
    · rw [e2 true, e3]; exact g2 k hk
    · rw [e1, e2 false]; exact g3 k hk

/-- **Lemma 4.5, conditional on the determination statement.**  (Conditional helper with a distinct name.) -/
theorem lemma45_of_determined (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ)
    [StandardBorelSpace (Option LocalMap)]
    (hmeas : ∀ (side : Bool) (k : ℤ),
      AEMeasurable (fun ξ => qSideMap left xdp side (shiftSeq ξ 0) k) W.lawZ)
    (hdet : ∃ S : Set (ℤ → Step), W.lawZ Sᶜ = 0 ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ k k' : ℤ,
        (0 ≤ k → 0 ≤ k' → pastOf ξ k = pastOf ξ' k' →
          qSideMap left xdp true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left xdp true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left xdp true (shiftSeq ξ 0) k = qSideMap left xdp true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 →
          hatMap' (shiftSeq ξ (tauZ ξ k)) = hatMap' (shiftSeq ξ' (tauZ ξ' k')) →
          qSideMap left xdp true (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left xdp true (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left xdp true (shiftSeq ξ 0) k = qSideMap left xdp true (shiftSeq ξ' 0) k') ∧
        (k ≤ 0 → k' ≤ 0 → pastOf ξ k = pastOf ξ' k' →
          qSideMap left xdp false (Zhat (shiftSeq ξ (tauZ ξ k))) 0 =
            qSideMap left xdp false (Zhat (shiftSeq ξ' (tauZ ξ' k'))) 0 →
          qSideMap left xdp false (shiftSeq ξ 0) k = qSideMap left xdp false (shiftSeq ξ' 0) k')) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) :=
  lemma45_of_qSide_functions W xdp left k (qSide_functions_of_determined W xdp left hmeas hdet)

end BipolarBusemann.Internal.Section4

end
