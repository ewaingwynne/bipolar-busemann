module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Basic

/-!
# Finite-dimensional distributions from a one-step Markov property

Packet IP2 (step V2 of the Lemma 3.11 route).  If a real process `X` is adapted to a filtration `m`
and satisfies the one-step Markov identity `P(E ∩ {X_t ∈ G}) = ∫_E K_{t-u}(X_u)(G) dP` for `E ∈ m_u`,
then its finite-dimensional distributions are the iterated kernel integrals `iterInt`
(`lintegral_fdd`).  The kernels `K_s` are concentrated on a set `S` (the state space).

* `lintegral_cond_kernel`: conditional-expectation identity for a kernel, by a `π`-system argument;
* `iterInt`: `∫ K_{t₁}(x,dy₁) ∫ K_{t₂-t₁}(y₁,dy₂) ⋯ Φ(y₁,…,y_k)` (last coordinate integrated first);
* `lintegral_fdd`: the finite-dimensional identity.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BipolarBusemann.Infrastructure.Brownian

@[expose] public section

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

lemma lintegral_cond_kernel (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → β} {Xu Xt : Ω → ℝ}
    (hY : Measurable Y) (hXu : Measurable Xu) (hXt : Measurable Xt)
    (κ : Kernel ℝ ℝ) [IsSFiniteKernel κ] {S : Set ℝ} (hS : MeasurableSet S)
    (hκ : ∀ a, κ a Sᶜ = 0)
    (h : ∀ {A : Set β} {G : Set ℝ}, MeasurableSet A → MeasurableSet G → G ⊆ S →
      μ (Y ⁻¹' A ∩ Xt ⁻¹' G) = ∫⁻ ω in Y ⁻¹' A, κ (Xu ω) G ∂μ)
    {f : β × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in Xt ⁻¹' S, f (Y ω, Xt ω) ∂μ = ∫⁻ ω, ∫⁻ z, f (Y ω, z) ∂κ (Xu ω) ∂μ := by
  classical
  set g : Ω → β × ℝ := fun ω => (Y ω, Xt ω) with hg
  have hgm : Measurable g := hY.prodMk hXt
  set ρ : Measure (β × ℝ) := μ.map (fun ω => (Y ω, Xu ω)) with hρ
  have hρm : Measurable (fun ω => (Y ω, Xu ω)) := hY.prodMk hXu
  haveI : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  set η : Kernel (β × ℝ) ℝ := κ.comap Prod.snd measurable_snd with hη
  haveI : IsSFiniteKernel η := by rw [hη]; infer_instance
  set p : (β × ℝ) × ℝ → β × ℝ := fun q => (q.1.1, q.2) with hp
  have hpm : Measurable p := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  set ν1 : Measure (β × ℝ) := (μ.map g).restrict (Set.univ ×ˢ S) with hν1
  set ν2 : Measure (β × ℝ) := (ρ ⊗ₘ η).map p with hν2
  haveI : IsFiniteMeasure ν1 := by rw [hν1]; infer_instance
  have key : ν1 = ν2 := by
    refine Measure.ext_prod fun {A G} hA hG => ?_
    have e1 : ν1 (A ×ˢ G) = μ (Y ⁻¹' A ∩ Xt ⁻¹' (G ∩ S)) := by
      rw [hν1, Measure.restrict_apply (hA.prod hG), Measure.map_apply hgm ((hA.prod hG).inter (MeasurableSet.univ.prod hS))]
      congr 1
      ext ω
      simp [hg, Set.mem_prod, and_assoc, and_comm, and_left_comm]
    have e2 : ν2 (A ×ˢ G) = ∫⁻ ω in Y ⁻¹' A, κ (Xu ω) G ∂μ := by
      rw [hν2, Measure.map_apply hpm (hA.prod hG)]
      have : p ⁻¹' (A ×ˢ G) = (A ×ˢ (Set.univ : Set ℝ)) ×ˢ G := by
        ext q; simp [hp]
      rw [this, Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hG, hρ,
        setLIntegral_map (hA.prod MeasurableSet.univ) (by
          exact (Kernel.measurable_coe η hG)) hρm]
      have : (fun ω => (Y ω, Xu ω)) ⁻¹' (A ×ˢ (Set.univ : Set ℝ)) = Y ⁻¹' A := by
        ext ω; simp
      rw [this]
      rfl
    rw [e1, e2, h hA (hG.inter hS) Set.inter_subset_right]
    refine setLIntegral_congr_fun (hY hA) fun ω _ => ?_
    have : κ (Xu ω) G = κ (Xu ω) (G ∩ S) := by
      rw [measure_inter_conull (hκ _)]
    rw [this]
  have hL : ∫⁻ ω in Xt ⁻¹' S, f (Y ω, Xt ω) ∂μ = ∫⁻ q, f q ∂ν1 := by
    rw [hν1, setLIntegral_map (MeasurableSet.univ.prod hS) hf hgm]
    have : g ⁻¹' (Set.univ ×ˢ S) = Xt ⁻¹' S := by ext ω; simp [hg]
    rw [this]
  have hR : ∫⁻ q, f q ∂ν2 = ∫⁻ ω, ∫⁻ z, f (Y ω, z) ∂κ (Xu ω) ∂μ := by
    rw [hν2, lintegral_map hf hpm, Measure.lintegral_compProd (f := fun a => f (p a)) (hf.comp hpm), hρ]
    exact lintegral_map (f := fun a : β × ℝ => ∫⁻ z, f (a.1, z) ∂κ a.2) (by
        have := Measurable.lintegral_kernel_prod_right (κ := κ.prodMkLeft β) (f := fun (a : β × ℝ) z => f (a.1, z)) (by fun_prop)
        simpa using this) hρm
  rw [hL, key, hR]

/-- The previous grid point (the last coordinate, or the start point `x` when there is none). -/
noncomputable def prevPt {k : ℕ} (x : ℝ) (y : Fin k → ℝ) : ℝ :=
  if h : 0 < k then y ⟨k - 1, by omega⟩ else x

/-- The previous grid time (the last time, or `0` when there is none). -/
noncomputable def prevTime {k : ℕ} (t : Fin k → ℝ≥0) : ℝ≥0 :=
  if h : 0 < k then t ⟨k - 1, by omega⟩ else 0

lemma measurable_prevPt {k : ℕ} (x : ℝ) : Measurable (prevPt (k := k) x) := by
  unfold prevPt
  by_cases h : 0 < k
  · simp only [h, dif_pos]; exact measurable_pi_apply _
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

/-- The iterated kernel integral `∫ K_{t₁}(x,dy₁) ∫ K_{t₂-t₁}(y₁,dy₂) ⋯ Φ(y₁,…,y_k)`, defined by
integrating the last coordinate first. -/
noncomputable def iterInt (K : ℝ≥0 → Kernel ℝ ℝ) (x : ℝ) :
    (k : ℕ) → (Fin k → ℝ≥0) → ((Fin k → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, Φ => Φ (fun i => i.elim0)
  | k + 1, t, Φ =>
    iterInt K x k (fun i => t i.castSucc) fun y =>
      ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z)
        ∂K (t (Fin.last k) - prevTime (fun i : Fin k => t i.castSucc)) (prevPt x y)

section Engine

variable {P : Measure Ω}

/-- **Finite-dimensional distributions from a one-step Markov property.** -/
theorem lintegral_fdd [IsProbabilityMeasure P] {m : ℝ≥0 → MeasurableSpace Ω}
    (hmle : ∀ t, m t ≤ ‹MeasurableSpace Ω›) (hmono : Monotone m) {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t, Measurable[m t] (X t)) {x : ℝ} (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    (K : ℝ≥0 → Kernel ℝ ℝ) [∀ s, IsSFiniteKernel (K s)] {S : Set ℝ} (hS : MeasurableSet S)
    (hK : ∀ s a, K s a Sᶜ = 0)
    (hstep : ∀ u t : ℝ≥0, u < t → ∀ {E : Set Ω}, MeasurableSet[m u] E → ∀ {G : Set ℝ},
      MeasurableSet G → G ⊆ S → P (E ∩ X t ⁻¹' G) = ∫⁻ ω in E, K (t - u) (X u ω) G ∂P) :
    ∀ (k : ℕ) (t : Fin k → ℝ≥0), StrictMono t → (∀ i, 0 < t i) →
      ∀ Φ : (Fin k → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω in {ω | ∀ i, X (t i) ω ∈ S}, Φ (fun i => X (t i) ω) ∂P = iterInt K x k t Φ := by
  have hXm : ∀ t, Measurable (X t) := fun t => (hX t).mono (hmle t) le_rfl
  intro k
  induction k with
  | zero =>
    intro t _ _ Φ _
    have h1 : {ω | ∀ i : Fin 0, X (t i) ω ∈ S} = Set.univ := by
      ext ω; simp
    have h2 : ∀ ω, (fun i : Fin 0 => X (t i) ω) = fun i => i.elim0 := fun ω => funext fun i => i.elim0
    simp [iterInt, h1, h2]
  | succ k ih =>
    intro t ht ht0 Φ hΦ
    set t' : Fin k → ℝ≥0 := fun i => t i.castSucc with ht'
    set u : ℝ≥0 := prevTime t' with hu
    set tl : ℝ≥0 := t (Fin.last k) with htl
    have hult : u < tl := by
      by_cases hk : 0 < k
      · have : u = t' ⟨k - 1, by omega⟩ := by
          simp [hu, prevTime, hk]
        rw [this]
        exact ht (Fin.castSucc_lt_last _)
      · have : u = 0 := by simp [hu, prevTime, hk]
        rw [this]; exact ht0 _
    set Y : Ω → (Fin k → ℝ) := fun ω i => X (t' i) ω with hY
    have hu_le : ∀ i : Fin k, t' i ≤ u := by
      intro i
      have hk : 0 < k := Fin.pos i
      have : u = t' ⟨k - 1, by omega⟩ := by simp [hu, prevTime, hk]
      rw [this]
      exact ht.monotone (by simp [Fin.le_def]; omega)
    have hYm : Measurable[m u] Y := by
      refine (@measurable_pi_iff Ω (Fin k) (fun _ => ℝ) (m u) _ Y).2 (fun i => ?_)
      exact (hX (t' i)).mono (hmono (hu_le i)) le_rfl
    have hYm' : Measurable Y := hYm.mono (hmle u) le_rfl
    have hXu : ∀ᵐ ω ∂P, X u ω = prevPt x (Y ω) := by
      by_cases hk : 0 < k
      · refine Filter.Eventually.of_forall fun ω => ?_
        simp [hu, prevTime, prevPt, hk, hY, ht']
      · have : u = 0 := by simp [hu, prevTime, hk]
        filter_upwards [hX0] with ω hω
        simp [this, hω, prevPt, hk]
    set Spi : Set (Fin k → ℝ) := Set.univ.pi fun _ => S with hSpi
    have hSpim : MeasurableSet Spi := MeasurableSet.univ_pi fun _ => hS
    have hset : {ω | ∀ i : Fin (k + 1), X (t i) ω ∈ S} = Y ⁻¹' Spi ∩ X tl ⁻¹' S := by
      ext ω
      simp only [Set.mem_setOf_eq, Fin.forall_fin_succ', Set.mem_inter_iff, Set.mem_preimage,
        hSpi, Set.mem_pi, Set.mem_univ, true_implies, hY, htl, ht']
    have hAm : MeasurableSet[m u] (Y ⁻¹' Spi) := hYm hSpim
    set κ : Kernel ℝ ℝ := K (tl - u) with hκ
    set μ : Measure Ω := P.restrict (Y ⁻¹' Spi) with hμ
    haveI : IsFiniteMeasure μ := by rw [hμ]; infer_instance
    set f : (Fin k → ℝ) × ℝ → ℝ≥0∞ := fun q => Φ (Fin.snoc (α := fun _ => ℝ) q.1 q.2) with hf
    have hfm : Measurable f := by
      refine hΦ.comp ?_
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_snd
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    have hcond := lintegral_cond_kernel μ (Y := Y) (Xu := X u) (Xt := X tl) hYm' (hXm u) (hXm tl) κ hS (hK _)
      (fun {A G} hA hG hGS => by
        rw [hμ, Measure.restrict_apply ((hYm' hA).inter (hXm tl hG))]
        have e : (Y ⁻¹' A ∩ X tl ⁻¹' G) ∩ Y ⁻¹' Spi = (Y ⁻¹' (A ∩ Spi)) ∩ X tl ⁻¹' G := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
        rw [e, hstep u tl hult (hYm (hA.inter hSpim)) hG hGS, Measure.restrict_restrict (hYm' hA)]
        rw [Set.preimage_inter]) hfm
    have hΦ' : Measurable fun y : Fin k → ℝ =>
        ∫⁻ z, Φ (Fin.snoc (α := fun _ => ℝ) y z) ∂K (tl - u) (prevPt x y) := by
      have := Measurable.lintegral_kernel_prod_right (κ := (K (tl - u)).comap (prevPt x) (measurable_prevPt x))
        (f := fun (y : Fin k → ℝ) z => f (y, z)) (by fun_prop)
      simpa using this
    have hfY : ∀ ω, f (Y ω, X tl ω) = Φ (fun i => X (t i) ω) := by
      intro ω
      simp only [hf]
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [htl]
      · simp [hY, ht']
    rw [hset, Set.inter_comm, ← Measure.restrict_restrict (hXm tl hS)]
    simp_rw [← hfY]
    rw [← hμ, hcond]
    rw [lintegral_congr_ae (g := fun ω => ∫⁻ z, f (Y ω, z) ∂κ (prevPt x (Y ω)))
      ((ae_restrict_of_ae hXu).mono fun ω hω => by rw [hω])]
    have := ih t' (fun i j hij => ht (by simpa [ht'] using hij)) (fun i => ht0 _) _ hΦ'
    rw [show iterInt K x (k + 1) t Φ = iterInt K x k t' _ from rfl, ← this]
    rw [show Y ⁻¹' Spi = {ω | ∀ i : Fin k, X (t' i) ω ∈ S} from by ext ω; simp [hSpi, hY]]

end Engine

end

end BipolarBusemann.Infrastructure.Brownian
