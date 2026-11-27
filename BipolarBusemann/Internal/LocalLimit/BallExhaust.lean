module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallPlane

/-!
# Interior exhaustion, reduced to single vertices (packet LL-B3, first half)

`VertexExh ξ` says that every endpoint `endId (shiftSeq ξ a₀) (t - a₀) σ` of an edge `λ_t` is off the
outer cycle of some stage `m_{a₀, a₀+k₀}` containing `λ_t`.  This file proves the deterministic induction on
the radius:

* `intV_stage_mono`: interiority of an endpoint persists for larger stages;
* `VertexExh.large`: it then holds for every window `[-K, K]` with `K` large;
* `exists_GEv_of_vertexExh`: `VertexExh ξ` implies `∀ r, ∃ K₀, ∀ K ≥ K₀, ξ ∈ GEv K r`;
* `ballOfPlane_eq_some_of_vertexExh`: hence `ballOfPlane ξ 0 ≠ none`;
* `tendsto_measure_GEv`: if `VertexExh` holds almost surely, `μ (GEv K r) → 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.Ball

open KState Filter MeasureTheory

/-- The local embedding of `stage ξ a k` into `stage ξ a' k'`, with the compatibility of the endpoints. -/
theorem exists_loc_embed_end (ξ : ℤ → Step) {a a' : ℤ} {k k' : ℕ} (h : a' ≤ a)
    (hk : a + k ≤ a' + k') :
    ∃ π ψ : ℕ → ℕ, Loc (stage ξ a k) (stage ξ a' k') π ψ ∧ InjPres (stage ξ a k) π ∧
      (∀ t ≤ k, π (lamId (shiftSeq ξ a) t) = lamId (shiftSeq ξ a') ((a - a').toNat + t)) ∧
      ∀ t ≤ k, ∀ σ : Bool,
        endId (shiftSeq ξ a') ((a - a').toNat + t) σ = ψ (endId (shiftSeq ξ a) t σ) := by
  obtain ⟨π, ψ, hE, hlam, hend⟩ := embed_run (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a')
    (a - a').toNat (shiftSeq_shift ξ h) k
  have hle : (a - a').toNat + k ≤ k' := by omega
  exact ⟨π, ψ, loc_comp_id hE.loc (loc_stageN_ext _ hle), injPres_run hlam, hlam, hend⟩

/-- Interiority of an endpoint persists for larger stages. -/
theorem intV_stage_mono (ξ : ℤ → Step) {a a' : ℤ} {k k' : ℕ} (h : a' ≤ a)
    (hk : a + k ≤ a' + k') {t : ℕ} (ht : t ≤ k) (σ : Bool)
    (hv : IntV (stage ξ a k) (endId (shiftSeq ξ a) t σ)) :
    IntV (stage ξ a' k') (endId (shiftSeq ξ a') ((a - a').toNat + t) σ) := by
  obtain ⟨π, ψ, hL, -, -, hend⟩ := exists_loc_embed_end ξ h hk
  obtain ⟨d0, hd0, hvt⟩ := endId_dart (shiftSeq ξ a) ht σ
  have := Loc.intV (good_stage ξ a k) (good_stage ξ a' k') hL hv hd0 hvt
  rw [hend t ht σ]
  exact this

/-- Every endpoint of every edge is eventually (in the stage) off the outer cycle. -/
def VertexExh (ξ : ℤ → Step) : Prop :=
  ∀ (t : ℤ) (σ : Bool), ∃ (a₀ : ℤ) (k₀ : ℕ), a₀ ≤ t ∧ t ≤ a₀ + k₀ ∧
    IntV (stage ξ a₀ k₀) (endId (shiftSeq ξ a₀) (t - a₀).toNat σ)

theorem VertexExh.large {ξ : ℤ → Step} (hV : VertexExh ξ) (t : ℤ) (σ : Bool) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      IntV (stage ξ (-(K : ℤ)) (2 * K)) (endId (shiftSeq ξ (-(K : ℤ))) (t + K).toNat σ) := by
  obtain ⟨a₀, k₀, h1, h2, h3⟩ := hV t σ
  refine ⟨max (-a₀).toNat (a₀ + k₀).toNat, fun K hK => ?_⟩
  have hK1 : (-a₀).toNat ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : (a₀ + k₀).toNat ≤ K := le_trans (le_max_right _ _) hK
  have := intV_stage_mono ξ (a := a₀) (a' := -(K : ℤ)) (k := k₀) (k' := 2 * K) (by omega)
    (by omega) (t := (t - a₀).toNat) (by omega) σ h3
  have e : (a₀ - -(K : ℤ)).toNat + (t - a₀).toNat = (t + K).toNat := by omega
  rw [e] at this
  exact this

theorem bounded_forall {P : ℕ → Bool → ℕ → Prop} (h : ∀ i σ, ∃ K₀, ∀ K, K₀ ≤ K → P i σ K) (n : ℕ) :
    ∃ K₂, ∀ i ≤ n, ∀ σ, ∀ K, K₂ ≤ K → P i σ K := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := h 0 false
    obtain ⟨b, hb⟩ := h 0 true
    refine ⟨max a b, fun i hi σ K hK => ?_⟩
    obtain rfl : i = 0 := by omega
    cases σ
    · exact ha K (le_trans (le_max_left _ _) hK)
    · exact hb K (le_trans (le_max_right _ _) hK)
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨a, ha⟩ := h (n + 1) false
    obtain ⟨b, hb⟩ := h (n + 1) true
    refine ⟨max c (max a b), fun i hi σ K hK => ?_⟩
    by_cases hin : i ≤ n
    · exact hc i hin σ K (le_trans (le_max_left _ _) hK)
    · obtain rfl : i = n + 1 := by omega
      cases σ
      · exact ha K (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK)
      · exact hb K (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK)

theorem vt_eq_endId (ζ : ℕ → Step) (n : ℕ) {d : ℕ} (hd : d < 2 * (stageN ζ n).E.length)
    (hpres : ((stageN ζ n).edge (d / 2)).missing = false) :
    ∃ i ≤ n, ∃ σ : Bool, (stageN ζ n).vt d = endId ζ i σ := by
  obtain ⟨i, hi, hl⟩ := present_is_lam ζ n (d / 2) (by omega) hpres
  refine ⟨i, hi, decide (d % 2 = 1), ?_⟩
  rw [endId_eq_edge_ends ζ hi, hl]
  unfold KState.vt
  by_cases h2 : d % 2 = 0
  · simp [h2]
  · simp [h2]


theorem root_vt_eq (ξ : ℤ → Step) (K : ℕ) :
    (stage ξ (-(K : ℤ)) (2 * K)).vt (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)).1 =
      endId (shiftSeq ξ (-(K : ℤ))) K false := by
  rw [endId_eq_edge_ends (shiftSeq ξ (-(K : ℤ))) (show K ≤ 2 * K by omega) false]
  show (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).vt (2 * lamId (shiftSeq ξ (-(K : ℤ))) K) = _
  rw [vt_fwd]; simp

theorem exh_zero {ξ : ℤ → Step} (hV : VertexExh ξ) : ∃ K₁ : ℕ, ∀ K, K₁ ≤ K → ξ ∈ GEv K 0 := by
  obtain ⟨K₀, hK₀⟩ := hV.large 0 false
  refine ⟨K₀, fun K hK => ?_⟩
  show GPat K 0 _
  rw [← GS_stage_iff ξ (-(K : ℤ)) K 0]
  intro d hd
  have hd' : (kmapCM (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)).rot.SameCycle
      (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)) d := hd
  rw [← Good.vt_sameCycle (good_stage ξ _ _) hd', root_vt_eq]
  have := hK₀ K hK
  simpa using this

theorem exh_succ {ξ : ℤ → Step} (hV : VertexExh ξ) {r : ℕ} {K₁ : ℕ}
    (hK₁ : ∀ K, K₁ ≤ K → ξ ∈ GEv K r) : ∃ K₂ : ℕ, ∀ K, K₂ ≤ K → ξ ∈ GEv K (r + 1) := by
  obtain ⟨K₂, hK₂⟩ := bounded_forall
    (P := fun i σ K => IntV (stage ξ (-(K : ℤ)) (2 * K))
      (endId (shiftSeq ξ (-(K : ℤ))) (K - K₁ + i) σ))
    (fun i σ => by
      obtain ⟨K₀, hK₀⟩ := hV.large (-(K₁ : ℤ) + i) σ
      refine ⟨max K₀ K₁, fun K hK => ?_⟩
      have h1 := hK₀ K (le_trans (le_max_left _ _) hK)
      have h2 : K₁ ≤ K := le_trans (le_max_right _ _) hK
      have e : ((-(K₁ : ℤ) + i) + K).toNat = K - K₁ + i := by omega
      rw [e] at h1
      exact h1) (2 * K₁)
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  have hKK1 : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hKK2 : K₂ ≤ K := le_trans (le_max_right _ _) hK
  obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end ξ (a := -(K₁ : ℤ))
    (a' := -(K : ℤ)) (k := 2 * K₁) (k' := 2 * K) (by omega) (by omega)
  have hroot : (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)).1 =
      pD π (rootFin (shiftSeq ξ (-(K₁ : ℤ))) (2 * K₁) K₁ (by omega)).1 := by
    show 2 * lamId (shiftSeq ξ (-(K : ℤ))) K = pD π (2 * lamId (shiftSeq ξ (-(K₁ : ℤ))) K₁)
    rw [pD_fwd, hlam K₁ (by omega)]
    have e : ((-(K₁ : ℤ)) - -(K : ℤ)).toNat + K₁ = K := by omega
    rw [e]
  have hGs1 : GS (stage ξ (-(K₁ : ℤ)) (2 * K₁)) (good_stage ξ _ _)
      (rootFin (shiftSeq ξ (-(K₁ : ℤ))) (2 * K₁) K₁ (by omega)) r :=
    (GS_stage_iff ξ _ K₁ r).2 (hK₁ K₁ le_rfl)
  have hGsK : GS (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)
      (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)) r :=
    (GS_stage_iff ξ _ K r).2 (hK₁ K hKK1)
  show GPat K (r + 1) _
  rw [← GS_stage_iff ξ (-(K : ℤ)) K (r + 1)]
  intro d' hd'
  simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hd'
  rcases hd' with hd' | ⟨e', he', hsc⟩
  · exact hGsK d' hd'
  · rw [reach_image_of_loc (good_stage ξ _ _) (good_stage ξ _ _) hL _ _ hroot r hGs1] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have hsc' := Good.vt_sameCycle (good_stage ξ (-(K : ℤ)) (2 * K)) hsc
    rw [← hsc']
    have hev := hGs1 e he
    have hlt : e.1 ^^^ 1 < 2 * (stageN (shiftSeq ξ (-(K₁ : ℤ))) (2 * K₁)).E.length :=
      xor1_lt e.2
    have hpres : ((stageN (shiftSeq ξ (-(K₁ : ℤ))) (2 * K₁)).edge ((e.1 ^^^ 1) / 2)).missing =
        false := by
      rw [xor1_div]; exact hev.present (good_stage ξ _ _) rfl e.2
    obtain ⟨i, hi, σ, hvt⟩ := vt_eq_endId (shiftSeq ξ (-(K₁ : ℤ))) (2 * K₁) hlt hpres
    have h1 : (stage ξ (-(K : ℤ)) (2 * K)).vt
        ((kRF (stage ξ (-(K : ℤ)) (2 * K)) (good_stage ξ _ _)
          (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega))).edgeInv (locDart hL e)).1 =
        endId (shiftSeq ξ (-(K : ℤ))) (K - K₁ + i) σ := by
      show (stage ξ (-(K : ℤ)) (2 * K)).vt (pD π e.1 ^^^ 1) = _
      have hvt' : (stage ξ (-(K₁ : ℤ)) (2 * K₁)).vt (e.1 ^^^ 1) = endId (shiftSeq ξ (-(K₁ : ℤ))) i σ :=
        hvt
      rw [← pD_xor1, vt_pD hL hlt, hvt', ← hend i hi σ]
      congr 2
      omega
    rw [h1]
    exact hK₂ i hi σ K hKK2

theorem exists_GEv_of_vertexExh {ξ : ℤ → Step} (hV : VertexExh ξ) (r : ℕ) :
    ∃ K₁ : ℕ, ∀ K, K₁ ≤ K → ξ ∈ GEv K r := by
  induction r with
  | zero => exact exh_zero hV
  | succ r ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    exact exh_succ hV hK₁

/-- On `VertexExh`, the whole-plane map exists and its balls are the window balls. -/
theorem ballOfPlane_eq_some_of_vertexExh {ξ : ℤ → Step} (hV : VertexExh ξ) :
    ∃ x, ballOfPlane ξ 0 = some x ∧ ∃ K : ℕ → ℕ, ∀ r, ξ ∈ GEv (K r) r ∧ x.ball r = BFun (K r) r ξ := by
  choose K hK using fun r => exists_GEv_of_vertexExh hV r
  obtain ⟨x, hx, hb⟩ := ballOfPlane_eq_some_of_GEv ξ (fun r => K r) (fun r => hK r (K r) le_rfl)
  exact ⟨x, hx, fun r => K r, fun r => ⟨hK r _ le_rfl, hb r⟩⟩

theorem monotone_GEv (r : ℕ) : Monotone (fun K => GEv K r) := by
  intro K K' hKK' ξ hξ
  exact (gev_mono ξ hKK' hξ).1

/-- If `VertexExh` holds almost surely, `P(G_{K,r}) → 1`. -/
theorem tendsto_measure_GEv {μ : Measure (ℤ → Step)} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ ξ ∂μ, VertexExh ξ) (r : ℕ) :
    Tendsto (fun K => μ (GEv K r)) atTop (nhds 1) := by
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) (monotone_GEv r)
  have h2 : μ (⋃ K, GEv K r) = 1 := by
    have : ∀ᵐ ξ ∂μ, ξ ∈ ⋃ K, GEv K r := by
      filter_upwards [hae] with ξ hξ
      obtain ⟨K₁, hK₁⟩ := exists_GEv_of_vertexExh hξ r
      exact Set.mem_iUnion.2 ⟨K₁, hK₁ K₁ le_rfl⟩
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun K => measurableSet_GEv K r)).1
      (ae_iff.1 this)
  rwa [h2] at h1

end Internal.LocalLimit.Ball

end BipolarBusemann

end
