/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37Prod

/-!
# Prop 3.7, geometry, step 6: monotonicity of `F_k`, walk part (packet G5b; S37.3)

For `k ≤ K` let `n = T_{m_k}`, `ζ' = θ_n ζ = qFut ζ k` and `z = Ẑ(n)`.  Then
`T_{m_K} = n + N'` exactly when `N'` is the largest `c` with `c = 0` or `c` a cut time of `ζ'` and
`-K ≤ z.2 + R̂'(c)` (`qT_add_iff`), so (`qFut_add`, `ZwalkN_qT_add`)
`θ_{T_{m_K}} ζ = θ_{N'} ζ'` and `Ẑ(T_{m_K}) = z + Ẑ'(N')`.  Hence `(qFut ζ K, Ẑ(T_{m_K}))` is
a measurable function `qPsi1 K` of `(qFut ζ k, Ẑ(T_{m_k}))` (`qPsi1_eq`, `measurable_qPsi1`):
the walk part of `F_K ≤ F_k`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk

/-- Deterministic characterisation of `T_{m_K}` in terms of the shifted walk past `T_{m_k}`. -/
theorem qT_add_iff {ζ : ℕ → Step} {k K : ℕ} (hk : 1 ≤ k) (hKk : k ≤ K)
    (hmono : StrictMono (qCutTime ζ))
    (hmem : ∀ m, qCut ζ (qCutTime ζ (m + 1)))
    (hrange : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n)
    (hτk : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(k : ℤ))
    (hmk : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k)
    (hτK : ∃ n, 1 ≤ n ∧ (ZwalkN ζ n).2 = -(K : ℤ))
    (hmK : BddAbove {m | qCutTime ζ m ≤ qTauR ζ K} ∧ qCutTime ζ (qMk ζ K) ≤ qTauR ζ K)
    (N' : ℕ) :
    qT ζ K = qT ζ k + N' ↔
      (N' = 0 ∨ qCut (shiftN (qT ζ k) ζ) N') ∧
        -(K : ℤ) ≤ (ZwalkN ζ (qT ζ k)).2 + (ZwalkN (shiftN (qT ζ k) ζ) N').2 ∧
        ∀ c, qCut (shiftN (qT ζ k) ζ) c →
          -(K : ℤ) ≤ (ZwalkN ζ (qT ζ k)).2 + (ZwalkN (shiftN (qT ζ k) ζ) c).2 → c ≤ N' := by
  have hk1 : 1 ≤ K := le_trans hk hKk
  obtain ⟨hn, hRn, hmaxn⟩ := (qT_eq_iff_max hk hmono hmem hrange hτk hmk (n := qT ζ k)).mp rfl
  set n := qT ζ k with hndef
  have hA : ζ ∈ quadA n := by
    rcases hn with h0 | hc
    · rw [h0]; exact quadA_zero ζ
    · exact hc.2.1
  have hshift : ∀ i, ZwalkN ζ (n + i) = ZwalkN ζ n + ZwalkN (shiftN n ζ) i :=
    fun i => ZwalkN_add_shiftN ζ n i
  have hRk : (k : ℤ) ≤ K := by exact_mod_cast hKk
  rw [qT_eq_iff_max hk1 hmono hmem hrange hτK hmK (n := n + N')]
  constructor
  · rintro ⟨hc, hR, hmax⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos N' with h0 | hpos
      · exact Or.inl h0
      · right
        rcases hc with h | hc
        · omega
        · exact (qCut_add_iff hpos hA).1 hc
    · rw [hshift] at hR; simpa using hR
    · intro c hc hRc
      have hc1 : 1 ≤ c := hc.1
      have h1 : qCut ζ (n + c) := (qCut_add_iff hc1 hA).2 hc
      have h2 : -(K : ℤ) ≤ (ZwalkN ζ (n + c)).2 := by rw [hshift]; simpa using hRc
      have := hmax _ h1 h2
      omega
  · rintro ⟨hc, hR, hmax⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hc with h0 | hc
      · subst h0
        simpa using hn
      · right
        rcases Nat.eq_zero_or_pos N' with h0 | hpos
        · subst h0; exact absurd hc.1 (by omega)
        · exact (qCut_add_iff hpos hA).2 hc
    · rw [hshift]; simpa using hR
    · intro c hcc hRc
      by_cases hcn : c ≤ n
      · omega
      · obtain ⟨i, rfl⟩ : ∃ i, c = n + i := ⟨c - n, by omega⟩
        have hi : 1 ≤ i := by omega
        have h1 : qCut (shiftN n ζ) i := (qCut_add_iff hi hA).1 hcc
        have h2 : -(K : ℤ) ≤ (ZwalkN ζ n).2 + (ZwalkN (shiftN n ζ) i).2 := by
          rw [hshift] at hRc; simpa using hRc
        have := hmax i h1 h2
        omega

/-- The shift index `N' = T_{m_K} - T_{m_k}` as a function of the shifted walk and `Ẑ(T_{m_k})`. -/
def qNsel (K : ℕ) (ψ : (ℕ → Step) × (ℤ × ℤ)) : ℕ :=
  sSup {c | (c = 0 ∨ qCut ψ.1 c) ∧ -(K : ℤ) ≤ ψ.2.2 + (ZwalkN ψ.1 c).2}

/-- The map `(θ_{T_{m_k}} ζ, Ẑ(T_{m_k})) ↦ (θ_{T_{m_K}} ζ, Ẑ(T_{m_K}))`. -/
def qPsi1 (K : ℕ) (ψ : (ℕ → Step) × (ℤ × ℤ)) : (ℕ → Step) × (ℤ × ℤ) :=
  (shiftN (qNsel K ψ) ψ.1, ψ.2 + ZwalkN ψ.1 (qNsel K ψ))

theorem measurable_qNsel (K : ℕ) : Measurable (qNsel K) := by
  unfold qNsel
  refine measurable_sSup_nat_set (P := fun c => {ψ : (ℕ → Step) × (ℤ × ℤ) |
    (c = 0 ∨ qCut ψ.1 c) ∧ -(K : ℤ) ≤ ψ.2.2 + (ZwalkN ψ.1 c).2}) fun c => ?_
  have h1 : MeasurableSet {ψ : (ℕ → Step) × (ℤ × ℤ) | c = 0 ∨ qCut ψ.1 c} := by
    by_cases h : c = 0
    · simp [h]
    · simp only [h, false_or]
      exact (measurableSet_qCut c).preimage measurable_fst
  have h2 : MeasurableSet {ψ : (ℕ → Step) × (ℤ × ℤ) | -(K : ℤ) ≤ ψ.2.2 + (ZwalkN ψ.1 c).2} :=
    measurableSet_le measurable_const
      ((measurable_snd.comp measurable_snd).add ((measurable_snd.comp (measurable_ZwalkN_p37 c)).comp measurable_fst))
  exact h1.inter h2

theorem measurable_qPsi1 (K : ℕ) : Measurable (qPsi1 K) := by
  unfold qPsi1
  refine Measurable.prodMk ?_ ?_
  · have : Measurable fun p : ℕ × ((ℕ → Step) × (ℤ × ℤ)) => shiftN p.1 p.2.1 :=
      measurable_from_prod_countable_right fun n => (measurable_shiftN n).comp measurable_fst
    exact this.comp ((measurable_qNsel K).prodMk measurable_id)
  · have : Measurable fun p : ℕ × ((ℕ → Step) × (ℤ × ℤ)) => p.2.2 + ZwalkN p.2.1 p.1 :=
      measurable_from_prod_countable_right fun n =>
        (measurable_snd (α := (ℕ → Step)) (β := (ℤ × ℤ))).add
          ((measurable_ZwalkN_p37 n).comp (measurable_fst (α := (ℕ → Step)) (β := (ℤ × ℤ))))
    exact this.comp ((measurable_qNsel K).prodMk measurable_id)

/-- **Walk part of `F_K ≤ F_k`.**  Almost surely, for `1 ≤ k ≤ K`,
`(θ_{T_{m_K}} ζ, Ẑ(T_{m_K})) = qPsi1 K (θ_{T_{m_k}} ζ, Ẑ(T_{m_k}))`. -/
theorem qPsi1_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ k K : ℕ, 1 ≤ k → k ≤ K →
      (qFut ζ K, ZwalkN ζ (qT ζ K)) = qPsi1 K (qFut ζ k, ZwalkN ζ (qT ζ k)) := by
  filter_upwards [ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ, ae_qCutTime_range W hμ,
    ae_tauR_finite W hμ, ae_qMk W hμ] with ζ hmono hmem hrange hτ hMk k K hk hKk
  have hk1 : 1 ≤ K := le_trans hk hKk
  have hmk : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k :=
    ⟨(hMk.1 k hk).1, (hMk.1 k hk).2.1⟩
  have hmK : BddAbove {m | qCutTime ζ m ≤ qTauR ζ K} ∧ qCutTime ζ (qMk ζ K) ≤ qTauR ζ K :=
    ⟨(hMk.1 K hk1).1, (hMk.1 K hk1).2.1⟩
  have hrange' : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n := fun n hn => (hrange n).1 hn
  have key := qT_add_iff hk hKk hmono (fun m => hmem m) hrange' (hτ k hk) hmk (hτ K hk1) hmK
  set n := qT ζ k
  -- `qT ζ K ≥ n`
  have hle : n ≤ qT ζ K := by
    obtain ⟨hn, hRn, -⟩ := (qT_eq_iff_max hk1 hmono (fun m => hmem m) hrange' (hτ K hk1) hmK
      (n := qT ζ K)).mp rfl
    obtain ⟨hn0, hRn0, -⟩ := (qT_eq_iff_max hk hmono (fun m => hmem m) hrange' (hτ k hk) hmk
      (n := n)).mp rfl
    have := (qT_eq_iff_max hk1 hmono (fun m => hmem m) hrange' (hτ K hk1) hmK
      (n := qT ζ K)).mp rfl
    obtain ⟨-, -, hmx⟩ := this
    rcases hn0 with h0 | hc
    · omega
    · exact hmx n hc (by have : (k : ℤ) ≤ K := by exact_mod_cast hKk
                         omega)
  obtain ⟨N', hN'⟩ : ∃ N', qT ζ K = n + N' := ⟨qT ζ K - n, by omega⟩
  have hchar := (key N').mp hN'
  have hsel : qNsel K (qFut ζ k, ZwalkN ζ n) = N' := by
    unfold qNsel
    refine IsGreatest.csSup_eq ⟨⟨hchar.1, hchar.2.1⟩, fun c hc => ?_⟩
    rcases hc.1 with h0 | hcc
    · omega
    · exact hchar.2.2 c hcc hc.2
  unfold qPsi1
  rw [hsel]
  refine Prod.ext ?_ ?_
  · show qFut ζ K = shiftN N' (shiftN n ζ)
    unfold qFut
    rw [hN', BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312.shiftN_shiftN]
  · show ZwalkN ζ (qT ζ K) = ZwalkN ζ n + ZwalkN (shiftN n ζ) N'
    rw [hN', ZwalkN_add_shiftN]

end BipolarBusemann.Internal.Quadrant

end
