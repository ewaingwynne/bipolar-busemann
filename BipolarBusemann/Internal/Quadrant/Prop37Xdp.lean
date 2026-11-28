/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37XdpAdd
public import BipolarBusemann.Internal.Quadrant.Prop37Filt

/-!
# Prop 3.7, XDP monotonicity, step 3: `F_K ≤ F_k` (packet G5c)

* `qPsi2 X K`: the measurable function with `hfun X (qPast ζ K) = qPsi2 X K (qPhi (hfun X) k ζ)` a.s.
  (`ae_hfun_qPsi2`): `hfun_add` (XDP additivity over the cut vertex of `T_{m_k}`, via the shift-bead
  lemma) with `N' = T_{m_K} - T_{m_k}` read off the shifted walk.
* `qPhi2 X K`: the measurable map `qPhi (hfun X) k ↦ qPhi (hfun X) K`; `ae_qPhi_eq`: the a.s. identity.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Classical
open MeasureTheory

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

local instance : Nonempty Step := ⟨Step.east⟩

/-- A.s., `T_{m_K} = T_{m_k} + N'` with `N'` read off the shifted walk, and `N'` is `0` or a cut time of
the shifted walk; `T_{m_k}` is `0` or a cut time. -/
theorem ae_qT_add (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, ∀ k K : ℕ, 1 ≤ k → k ≤ K →
      qT ζ K = qT ζ k + qNsel K (qFut ζ k, ZwalkN ζ (qT ζ k)) ∧
      (qNsel K (qFut ζ k, ZwalkN ζ (qT ζ k)) = 0 ∨
        qCut (qFut ζ k) (qNsel K (qFut ζ k, ZwalkN ζ (qT ζ k)))) ∧
      (qT ζ k = 0 ∨ qCut ζ (qT ζ k)) := by
  filter_upwards [ae_qCutTime_strictMono W hμ, ae_qCutTime_mem W hμ, ae_qCutTime_range W hμ,
    ae_tauR_finite W hμ, ae_qMk W hμ] with ζ hmono hmem hrange hτ hMk k K hk hKk
  have hk1 : 1 ≤ K := le_trans hk hKk
  have hmk : BddAbove {m | qCutTime ζ m ≤ qTauR ζ k} ∧ qCutTime ζ (qMk ζ k) ≤ qTauR ζ k :=
    ⟨(hMk.1 k hk).1, (hMk.1 k hk).2.1⟩
  have hmK : BddAbove {m | qCutTime ζ m ≤ qTauR ζ K} ∧ qCutTime ζ (qMk ζ K) ≤ qTauR ζ K :=
    ⟨(hMk.1 K hk1).1, (hMk.1 K hk1).2.1⟩
  have hrange' : ∀ n, qCut ζ n → ∃ m, qCutTime ζ (m + 1) = n := fun n hn => (hrange n).1 hn
  have key := qT_add_iff hk hKk hmono (fun m => hmem m) hrange' (hτ k hk) hmk (hτ K hk1) hmK
  have hn := (qT_eq_iff_max hk hmono (fun m => hmem m) hrange' (hτ k hk) hmk
    (n := qT ζ k)).mp rfl
  set n := qT ζ k
  have hle : n ≤ qT ζ K := by
    obtain ⟨-, -, hmx⟩ := (qT_eq_iff_max hk1 hmono (fun m => hmem m) hrange' (hτ K hk1) hmK
      (n := qT ζ K)).mp rfl
    rcases hn.1 with h0 | hc
    · omega
    · exact hmx n hc (by have : (k : ℤ) ≤ K := by exact_mod_cast hKk
                         have := hn.2.1
                         omega)
  obtain ⟨N', hN'⟩ : ∃ N', qT ζ K = n + N' := ⟨qT ζ K - n, by omega⟩
  have hchar := (key N').mp hN'
  have hsel : qNsel K (qFut ζ k, ZwalkN ζ n) = N' := by
    unfold qNsel
    refine IsGreatest.csSup_eq ⟨⟨hchar.1, hchar.2.1⟩, fun c hc => ?_⟩
    rcases hc.1 with h0 | hcc
    · omega
    · exact hchar.2.2 c hcc hc.2
  rw [hsel]
  exact ⟨hN', hchar.1, hn.1⟩

/-- The `ℕ`-valued component of `F_K` as a function of the generating variable of `F_k`. -/
def qPsi2 (X : XDPKind) (K : ℕ) (p : (ℕ → Step) × (ℤ × ℤ) × ℕ) : ℕ :=
  if qNsel K (p.1, p.2.1) = 0 then p.2.2
  else (p.2.2 - 1) + hfun X (Regen.seg p.1 0 (qNsel K (p.1, p.2.1)))

theorem measurable_hfun_seg (X : XDPKind) (N : ℕ) :
    Measurable fun ζ : ℕ → Step => hfun X (Regen.seg ζ 0 N) := by
  let _ : MeasurableSpace (List Step) := ⊤
  have h : Measurable fun ζ : ℕ → Step => Regen.seg ζ 0 N := by
    refine measurable_to_countable' fun u => ?_
    exact Regen.measurableSet_seg_eq 0 N u
  exact (measurable_from_top (f := hfun X)).comp h

theorem measurable_qPsi2 (X : XDPKind) (K : ℕ) : Measurable (qPsi2 X K) := by
  have hg : ∀ N : ℕ, Measurable fun p : (ℕ → Step) × (ℤ × ℤ) × ℕ =>
      if N = 0 then p.2.2 else (p.2.2 - 1) + hfun X (Regen.seg p.1 0 N) := by
    intro N
    by_cases hN : N = 0
    · simp only [hN, ↓reduceIte]; exact measurable_snd.comp measurable_snd
    · simp only [hN, ↓reduceIte]
      exact ((measurable_from_top (f := fun a : ℕ => a - 1)).comp
        (measurable_snd.comp measurable_snd)).add ((measurable_hfun_seg X N).comp measurable_fst)
  have hN : Measurable fun p : (ℕ → Step) × (ℤ × ℤ) × ℕ => qNsel K (p.1, p.2.1) :=
    (measurable_qNsel K).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact measurable_comp_nat hN hg

/-- The map `qPhi (hfun X) k ↦ qPhi (hfun X) K` (as a function of the generating variable). -/
def qPhi2 (X : XDPKind) (K : ℕ) (p : (ℕ → Step) × (ℤ × ℤ) × ℕ) : (ℕ → Step) × (ℤ × ℤ) × ℕ :=
  ((qPsi1 K (p.1, p.2.1)).1, (qPsi1 K (p.1, p.2.1)).2, qPsi2 X K p)

theorem measurable_qPhi2 (X : XDPKind) (K : ℕ) : Measurable (qPhi2 X K) := by
  have h1 : Measurable fun p : (ℕ → Step) × (ℤ × ℤ) × ℕ => qPsi1 K (p.1, p.2.1) :=
    (measurable_qPsi1 K).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact h1.fst.prodMk (h1.snd.prodMk (measurable_qPsi2 X K))

/-- **XDP part of `F_K ≤ F_k`** (almost surely, for `1 ≤ k ≤ K`):
`hfun X (qPast ζ K) = qPsi2 X K (qPhi (hfun X) k ζ)`. -/
theorem ae_hfun_qPsi2 (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (X : XDPKind) :
    ∀ᵐ ζ ∂μ, ∀ k K : ℕ, 1 ≤ k → k ≤ K →
      hfun X (qPast ζ K) = qPsi2 X K (qPhi (hfun X) k ζ) := by
  filter_upwards [ae_beadGood W hμ, ae_qT_add W hμ] with ζ hg hT k K hk hKk
  obtain ⟨hTK, hN', hn⟩ := hT k K hk hKk
  unfold qPsi2 qPhi
  simp only
  by_cases h0 : qNsel K (qFut ζ k, ZwalkN ζ (qT ζ k)) = 0
  · simp only [h0, ↓reduceIte]
    unfold qPast
    rw [hTK, h0, add_zero]
  · simp only [h0, ↓reduceIte]
    have h1 : qCut (qFut ζ k) (qNsel K (qFut ζ k, ZwalkN ζ (qT ζ k))) := hN'.resolve_left h0
    unfold qPast
    rw [hTK]
    exact hfun_add hg X hn h1

/-- **Walk and XDP parts together**: almost surely, `qPhi (hfun X) K = qPhi2 X K (qPhi (hfun X) k)`. -/
theorem ae_qPhi_eq (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) (X : XDPKind) :
    ∀ᵐ ζ ∂μ, ∀ k K : ℕ, 1 ≤ k → k ≤ K →
      qPhi (hfun X) K ζ = qPhi2 X K (qPhi (hfun X) k ζ) := by
  filter_upwards [ae_hfun_qPsi2 W hμ X, qPsi1_eq W hμ] with ζ h2 h1 k K hk hKk
  have := h1 k K hk hKk
  unfold qPhi2 qPhi at *
  simp only at *
  rw [← this, h2 k K hk hKk]

end BipolarBusemann.Internal.Quadrant

end
