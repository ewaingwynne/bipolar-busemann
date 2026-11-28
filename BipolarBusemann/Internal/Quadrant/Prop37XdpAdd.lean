/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37XdpCut
public import BipolarBusemann.Internal.Quadrant.Prop37Mono

/-!
# Prop 3.7, XDP monotonicity, step 2: additivity of `hfun` over a later cut (packet G5c)

For a good sample path `ζ`, a time `n` which is `0` or a cut time, and `N'` which is `0` or a cut time of
the shifted walk `θ_n ζ`, the time `n + N'` is `0` or a cut time of `ζ`, and (`hfun_add`)
`hfun X (ζ|[0, n+N')) = (hfun X (ζ|[0, n)) - 1) + hfun X ((θ_n ζ)|[0, N'))` if `N' ≠ 0`.  This is the XDP
part of `F_K ≤ F_k`: the shift-bead lemma (`dist_endId_shift`) turns
`XDP(λ̂_0^-, λ̂_{n+N'}^-) = XDP(λ̂_0^-, λ̂_n^-) + XDP(λ̂_n^-, λ̂_{n+N'}^-)` into the shifted statement.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk.Lemma312

theorem seg_zero_eq_nil (ζ : ℕ → Step) : Regen.seg ζ 0 0 = [] := by
  have := Regen.length_seg ζ 0 0
  exact List.length_eq_zero_iff.mp (by simpa using this)

theorem shiftN_zero' (ζ : ℕ → Step) : shiftN 0 ζ = ζ := by
  funext i; simp [shiftN]

/-- The shifted walk of a good walk at a cut time is good. -/
theorem beadGood_shift {ζ : ℕ → Step} (hg : BeadGood ζ) {n : ℕ} (hn : qCut ζ n) :
    BeadGood (shiftN n ζ) := by
  refine ⟨(quadB_iff_shift ζ n).1 hn.2.2, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨b, ⟨hb1, hbA, hbB⟩, hab⟩ := hg.2.exists_gt (n + a)
  obtain ⟨i, rfl⟩ : ∃ i, b = n + i := ⟨b - n, by omega⟩
  have hi : 1 ≤ i := by omega
  refine ⟨i, ?_, by omega⟩
  have := (qCut_add_iff hi hn.2.1).1 ⟨hb1, hbA, hbB⟩
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- **XDP additivity of `hfun`.**  For a good sample path, `n` a cut time (or `0`) and `N' ≠ 0` a cut time
of `θ_n ζ`: `hfun (ζ|[0, n+N')) = (hfun (ζ|[0, n)) - 1) + hfun ((θ_n ζ)|[0, N'))`. -/
theorem hfun_add {ζ : ℕ → Step} (hg : BeadGood ζ) (X : XDPKind) {n N' : ℕ}
    (hn : n = 0 ∨ qCut ζ n) (hN' : qCut (shiftN n ζ) N') :
    hfun X (Regen.seg ζ 0 (n + N')) =
      (hfun X (Regen.seg ζ 0 n) - 1) + hfun X (Regen.seg (shiftN n ζ) 0 N') := by
  rcases hn with rfl | hn
  · rw [seg_zero_eq_nil, hfun_nil, shiftN_zero', zero_add]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', N' = m' + 1 := ⟨N' - 1, by have := hN'.1; omega⟩
    have hcm : IsCut ζ m := ⟨hn.2.1, hn.2.2⟩
    have hgψ := beadGood_shift hg hn
    have hcψ : IsCut (shiftN (m + 1) ζ) m' := ⟨hN'.2.1, hN'.2.2⟩
    have hcN' : qCut ζ (m + 1 + (m' + 1)) := (qCut_add_iff hN'.1 hn.2.1).2 hN'
    have hcN : IsCut ζ (m + m' + 1) := by
      have e : m + 1 + (m' + 1) = (m + m' + 1) + 1 := by omega
      rw [e] at hcN'
      exact ⟨hcN'.2.1, hcN'.2.2⟩
    obtain ⟨hK, hK1, hK2⟩ := hfun_seg_cut hg X hcN
    obtain ⟨hk, hk1, hk2⟩ := hfun_seg_cut hg X hcm
    obtain ⟨h', h'1, h'2⟩ := hfun_seg_cut hgψ X hcψ
    have e : m + 1 + (m' + 1) = (m + m' + 1) + 1 := by omega
    rw [e, hK1, hk1, h'1]
    have hsh := dist_endId_shift hg.1 hn.2.1 hn.2.2 X (m' + 1)
    rw [h'2] at hsh
    obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hg.1 hn.2.1
    have hx : hpNat (hpOf ζ (endId ζ 0 false)) < (stageN ζ m).nv := by
      show endId ζ 0 false < _
      rw [endId_zero_false]; exact zero_lt_nv_stage m
    have hy : (stageN ζ m).nv ≤ hpNat (hpOf ζ (endId ζ ((m + m' + 1) + 1) false)) :=
      nv_le_endId_of_later hg.1 hn.2.1 hn.2.2 hcN.1 (by omega)
    have hadd := xdp_dist_add_cut X hg.1 hUR hz hn.2.2 hx hy
    rw [hK2, hk2, ← e, hsh] at hadd
    have hnat : hK = hk + h' := by
      have : (((hK : ℕ) : ℕ∞) : WithBot ℕ∞) = ((hk : ℕ) : ℕ∞) + ((h' : ℕ) : ℕ∞) := by
        exact_mod_cast hadd
      exact_mod_cast this
    omega

end BipolarBusemann.Internal.Quadrant

end
