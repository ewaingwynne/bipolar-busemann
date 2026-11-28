module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallExhaust

/-!
# Interior balls around an arbitrary plane root (packet BH2)

`VertexExh ξ` implies that, around any edge `λ_root`, the radius-`r` ball of the stage `m_{a,a+k}` has all its
vertices off the outer cycle, for suitable `a`, `k` (`exists_gsat`), and then for every larger stage
(`gsat_mono`).  This is `exists_GEv_of_vertexExh` for a root other than `λ_0` and without the symmetric window.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball

/-- The radius-`r` ball of the stage `m_{a,a+k}` around the tail dart of `λ_root` is off the outer cycle. -/
def GSat (ξ : ℤ → Step) (root : ℤ) (r : ℕ) (a : ℤ) (k : ℕ) : Prop :=
  ∃ h : (root - a).toNat ≤ k, a ≤ root ∧
    GS (stage ξ a k) (good_stage ξ a k) (rootFin (shiftSeq ξ a) k (root - a).toNat h) r

theorem gsat_mono {ξ : ℤ → Step} {root : ℤ} {r : ℕ} {a a' : ℤ} {k k' : ℕ} (hG : GSat ξ root r a k)
    (h : a' ≤ a) (hk : a + k ≤ a' + k') : GSat ξ root r a' k' := by
  obtain ⟨ht, hra, hG⟩ := hG
  obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end ξ h hk
  have ht' : (root - a').toNat ≤ k' := by omega
  refine ⟨ht', by omega, ?_⟩
  have hroot : (rootFin (shiftSeq ξ a') k' (root - a').toNat ht').1 =
      pD π (rootFin (shiftSeq ξ a) k (root - a).toNat ht).1 := by
    show 2 * lamId (shiftSeq ξ a') (root - a').toNat = pD π (2 * lamId (shiftSeq ξ a) (root - a).toNat)
    rw [pD_fwd, hlam _ ht]
    congr 2
    omega
  exact gs_of_loc (good_stage ξ a k) (good_stage ξ a' k') hL _ _ hroot r hG

theorem root_vt_gen (ξ : ℤ → Step) (a : ℤ) {k t : ℕ} (h : t ≤ k) :
    (stage ξ a k).vt (rootFin (shiftSeq ξ a) k t h).1 = endId (shiftSeq ξ a) t false := by
  rw [endId_eq_edge_ends (shiftSeq ξ a) h false]
  show (stageN (shiftSeq ξ a) k).vt (2 * lamId (shiftSeq ξ a) t) = _
  rw [vt_fwd]; simp

theorem exists_gsat_zero {ξ : ℤ → Step} (hV : VertexExh ξ) (root : ℤ) :
    ∃ (a : ℤ) (k : ℕ), GSat ξ root 0 a k := by
  obtain ⟨a₀, k₀, h1, h2, h3⟩ := hV root false
  have ht : (root - a₀).toNat ≤ k₀ := by omega
  refine ⟨a₀, k₀, ht, h1, ?_⟩
  intro d hd
  have hd' : (kmapCM (stage ξ a₀ k₀) (good_stage ξ _ _)).rot.SameCycle
      (rootFin (shiftSeq ξ a₀) k₀ (root - a₀).toNat ht) d := hd
  rw [← Good.vt_sameCycle (good_stage ξ _ _) hd', root_vt_gen]
  exact h3

/-- Interiority of an endpoint, uniformly for all larger stages. -/
theorem exists_int_point {ξ : ℤ → Step} (hV : VertexExh ξ) (t : ℤ) (σ : Bool) :
    ∃ A B : ℤ, ∀ (a : ℤ) (k : ℕ), a ≤ A → B ≤ a + k →
      IntV (stage ξ a k) (endId (shiftSeq ξ a) (t - a).toNat σ) := by
  obtain ⟨a₀, k₀, h1, h2, h3⟩ := hV t σ
  refine ⟨a₀, a₀ + k₀, fun a k ha hb => ?_⟩
  have := intV_stage_mono ξ (a := a₀) (a' := a) (k := k₀) (k' := k) ha (by omega)
    (t := (t - a₀).toNat) (by omega) σ h3
  have e : (a₀ - a).toNat + (t - a₀).toNat = (t - a).toNat := by omega
  rw [e] at this
  exact this

theorem exists_int_bound {ξ : ℤ → Step} (hV : VertexExh ξ) (t0 : ℤ) (n : ℕ) :
    ∃ A B : ℤ, ∀ (i : ℕ), i ≤ n → ∀ (σ : Bool) (a : ℤ) (k : ℕ), a ≤ A → B ≤ a + k →
      IntV (stage ξ a k) (endId (shiftSeq ξ a) (t0 + i - a).toNat σ) := by
  induction n with
  | zero =>
    obtain ⟨A1, B1, h1⟩ := exists_int_point hV t0 false
    obtain ⟨A2, B2, h2⟩ := exists_int_point hV t0 true
    refine ⟨min A1 A2, max B1 B2, fun i hi σ a k ha hb => ?_⟩
    obtain rfl : i = 0 := by omega
    cases σ
    · simpa using h1 a k (le_trans ha (min_le_left _ _)) (le_trans (le_max_left _ _) hb)
    · simpa using h2 a k (le_trans ha (min_le_right _ _)) (le_trans (le_max_right _ _) hb)
  | succ n ih =>
    obtain ⟨A0, B0, h0⟩ := ih
    obtain ⟨A1, B1, h1⟩ := exists_int_point hV (t0 + ((n + 1 : ℕ) : ℤ)) false
    obtain ⟨A2, B2, h2⟩ := exists_int_point hV (t0 + ((n + 1 : ℕ) : ℤ)) true
    refine ⟨min A0 (min A1 A2), max B0 (max B1 B2), fun i hi σ a k ha hb => ?_⟩
    by_cases hin : i ≤ n
    · exact h0 i hin σ a k (le_trans ha (min_le_left _ _)) (le_trans (le_max_left _ _) hb)
    · obtain rfl : i = n + 1 := by omega
      cases σ
      · exact h1 a k (le_trans ha (le_trans (min_le_right _ _) (min_le_left _ _)))
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb)
      · exact h2 a k (le_trans ha (le_trans (min_le_right _ _) (min_le_right _ _)))
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb)

theorem gsat_succ {ξ : ℤ → Step} (hV : VertexExh ξ) {root : ℤ} {r : ℕ} {a1 : ℤ} {k1 : ℕ}
    (hG : GSat ξ root r a1 k1) : ∃ (a2 : ℤ) (k2 : ℕ), GSat ξ root (r + 1) a2 k2 := by
  obtain ⟨A, B, hAB⟩ := exists_int_bound hV a1 k1
  set a2 : ℤ := min A a1 with ha2
  set k2 : ℕ := (max B (a1 + k1) - a2).toNat with hk2
  have h12 : a2 ≤ a1 := min_le_right _ _
  have hk12 : a1 + k1 ≤ a2 + k2 := by
    have : a1 + k1 ≤ max B (a1 + k1) := le_max_right _ _
    omega
  have hBk : B ≤ a2 + k2 := by
    have : B ≤ max B (a1 + k1) := le_max_left _ _
    omega
  have hAa : a2 ≤ A := min_le_left _ _
  obtain ⟨ht1, hra1, hG1⟩ := hG
  obtain ⟨ht2, hra2, hG2⟩ := gsat_mono ⟨ht1, hra1, hG1⟩ h12 hk12
  obtain ⟨π, ψ, hL, hinj, hlam, hend⟩ := exists_loc_embed_end ξ h12 hk12
  refine ⟨a2, k2, ⟨ht2, hra2, ?_⟩⟩
  have hroot : (rootFin (shiftSeq ξ a2) k2 (root - a2).toNat ht2).1 =
      pD π (rootFin (shiftSeq ξ a1) k1 (root - a1).toNat ht1).1 := by
    show 2 * lamId (shiftSeq ξ a2) (root - a2).toNat = pD π (2 * lamId (shiftSeq ξ a1) (root - a1).toNat)
    rw [pD_fwd, hlam _ ht1]
    congr 2
    omega
  intro d' hd'
  simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hd'
  rcases hd' with hd' | ⟨e', he', hsc⟩
  · exact hG2 d' hd'
  · rw [reach_image_of_loc (good_stage ξ _ _) (good_stage ξ _ _) hL _ _ hroot r hG1] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have hsc' := Good.vt_sameCycle (good_stage ξ a2 k2) hsc
    rw [← hsc']
    have hev := hG1 e he
    have hlt : e.1 ^^^ 1 < 2 * (stageN (shiftSeq ξ a1) k1).E.length := xor1_lt e.2
    have hpres : ((stageN (shiftSeq ξ a1) k1).edge ((e.1 ^^^ 1) / 2)).missing = false := by
      rw [xor1_div]; exact hev.present (good_stage ξ _ _) rfl e.2
    obtain ⟨i, hi, σ, hvt⟩ := vt_eq_endId (shiftSeq ξ a1) k1 hlt hpres
    have h1 : (stage ξ a2 k2).vt
        ((kRF (stage ξ a2 k2) (good_stage ξ _ _)
          (rootFin (shiftSeq ξ a2) k2 (root - a2).toNat ht2)).edgeInv (locDart hL e)).1 =
        endId (shiftSeq ξ a2) ((a1 - a2).toNat + i) σ := by
      show (stage ξ a2 k2).vt (pD π e.1 ^^^ 1) = _
      have hvt' : (stage ξ a1 k1).vt (e.1 ^^^ 1) = endId (shiftSeq ξ a1) i σ := hvt
      rw [← pD_xor1, vt_pD hL hlt, hvt', ← hend i hi σ]
    rw [h1]
    have := hAB i hi σ a2 k2 hAa hBk
    have e2 : (a1 + (i : ℤ) - a2).toNat = (a1 - a2).toNat + i := by omega
    rw [e2] at this
    exact this

theorem exists_gsat {ξ : ℤ → Step} (hV : VertexExh ξ) (root : ℤ) (r : ℕ) :
    ∃ (a : ℤ) (k : ℕ), GSat ξ root r a k := by
  induction r with
  | zero => exact exists_gsat_zero hV root
  | succ r ih =>
    obtain ⟨a, k, hG⟩ := ih
    exact gsat_succ hV hG

end BipolarBusemann.Internal.Section4

end
