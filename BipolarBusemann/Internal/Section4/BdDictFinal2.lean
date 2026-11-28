module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictFinal
public import BipolarBusemann.Internal.Section4.BdCoreAe
public import BipolarBusemann.Internal.Section4.BdDictLaw
public import BipolarBusemann.Internal.Section4.BdLeakAe
public import BipolarBusemann.Internal.Section4.BdLeakMain
public import BipolarBusemann.Internal.Section4.CompareAe

/-!
# C3a final assembly (packet BD-CORE)

Unconditional `noLeak_hat` and the almost sure versions of the barrier equality and the no-leak property over
the `τ_k` and at `n = 0`; existence and uniqueness of the q-most geodesic at every vertex of every `M̂_{τ_k}`
(`ae_existsUnique_reach`), and at the vertices `x_k`, `y_k`, `z_k` (`ae_existsUnique_xk`, `_yk`, `_zk`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

/-- Every vertex of the quadrant map `ẑ` (`n = τ_k`) has an out-edge. -/
theorem ae_hat_hasOut_used_tau (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n → ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))),
      HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1 := by
  rw [ae_all_iff]
  intro k
  have hae := bd_aemeasurable_hat_tau W k
  have h := ae_no_sink W (law_hat_tau_isQuadrantLaw W k)
  have h' := ae_of_ae_map hae h
  filter_upwards [h'] with ξ hξ n hn a
  obtain ⟨i, σ, hiσ⟩ := a.2
  have : (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ) = (n : ℤ) := by simp [hn]
  have hξ' := hξ
  rw [this] at hξ'
  exact hξ' _ ⟨i, by rw [← hiσ]; exact canon_endId_lt i i le_rfl σ⟩

/-- The same at `n = 0`. -/
theorem ae_hat_hasOut_used_zero (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    ∀ a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))), HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 := by
  have h := ae_no_sink W (zl_br1_isQuadrantLaw W)
  have h' := ae_of_ae_map (zl_aemeasurable_Zhat_shift W) h
  filter_upwards [h'] with ξ hξ a
  obtain ⟨i, σ, hiσ⟩ := a.2
  exact hξ _ ⟨i, by rw [← hiσ]; exact canon_endId_lt i i le_rfl σ⟩

variable {ξ : ℤ → Step} {n : ℕ}

/-- **Unconditional `noLeak_hat`** (G2, with the barrier equality discharged). -/
theorem noLeak_hat (hc : CmpCtx ξ n) (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ))))
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true))
    (left : Bool) (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : HatReach ξ n a)
    (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1) :
    ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
      ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
        hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
          (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
        e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
          (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left) :=
  noLeak_hat_of_barrier hc hg left X a (barrier_hat_eq hc hout left a ha ht)

/-- Almost surely, the barrier equality holds for every reachable `a`, over every `τ_k`. -/
theorem ae_barrier_hat_eq_tau (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n → ∀ (left : Bool) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))),
      HatReach ξ n a →
      barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 =
        hatEdgeId ξ n '' barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1 := by
  filter_upwards [cmpCtx_ae W, ae_hat_hasOut_used_tau W] with ξ hcmp hho k n hn left a ha
  exact barrier_hat_eq (hcmp k n hn) (fun i => hho k n hn (usedEnd ξ n i true)) left a ha
    (hho k n hn a)

/-- The same at `n = 0`. -/
theorem ae_barrier_hat_eq_zero (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (left : Bool)
    (a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))), HatReach ξ 0 a →
      barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ 0 a).1 =
        hatEdgeId ξ 0 '' barEdges left (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 := by
  filter_upwards [cmpCtx_zero_ae W, ae_hat_hasOut_used_zero W] with ξ hc hho left a ha
  exact barrier_hat_eq hc (fun i => hho (usedEnd ξ 0 i true)) left a ha (hho a)

/-- Unconditional almost sure no-leak property over the `τ_k`. -/
theorem ae_noLeak_hat_tau (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n →
      ∀ (left : Bool) (X : XDPKind) (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))), HatReach ξ n a →
        ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ (n : ℤ))) a.1 q →
          ∀ e, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e →
            hatEdgeId ξ n e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ n '' Set.range q)
              (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1) (!left) →
            e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q)
              (barEdges left (Zhat (shiftSeq ξ (n : ℤ))) a.1) (!left) := by
  filter_upwards [ae_noLeak_hat_tau_of_barrier W, ae_barrier_hat_eq_tau W] with ξ h hb k n hn left X a ha
  exact h k n hn left X a (hb k n hn left a ha)

/-- Unconditional almost sure no-leak property at `n = 0`. -/
theorem ae_noLeak_hat_zero (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (left : Bool) (X : XDPKind)
    (a : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))), HatReach ξ 0 a →
      ∀ q : ℕ → ℕ, IsInfGeodesic X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q →
        ∀ e, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) e →
          hatEdgeId ξ 0 e ∈ BetweenEdgesHalf (shiftSeq ξ 0) (hatEdgeId ξ 0 '' Set.range q)
            (barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ 0 a).1) (!left) →
          e ∈ BetweenEdgesHalf (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (Set.range q)
            (barEdges left (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1) (!left) := by
  filter_upwards [ae_noLeak_hat_zero_of_barrier W, ae_barrier_hat_eq_zero W] with ξ h hb left X a ha
  exact h left X a (hb left a ha)

/-- **Existence and uniqueness of the q-most geodesic at every vertex of every `M̂_{τ_k}`.** -/
theorem ae_existsUnique_reach (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∀ y : ℕ, HatVtx ξ n y →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) y p := by
  filter_upwards [cmpCtx_ae W, ae_qmost_hat_tau W X left, ae_hat_hasOut_used_tau W,
    ae_beadGood_hat_tau W] with ξ hcmp hq hho hbg k n hn y hy
  obtain ⟨a, ha, rfl⟩ := hy
  have hc := hcmp k n hn
  have hB := barrier_hat_eq hc (fun i => hho k n hn (usedEnd ξ n i true)) left a ha (hho k n hn a)
  exact existsUnique_half_of_hat hc left X a ha hB
    (noLeak_hat_of_barrier hc (hbg k n hn) left X a hB) (hq k n hn a.1)

/-- The same at `n = 0`. -/
theorem ae_existsUnique_reach_zero (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ y : ℕ, HatVtx ξ 0 y →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) y p := by
  filter_upwards [cmpCtx_zero_ae W, ae_qmost_hat_zero W X left, ae_hat_hasOut_used_zero W,
    ae_beadGood_hat_zero W] with ξ hc hq hho hbg y hy
  obtain ⟨a, ha, rfl⟩ := hy
  have hB := barrier_hat_eq hc (fun i => hho (usedEnd ξ 0 i true)) left a ha (hho a)
  exact existsUnique_half_of_hat hc left X a ha hB
    (noLeak_hat_of_barrier hc hbg left X a hB) (hq a.1)

theorem ae_existsUnique_xk (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (x : ℕ), xk (shiftSeq ξ 0) k = some x →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) x p := by
  filter_upwards [ae_existsUnique_reach W X left, cmpCtx_ae W, ae_tauK_isSome W] with ξ hr hcmp htau k x hx
  obtain ⟨n, hn⟩ := htau k
  exact hr k n hn x (hatVtx_xk (hcmp k n hn) hn hx)

theorem ae_existsUnique_yk (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℕ) (y : ℕ), yVtx (shiftSeq ξ 0) k = some y →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) y p := by
  filter_upwards [ae_existsUnique_reach_zero W X left, cmpCtx_zero_ae W] with ξ hr hc k y hy
  exact hr y (hatVtx_yVtx hc hy)

theorem ae_existsUnique_zk (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℕ) (z : ℕ), zVtx (shiftSeq ξ 0) k = some z →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) z p := by
  filter_upwards [ae_existsUnique_reach W X left, cmpCtx_ae W, ae_tauK_isSome W] with ξ hr hcmp htau k z hz
  obtain ⟨n, hn⟩ := htau (-1)
  exact hr (-1) n hn z (hatVtx_zVtx (hcmp (-1) n hn) hn hz)

end BipolarBusemann.Internal.Section4

end
