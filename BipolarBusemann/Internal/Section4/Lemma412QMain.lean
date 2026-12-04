module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma412QSlice
public import BipolarBusemann.Internal.Section4.Lemma412Main
public import BipolarBusemann.Internal.Section4.Lemma412Prod

/-!
# `HQuadCompare` (packet T6bF-2), part 5: the almost sure statement

`sliceH_hat_eq_of_data`: deterministic assembly from the data of `ae_qGeodY_hat` at `k - 1` and `k`.
`ae_sliceH_hat_eq`: almost surely under `W.lawZ`, for every `k ≥ 1`,
`sliceH left X (shiftSeq ξ 0) k = sliceH left X (Zhat (shiftSeq ξ 0)) k`.
`hQuadCompare`: the statement `HQuadCompare W xdp left` of `Lemma412Main` (under the one-sided law).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step}

theorem sliceH_hat_eq_of_data (hc : CmpCtx ξ 0) (hg : BeadGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))))
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i true))
    (left : Bool) (X : XDPKind) {k : ℕ} (hk : 1 ≤ k)
    {a a' : UsedHP (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))} {q q' : ℕ → ℕ}
    (ha : HatReach ξ 0 a) (hta : HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1)
    (ha' : HatReach ξ 0 a') (hta' : HasOut (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a'.1)
    (hq : IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a.1 q)
    (hq' : IsQMostGeodesic left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) a'.1 q')
    (hQ : qGeodY left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (k - 1) = some q)
    (hQ' : qGeodY left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k = some q')
    (hH : qGeodY left X (shiftSeq ξ 0) (k - 1) = some (fun i => hatEdgeId ξ 0 (q i)))
    (hH' : qGeodY left X (shiftSeq ξ 0) k = some (fun i => hatEdgeId ξ 0 (q' i))) :
    sliceH left X (shiftSeq ξ 0) k = sliceH left X (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k := by
  have hact : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q t) := fun t => (hq.1.2.1 t).1
  have hact' : ∀ t, IsActiveEdge (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (q' t) := fun t => (hq'.1.2.1 t).1
  have hco : coalescence? (fun i => hatEdgeId ξ 0 (q i)) (fun i => hatEdgeId ξ 0 (q' i)) = coalescence? q q' := by
    refine coalescence_congr (fun a b => ⟨fun h t => ?_, fun h t => ?_⟩)
    · exact hatEdgeId_inj ξ 0 hc (hact _) (hact' _) (h t)
    · exact congrArg _ (h t)
  have hreg := slice_region_iff hc hg hout left X ha hta ha' hta' hq hq'
  simp only [sliceH, hk, ↓reduceIte, hH, hH', hQ, hQ', Option.bind_some]
  rw [hco]
  cases hθ : coalescence? q q' with
  | none => rfl
  | some θ =>
    simp only [Option.bind_some]
    exact sliceMap_hat_eq hc hg hact hact' hreg (fun f' hf' => by
      obtain ⟨⟨x, -, hf⟩, -⟩ := hf'
      exact bdLeak_between_side hf)

/-- **Almost surely the slices `H_k` of `M_{0,∞}` and of the quadrant `M̂_{0,∞}` agree.** -/
theorem ae_sliceH_hat_eq (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, 1 ≤ k →
      sliceH left X (shiftSeq ξ 0) k = sliceH left X (Zhat (shiftSeq ξ 0)) k := by
  filter_upwards [cmpCtx_zero_ae W, ae_beadGood_hat_zero W, ae_hat_hasOut_used_zero W,
    ae_qGeodY_hat W X left] with ξ hc hg hho hgeo k hk
  obtain ⟨a, q, ha, hta, -, -, hq, hQ, hH⟩ := hgeo (k - 1)
  obtain ⟨a', q', ha', hta', -, -, hq', hQ', hH'⟩ := hgeo k
  exact sliceH_hat_eq_of_data hc hg (fun i => hho (usedEnd ξ 0 i true)) left X hk ha hta ha' hta' hq hq'
    hQ hQ' hH hH'

/-- **`HQuadCompare`**: the comparison of the `H` slices of `M_{0,∞}` and of the quadrant map `M̂_{0,∞}`
(Lemma 4.2 for `y_k`). -/
theorem hQuadCompare (W : Weights) (xdp : XDPKind) (left : Bool) : HQuadCompare W xdp left := by
  refine ae_lawN_of_ae_lawZ_shift0 W ?_
  filter_upwards [ae_sliceH_hat_eq W xdp left] with ξ h k
  exact h k k.pos

end BipolarBusemann.Internal.Section4

end
