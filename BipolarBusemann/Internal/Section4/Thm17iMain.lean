module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17iLen
public import BipolarBusemann.Internal.Section4.Lemma48Main
public import BipolarBusemann.Frozen.Quadrant.sliceG
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Infinite.xk

/-!
# Increments of Busemann functions as slice functionals (packet B10a-pre, conditional)

* `ae_increment_eq_slice_of_lengths` (conditional helper, distinct name from `ae_increment_eq_slice`): if almost
  surely `leftLen G_k = θ_k^-` and `rightLen G_k = θ_k + [k ≥ 1]` (the S17.1 content), then every `U` with
  `BusemannAlong` has `U k - U (k-1) = sliceIncr k (sliceG … k)`;
* `thm_1_7_i_of_lemma47_lengths`, `thm_1_7_ii_of_lemma47_lengths`: the conclusions of `thm_1_7_i`, `thm_1_7_ii`
  from the statement of `lemma_4_7` (for a fixed `left`) and the slice lengths.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- **Conditional helper** for `ae_increment_eq_slice`: the slice lengths give the increments. -/
theorem ae_increment_eq_slice_of_lengths (W : Weights) (X : XDPKind) (left : Bool)
    (hlen : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left X (shiftSeq ξ 0) k = some θ ∧
      sliceG left X (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, U k - U (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k) := by
  filter_upwards [ae_lemma48_x W X left, hlen] with ξ h48 hl U hU k
  obtain ⟨θ, hθ, hU'⟩ := h48 U hU k
  obtain ⟨θ', c, hθ', hc, h1, h2⟩ := hl k
  rw [hθ] at hθ'
  obtain rfl := Option.some.inj hθ'
  rw [hU', hc]
  simp only [sliceIncr, h1, h2]
  push_cast
  ring

theorem ae_increment_of_hB (W : Weights) (X : XDPKind) (left : Bool)
    (Y : (ℤ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => Y ξ k.1))
    (hinc : ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, U k - U (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, Y ξ k - Y ξ (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k) := by
  filter_upwards [hB, hinc] with ξ hb hi k
  exact hi (Y ξ) hb k

theorem sliceIncr_eq_of_one_le {k : ℤ} (hk : 1 ≤ k) : sliceIncr k = sliceIncr 1 := by
  funext c; simp [sliceIncr, hk]

theorem sliceIncr_eq_of_le_zero {k : ℤ} (hk : k ≤ 0) : sliceIncr k = sliceIncr 0 := by
  funext c
  have : ¬ (1 ≤ k) := by omega
  simp [sliceIncr, this]

/-- **Theorem 1.7 (i) from Lemma 4.7** (conditional on the slice lengths). -/
theorem thm_1_7_i_of_lemma47_lengths (W : Weights) (xdp : XDPKind) (left : Bool)
    (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (hind : iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ)
    (hlen : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left xdp (shiftSeq ξ 0) k = some θ ∧
      sliceG left xdp (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ := by
  have h1 := ae_increment_of_hB W xdp left X hB (ae_increment_eq_slice_of_lengths W xdp left hlen)
  have h2 : iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceIncr k (sliceG left xdp (shiftSeq ξ 0) k))
      W.lawZ := hind.comp (fun k => sliceIncr k) (fun k => measurable_sliceIncr k)
  exact (iIndepFun_congr (fun k => by filter_upwards [h1] with ξ h using h k)).2 h2

theorem thm_1_7_ii_of_lemma47_lengths (W : Weights) (xdp : XDPKind) (left : Bool)
    (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (hid1 : ∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ)
    (hid0 : ∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ)
    (hlen : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left xdp (shiftSeq ξ 0) k = some θ ∧
      sliceG left xdp (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) := by
  have h1 := ae_increment_of_hB W xdp left X hB (ae_increment_eq_slice_of_lengths W xdp left hlen)
  have hXm : ∀ k : ℤ, Measurable (fun ξ : ℤ → Step => X ξ k) := fun k =>
    (measurable_pi_apply k).comp hX
  have hmeasInc : ∀ k : ℤ, Measurable (fun ξ : ℤ → Step => X ξ k - X ξ (k - 1)) := fun k =>
    (hXm k).sub (hXm (k - 1))
  have hD : ∀ k : ℤ, IdentDistrib (fun ξ => X ξ k - X ξ (k - 1))
      (fun ξ => sliceIncr k (sliceG left xdp (shiftSeq ξ 0) k)) W.lawZ W.lawZ := fun k =>
    IdentDistrib.of_ae_eq (hmeasInc k).aemeasurable (by filter_upwards [h1] with ξ h using h k)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have e1 := (hid1 k hk).comp (measurable_sliceIncr 1)
    have hk' := hD k
    rw [sliceIncr_eq_of_one_le hk] at hk'
    exact (hk'.trans e1).trans (hD 1).symm
  · have e1 := (hid0 k hk).comp (measurable_sliceIncr 0)
    have hk' := hD k
    rw [sliceIncr_eq_of_le_zero hk] at hk'
    have := (hk'.trans e1).trans (hD 0).symm
    simpa using this

end BipolarBusemann.Internal.Section4

end
