module

public import Mathlib
public import DirectedDistances.Probability.CutIndependence
public import BipolarBusemann.Internal.Section4.Lemma45Done2
public import BipolarBusemann.Internal.Section4.RigidCoreDoneMain
public import BipolarBusemann.Internal.Section4.SliceOuterLate

/-!
# Lemma 4.7: assembly (packet H1B-F; `review/plans/chain47-interface.md` §6, B9b)

`lemma_4_7_main`: the statement of the frozen anchor `lemma_4_7`, from
* `ae_sliceG_isSome` (all slices are defined almost surely),
* `slices_determined` (the slices on the two sides of `P_m` are measurable functions `ΦL d`, `ΦR d` of the two
  sides `qSideMap … m`),
* `lemma45` (the two sides are independent; the right sides for `k ≥ 0` and the left sides for `k ≤ 0` are
  identically distributed).

Independence of the family: `iIndepFun_of_indepFun_int_cuts` (DLQG1): for each cut `m` the slices `G_j`, `j ≤ m`,
are a function of the left side of `P_m` and the slices `G_j`, `j ≥ m + 1`, of the right side.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- **Lemma 4.7** (statement of the frozen anchor). -/
theorem lemma_4_7_main (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ) := by
  obtain ⟨ΦL, ΦR, hΦL, hΦR, hdet⟩ := slices_determined W xdp left
  refine ⟨ae_sliceG_isSome W xdp left, ?_, ?_, ?_⟩
  · refine DirectedDistances.Probability.iIndepFun_of_indepFun_int_cuts (fun m => ?_)
    have hI := (lemma45 W xdp left m).2.1
    have hL : Measurable (fun L : Option LocalMap => fun j : {j : ℤ // j ≤ m} => ΦL (m - j.1).toNat L) :=
      Measurable.of_eval (fun j => hΦL _)
    have hR : Measurable (fun L : Option LocalMap => fun j : {j : ℤ // m + 1 ≤ j} =>
        ΦR (j.1 - m - 1).toNat L) :=
      Measurable.of_eval (fun j => hΦR _)
    have h := hI.comp hL hR
    refine h.congr ?_ ?_
    · filter_upwards [hdet] with ξ hξ
      funext j
      have := (hξ m).1 (m - j.1).toNat
      simp only [Function.comp]
      rw [← this]; congr 1; have := j.2; omega
    · filter_upwards [hdet] with ξ hξ
      funext j
      have := (hξ m).2 (j.1 - m - 1).toNat
      simp only [Function.comp]
      rw [← this]; congr 1; have := j.2; omega
  · intro k hk
    have h1 := (lemma45 W xdp left (k - 1)).2.2.1 (by omega)
    have h2 := h1.comp (hΦR 0)
    have e1 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) =ᵐ[W.lawZ]
        (ΦR 0 ∘ fun ξ => qSideMap left xdp false (shiftSeq ξ 0) (k - 1)) := by
      filter_upwards [hdet] with ξ hξ
      have := (hξ (k - 1)).2 0
      simpa [Function.comp, sub_add_cancel] using this
    have e2 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) =ᵐ[W.lawZ]
        (ΦR 0 ∘ fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) := by
      filter_upwards [hdet] with ξ hξ
      have := (hξ 0).2 0
      simpa [Function.comp] using this
    exact (IdentDistrib.of_ae_eq (h2.aemeasurable_fst.congr e1.symm) e1).trans
      (h2.trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd e2.symm))
  · intro k hk
    have h1 := (lemma45 W xdp left k).2.2.2 hk
    have h2 := h1.comp (hΦL 0)
    have e1 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) =ᵐ[W.lawZ]
        (ΦL 0 ∘ fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k) := by
      filter_upwards [hdet] with ξ hξ
      have := (hξ k).1 0
      simpa [Function.comp] using this
    have e2 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) =ᵐ[W.lawZ]
        (ΦL 0 ∘ fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) := by
      filter_upwards [hdet] with ξ hξ
      have := (hξ 0).1 0
      simpa [Function.comp] using this
    exact (IdentDistrib.of_ae_eq (h2.aemeasurable_fst.congr e1.symm) e1).trans
      (h2.trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd e2.symm))

end BipolarBusemann.Internal.Section4

end
