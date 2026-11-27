module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.TimesEmb

/-!
# Lemma 2.13, boundaries: time transport (packet IN1-b)

The conjuncts (L1), (U1), (U2) of `lemma_2_13_boundaries`.

* (L1), (U1): the upper-left and upper-right time sets increase as the start `a` decreases, by the
  coherent embedding of `TimesEmb`.
* (U2): an edge of `UR (stage ξ a (n-a))` is missing at the stage `n - a`, hence is not `λ_n`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter

theorem toNat_sub_split {n a a' : ℤ} (h : a' ≤ a) (han : a ≤ n) :
    (n - a').toNat = (a - a').toNat + (n - a).toNat := by omega

/-- (L1): the upper-left boundaries `∂^L M_{-j,n}` (as time sets) increase as `a ↓`. -/
theorem bdy_L1 (ξ : ℤ → Step) (n : ℤ) :
    ∀ a a' : ℤ, a' ≤ a → a ≤ n → ulTimes ξ a (n - a).toNat ⊆ ulTimes ξ a' (n - a').toNat := by
  intro a a' h han t ht
  obtain ⟨e, heUL, hpt⟩ := ht
  set N := (n - a).toNat with hN
  set δ := (a - a').toNat with hδ
  have hn : (n - a').toNat = δ + N := toNat_sub_split h han
  obtain ⟨π, ψ, hE, hlam, -⟩ := emb_lamId_eq (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ
    (shiftSeq_shift ξ h) N
  obtain ⟨P, hP⟩ := hE.ul
  refine ⟨π e, ?_, ?_⟩
  · rw [hn]
    show π e ∈ (stageN (shiftSeq ξ a') (δ + N)).UL
    rw [hP]
    exact List.mem_append_right _ (List.mem_map_of_mem heUL)
  · obtain ⟨i, hk, rfl⟩ := exists_of_planeEdgeTime hpt
    obtain ⟨hi, hli⟩ := edgeTime_some _ hk
    rw [hn, ← hli, hlam i hi]
    rw [planeEdgeTime_of_some (edgeTime_lamId _ (show δ + i ≤ δ + N by omega))]
    congr 1
    push_cast
    omega

/-- (U1): the upper-right boundaries `∂^R M_{-j,n}` (as time sets) increase as `a ↓`. -/
theorem bdy_U1 (ξ : ℤ → Step) (n : ℤ) :
    ∀ a a' : ℤ, a' ≤ a → a ≤ n → urTimes ξ a (n - a).toNat ⊆ urTimes ξ a' (n - a').toNat := by
  intro a a' h han t ht
  obtain ⟨e, heUR, hev⟩ := ht
  set N := (n - a).toNat with hN
  set δ := (a - a').toNat with hδ
  have hn : (n - a').toNat = δ + N := toNat_sub_split h han
  obtain ⟨π, ψ, hE, -, hall⟩ := emb_lamId_eq (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ
    (shiftSeq_shift ξ h) N
  obtain ⟨Q, hQ⟩ := hE.ur
  have heN : e < (stageN (shiftSeq ξ a) N).E.length := (inv_stage ξ a N).wf.lt e (by simp [heUR])
  refine ⟨π e, ?_, ?_⟩
  · rw [hn]
    show π e ∈ (stageN (shiftSeq ξ a') (δ + N)).UR
    rw [hQ]
    exact List.mem_append_left _ (List.mem_map_of_mem heUR)
  · have hev' := eventually_of_evLim_eq_some hev
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev'
    apply evLim_of_eventually
    rw [eventually_atTop]
    refine ⟨δ + K, fun k' hk' => ?_⟩
    have h1 := hK (k' - δ) (by omega)
    obtain ⟨i, hk, rfl⟩ := exists_of_planeEdgeTime h1
    obtain ⟨hi, hli⟩ := edgeTime_some _ hk
    have hpe : π e = lamId (shiftSeq ξ a') (δ + i) := by
      rw [← hli]; exact hall i (by rw [hli]; exact heN)
    rw [hpe, planeEdgeTime_of_some (edgeTime_lamId _ (show δ + i ≤ k' by omega))]
    congr 1
    push_cast
    omega

/-- (U2): `λ_n` is not an upper-right edge of `M_{-j,n}`: edges of `UR (stage ξ a (n-a))` are missing
at that stage, so they are activated at an index larger than `n - a`. -/
theorem bdy_U2 (ξ : ℤ → Step) (n : ℤ) :
    ∀ a : ℤ, a ≤ n → n ∉ urTimes ξ a (n - a).toNat := by
  intro a han ht
  obtain ⟨e, heUR, hev⟩ := ht
  set N := (n - a).toNat with hN
  have hev' := eventually_of_evLim_eq_some hev
  obtain ⟨k, hk⟩ := hev'.exists
  obtain ⟨i, hk', hit⟩ := exists_of_planeEdgeTime hk
  obtain ⟨hi, hli⟩ := edgeTime_some _ hk'
  have hiN : i = N := by omega
  rw [hiN] at hli
  have hm := (inv_stage ξ a N).wf.ur e heUR
  have hp := lamId_present (shiftSeq ξ a) N
  rw [hli] at hp
  have : (stage ξ a N).edge e = (stageN (shiftSeq ξ a) N).edge e := rfl
  rw [this, hp] at hm
  exact absurd hm (by simp)

end BipolarBusemann

end
