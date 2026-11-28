module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeStubS2
public import BipolarBusemann.Internal.Section4.HatPrimeMain

/-!
# `bh_hatMap'`, stubs, part 5: the stub clauses (packet BH4)

`stub_clauses`: for a fixed `ξ` on the almost sure event and `n`, `k0`, there is `a0` such that for `a ≤ a0` and all
large `K` the clauses `S1` (membership and flags of the lower-left stubs at frozen vertices) and `S2` (completeness of
the images of the edges of `β_n^L`) hold for every stage embedding of `stageN ζ K` into `stage ξ a (δ + K)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- For `a` fixed, the left faces of the edges of `β_n^L` of the plane stage `a` exist in all late stages. -/
theorem s2_K1 {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) :
    ∃ K1 : ℕ, ∀ K, K1 ≤ K → ∀ i' : ℕ, i' < (n - a).toNat → a + (i' : ℤ) ∈ betaLSet ξ n →
      ∃ f, faceIdOfDart (stageN (shiftSeq ξ a) K) (lamDart (shiftSeq ξ a) i' false) = some f ∧
        ∃ j, f = lamId (shiftSeq ξ a) j ∧ (n - a).toNat < j := by
  have hδ : (((n - a).toNat : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  have hev : ∀ᶠ K in atTop, ∀ i' ∈ Finset.range (n - a).toNat, a + (i' : ℤ) ∈ betaLSet ξ n →
      ∃ f, faceIdOfDart (stageN (shiftSeq ξ a) K) (lamDart (shiftSeq ξ a) i' false) = some f ∧
        ∃ j, f = lamId (shiftSeq ξ a) j ∧ (n - a).toNat < j := by
    refine (Filter.eventually_all_finset (Finset.range (n - a).toNat)).2 fun i' hi' => ?_
    by_cases hβ : a + (i' : ℤ) ∈ betaLSet ξ n
    · obtain ⟨jL, jR, hL, hR⟩ := faces_of_exh hO (a + (i' : ℤ))
      have hseed : jL ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := leftFace_seed (Or.inl hβ) hL
      obtain ⟨hnj, -⟩ := leftFaces_gt hO hV hA h213 hseed
      have hP : faceSidePlane ξ (a + (i' : ℤ)) false = some jL := hL
      have hh := faceSidePlane_to_half ξ a i' false hP (by omega)
      have hev := eventually_of_evLim_eq_some hh
      filter_upwards [hev] with K hK _
      exact ⟨_, hK, (jL - a).toNat, rfl, by omega⟩
    · exact Filter.Eventually.of_forall fun K h => absurd h hβ
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 hev
  exact ⟨K1, fun K hK i' hi' hβ => hK1 K hK i' (Finset.mem_range.2 hi') hβ⟩

theorem stub_clauses {ξ : ℤ → Step} {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) (n - a).toNat).UL.length)
    (k0 : ℕ) :
    ∃ a0 : ℤ, ∀ a ≤ a0, ∃ K1 : ℕ, ∀ K : ℕ, K1 ≤ K → k0 ≤ K →
      (∀ π ψ : ℕ → ℕ,
      EmbV (stageN (shiftSeq ξ n) K) (stageN (shiftSeq ξ a) ((n - a).toNat + K)) π ψ →
      (∀ t ≤ K, π (lamId (shiftSeq ξ n) t) = lamId (shiftSeq ξ a) ((n - a).toNat + t)) →
      (∀ e, e < (stageN (shiftSeq ξ n) K).E.length →
        ((stageN (shiftSeq ξ n) K).edge e).missing = true →
        (∃ d, d < 2 * (stageN (shiftSeq ξ n) K).E.length ∧ d / 2 = e ∧
          p41Fz (stageN (shiftSeq ξ n) k0) ((stageN (shiftSeq ξ n) K).vt d)) →
        ((e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
            π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n)) ∧
          (e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true →
            (π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n) ∨
              ((stageN (shiftSeq ξ a) ((n - a).toNat + K)).E[π e]?.map ERec.missing) = some true)))) ∧
      (∀ e', e' < (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length →
        e' ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) →
        (∃ d', d' < 2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length ∧ d' / 2 = e' ∧
          ∃ w, p41Fz (stageN (shiftSeq ξ n) k0) w ∧
            (stageN (shiftSeq ξ a) ((n - a).toNat + K)).vt d' = ψ w) →
        (∃ t ∈ betaLSet ξ n, planeEdgeTime ξ a ((n - a).toNat + K) e' = some t) →
        ∃ e, e < (stageN (shiftSeq ξ n) K).E.length ∧ e' = π e)) := by
  obtain ⟨a0, ha0⟩ := Filter.eventually_atBot.1
    ((hUL (ulNeed (shiftSeq ξ n) k0)).and (Filter.eventually_le_atBot n))
  refine ⟨a0, fun a ha => ?_⟩
  obtain ⟨hULa, han⟩ := ha0 a ha
  obtain ⟨K1, hK1⟩ := s2_K1 han hO hV hA h213
  refine ⟨K1, fun K hKK1 hK π ψ hVe hlam => ⟨?_, ?_⟩⟩
  · intro e he hmiss ⟨d, hd, hde, hVd⟩
    have hd0 := p41_dart_stageN (shiftSeq ξ n) hK hVd hd rfl
    have hna : ¬ IsActiveEdge (shiftSeq ξ n) e := by
      intro hact
      have := frozen_active_present (shiftSeq ξ n) hK hVd hd rfl (by rw [hde]; exact hact)
      rw [hde] at this
      rw [this] at hmiss; simp at hmiss
    have he0 : e < (stageN (shiftSeq ξ n) k0).E.length := by omega
    obtain ⟨t, x, y, hz, htK, h1, h2⟩ := stub_data hG.2 he hna
    have ht0 : t + 1 ≤ k0 := by
      by_contra hcon
      have := stageN_E_mono (shiftSeq ξ n) (show k0 ≤ t by omega)
      omega
    have hpres := stub_pres (ζ := shiftSeq ξ n) (ζ' := shiftSeq ξ a) (n - a).toNat
      (fun m => shiftSeq_shift ξ han m) hK hULa hVe hlam hz ht0 h1 h2
    obtain ⟨hD, i', -, -, -, hpe, hpm⟩ :=
      stub_S1 han hO hV hA h213 hG hB hz htK h1 h2 hna hVe hlam hpres
    exact ⟨⟨fun _ => hpe, fun _ => hD⟩, fun _ => Or.inl hpm⟩
  · intro e' he' hmem _ ⟨t, ht, hte⟩
    obtain ⟨i', hi'K, hl, rfl⟩ := planeEdgeTime_eq_some hte
    have hlt := betaLSet_lt h213 ht
    have hδ : (((n - a).toNat : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
    have hi'δ : i' < (n - a).toNat := by omega
    obtain ⟨f, hid, hj⟩ := hK1 (K := (n - a).toNat + K) (by omega) i' hi'δ ht
    obtain ⟨e, he, hee⟩ := stub_S2 (ζ := shiftSeq ξ n) (ζ' := shiftSeq ξ a) (n - a).toNat
      (fun m => shiftSeq_shift ξ han m) hVe hlam hid hj
    exact ⟨e, he, by rw [← hl]; exact hee⟩

end BipolarBusemann.Internal.Section4

end
