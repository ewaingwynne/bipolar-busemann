module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetBetaLawC
public import BipolarBusemann.Internal.Section4.HatPrimeStubMain

/-!
# `h2`: the new lower-left stubs are edges of `M̂'` (packet BALLDET-F, round 4)

* `LL_created`: an edge of the lower-left list of a stage is a stub created by a face step.
* `ll_stub_not_active`: a lower-left stub is never an active edge.
* `stub_face_left`: for `ζ = shiftSeq ξ n` (plane regularity, long upper-left lists in the past): the face created
  by a face step that creates lower-left stubs is on the left of `β_n` (half-plane form of BH4's `stub_S1`: the stub
  is sent to a present edge of `β_n^L` by the embedding in a plane stage started early enough).
* `new_ll_prime`: in the setting of `CompareBase`, a lower-left stub of a stage of `M_{0,∞}` created after time `n`
  is an edge of `PrimeEdges ξ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

/-- an edge of the lower-left list is a stub created by a face step -/
theorem LL_created (ζ : ℕ → Step) : ∀ m, ∀ a ∈ (stageN ζ m).LL, ∃ t x y, t < m ∧ ζ t = Step.face x y ∧
    (stageN ζ t).E.length ≤ a ∧ a < (stageN ζ t).E.length + fm (stageN ζ t) x := by
  intro m
  induction m with
  | zero => intro a ha; simp [stageN, KState.init] at ha
  | succ m ih =>
    intro a ha
    rw [stageN_succ413] at ha
    rcases hz : ζ m with _ | ⟨x, y⟩
    · rw [hz] at ha
      have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
      rw [hstep] at ha
      have hLL : (stageN ζ m).stepEast.LL = (stageN ζ m).LL := by
        cases hUR : (stageN ζ m).UR with
        | nil => exact (stepEast_nil_fields _ hUR).2.2.2.2.1
        | cons e0 UR' => exact (stepEast_cons_fields _ e0 UR' hUR).2.2.2.2.1
      rw [hLL] at ha
      obtain ⟨t, x, y, ht, h⟩ := ih a ha
      exact ⟨t, x, y, by omega, h⟩
    · rw [hz] at ha
      have hstep : (stageN ζ m).step (Step.face x y) = (stageN ζ m).stepFace x y := rfl
      rw [hstep, stepFace_LL] at ha
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        exact ⟨m, x, y, by omega, hz, by omega, by have := List.mem_range.1 hi; omega⟩
      · obtain ⟨t, x', y', ht, h'⟩ := ih a h
        exact ⟨t, x', y', by omega, h'⟩

/-- a lower-left stub is never an active edge -/
theorem ll_stub_not_active (ζ : ℕ → Step) {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (h1 : (stageN ζ t).E.length ≤ e) (h2 : e < (stageN ζ t).E.length + fm (stageN ζ t) x) :
    ¬ IsActiveEdge ζ e := by
  intro hact
  obtain ⟨m, hm, hp⟩ := (isActiveEdge_iff ζ e).1 hact
  have hLL : e ∈ (stageN ζ (t + 1)).LL := by
    rw [stageN_face hz, stepFace_LL]
    exact List.mem_append_left _ (List.mem_map.2 ⟨e - (stageN ζ t).E.length, List.mem_range.2 (by omega),
      by omega⟩)
  by_cases hmt : t + 1 ≤ m
  · have := (good_stageN ζ m).inv.wf.ll e (LL_stageN_mono ζ hmt e hLL)
    rw [hp] at this; exact absurd this (by simp)
  · have := stageN_E_mono ζ (show m ≤ t by omega)
    omega

/-- **Half-plane form of `stub_S1`.**  The face of a face step that creates lower-left stubs is on the left of
`β_n`. -/
theorem stub_face_left {ξ : ℤ → Step} {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) (n - a).toNat).UL.length)
    {t x y : ℕ} (hz : shiftSeq ξ n t = Step.face x y) (hfm : 0 < fm (stageN (shiftSeq ξ n) t) x) :
    lamId (shiftSeq ξ n) (t + 1) ∈ LeftFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) := by
  set e := (stageN (shiftSeq ξ n) t).E.length with he
  have h1 : (stageN (shiftSeq ξ n) t).E.length ≤ e := le_rfl
  have h2 : e < (stageN (shiftSeq ξ n) t).E.length + fm (stageN (shiftSeq ξ n) t) x := by omega
  have hna := ll_stub_not_active _ hz h1 h2
  obtain ⟨a, haUL, han⟩ := ((hUL (ulNeed (shiftSeq ξ n) (t + 1))).and (eventually_le_atBot n)).exists
  have hζ : ∀ i, shiftSeq ξ a ((n - a).toNat + i) = shiftSeq ξ n i := fun i => shiftSeq_shift ξ han i
  obtain ⟨π, ψ, hV', hlam⟩ := EmbV.run (n - a).toNat hζ (t + 1)
  have hpres := stub_pres (n - a).toNat hζ (le_refl (t + 1)) (by omega) hV' hlam hz (le_refl _) h1 h2
  have hS1 := (stub_S1 han hO hV hA h213 hG hB hz (le_refl _) h1 h2 hna hV' hlam hpres).1
  rcases mem_sideEdgesHalf_true.1 hS1 with hb | ⟨f, hf, hs | hs⟩
  · obtain ⟨k, hk, -⟩ := betaEdgesHalf_lam hO hV hA h213 hG hb
    exact absurd ⟨k, hk.symm⟩ hna
  · rw [stub_faceSide_false _ hz h1 h2] at hs
    rw [Option.some.inj hs]; exact hf
  · rw [stub_faceSide_true _ hz h1 h2] at hs
    exact absurd hs (by simp)

/-- **The new lower-left stubs are edges of `M̂'`.** -/
theorem new_ll_prime {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n)
    (hUL : ∀ L : ℕ, ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) ((n : ℤ) - a).toNat).UL.length)
    {K a : ℕ} (ha : a ∈ (stageN (shiftSeq ξ 0) K).LL) (hnew : (stageN (shiftSeq ξ 0) n).E.length ≤ a) :
    a ∈ PrimeEdges ξ n := by
  obtain ⟨t₀, x, y, -, hz₀, h1, h2⟩ := LL_created (shiftSeq ξ 0) K a ha
  have htn : n ≤ t₀ := by
    by_contra hcon
    have h3 := stageN_E_mono (shiftSeq ξ 0) (show t₀ + 1 ≤ n by omega)
    have h4 := len_face hz₀
    omega
  obtain ⟨j, rfl⟩ : ∃ j, t₀ = n + j := ⟨t₀ - n, by omega⟩
  have hzs : shiftSeq ξ (n : ℤ) = shiftN n (shiftSeq ξ 0) := shiftSeq_natCast ξ n
  have hzj : (shiftSeq ξ (n : ℤ)) j = Step.face x y := by
    rw [hzs]; simpa [shiftN] using hz₀
  have hfm : 0 < fm (stageN (shiftSeq ξ (n : ℤ)) j) x := by
    obtain ⟨π, ψ, k, r, hE, -, -, -, -⟩ := glue_iface (shiftSeq ξ 0) n j
    obtain ⟨P, hP⟩ := hE.emb.ul
    have hlen := congrArg List.length hP
    simp only [List.length_append, List.length_map] at hlen
    rw [hzs]
    have h0 : 0 < fm (stageN (shiftSeq ξ 0) (n + j)) x := by omega
    unfold fm faceM at h0 ⊢
    omega
  have hleft := stub_face_left hc.hO hc.hV hc.hA hc.h213 ⟨hc.hL, hc.hR⟩ (hB_of_cmp hc) hUL hzj hfm
  exact ⟨lamId (shiftSeq ξ 0) (n + j + 1), ⟨j + 1, hleft, by rw [Nat.add_assoc]⟩, false,
    stub_faceSide_false _ hz₀ h1 h2⟩

end BipolarBusemann.Internal.Section4

end
