module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeStubFace

/-!
# `bh_hatMap'`, stubs, part 2: membership and flags of a stub whose image is present (packet BH4)

A lower-left stub `e` of `M_{n,∞}` (an edge missing at a frozen vertex, hence not an active edge) borders the face
`λ_{t+1}` of the face step `t` that created it, on its left, and no face on its right.  If its image under the stage
embedding is a present edge `λ_{a+i'}` of the plane stage, the plane face on its left is `n + t + 1 > n`; hence
`a + i' < n` straddles and is an edge of `β_n^L`, so that both `e` and its image belong to the left sets.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory Relation BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

theorem stub_faceSide_false (ζ : ℕ → Step) {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (h1 : (stageN ζ t).E.length ≤ e) (h2 : e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x) :
    faceSideHalf ζ e false = some (lamId ζ (t + 1)) := by
  apply faceSide_newFace ζ hz
  simp only [Bool.false_eq_true, ite_false, newFace, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨e - (stageN ζ t).E.length, by omega, by omega⟩

theorem stub_faceSide_true (ζ : ℕ → Step) {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (h1 : (stageN ζ t).E.length ≤ e) (h2 : e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x) :
    faceSideHalf ζ e true = none := by
  cases h : faceSideHalf ζ e true with
  | none => rfl
  | some f =>
    exfalso
    obtain ⟨t', x', y', hz', -, hr⟩ := faceSide_origin ζ h
    simp only [ite_true] at hr
    have hr' : e = (stageN ζ t').E.length + fm (stageN ζ t') x' ∨
        ∃ a, a < y' ∧ e = (stageN ζ t').E.length + fm (stageN ζ t') x' + 1 + a := by
      simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at hr
      rcases hr with h | ⟨a, ha, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, h.symm⟩
    have hlen := len_face hz'
    have hl1 := len_face hz
    rcases lt_trichotomy t t' with htt | htt | htt
    · have := stageN_E_mono ζ (show t + 1 ≤ t' by omega)
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega
    · subst htt
      rw [hz] at hz'
      obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega
    · have := stageN_E_mono ζ (show t' + 1 ≤ t by omega)
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega

/-- The stub is in the closed left side of `β_n` iff the plane face `n + t + 1` is on the left of `β_n^L ∪ β_n`. -/
theorem stub_mem_D_iff {ξ : ℤ → Step} {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {t x y e : ℕ} (hz : shiftSeq ξ n t = Step.face x y)
    (h1 : (stageN (shiftSeq ξ n) t).E.length ≤ e)
    (h2 : e < (stageN (shiftSeq ξ n) t).E.length + KState.fm (stageN (shiftSeq ξ n) t) x)
    (hna : ¬ IsActiveEdge (shiftSeq ξ n) e) :
    e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ↔
      n + ((t + 1 : ℕ) : ℤ) ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := by
  have hF := stub_faceSide_false _ hz h1 h2
  have hT := stub_faceSide_true _ hz h1 h2
  constructor
  · rintro (hb | ⟨f, hf, hs⟩)
    · obtain ⟨k, rfl, -⟩ := betaEdgesHalf_lam hO hV hA h213 hG hb
      exact absurd ⟨k, rfl⟩ hna
    · simp only [ite_true] at hf
      rcases hs with hs | hs
      · rw [hF] at hs
        have hf' := Option.some.inj hs
        subst hf'
        obtain ⟨j, hnj, hj, hjL⟩ := leftFacesHalf_to_plane ξ hO hV hA h213 hG hB hf
        have := lamId_inj _ hj
        have hj' : j = n + ((t + 1 : ℕ) : ℤ) := by omega
        rw [← hj']; exact hjL
      · rw [hT] at hs; simp at hs
  · intro hj
    have := leftFacesHalf_of_plane ξ hO hV hA h213 hB hj
    have e1 : (n + ((t + 1 : ℕ) : ℤ) - n).toNat = t + 1 := by omega
    rw [e1] at this
    exact Or.inr ⟨_, this, Or.inl hF⟩

/-- **S1 for a stub whose image is present.** -/
theorem stub_S1 {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {K t x y e : ℕ} (hz : shiftSeq ξ n t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN (shiftSeq ξ n) t).E.length ≤ e)
    (h2 : e < (stageN (shiftSeq ξ n) t).E.length + KState.fm (stageN (shiftSeq ξ n) t) x)
    (hna : ¬ IsActiveEdge (shiftSeq ξ n) e) {π ψ : ℕ → ℕ}
    (hV' : EmbV (stageN (shiftSeq ξ n) K) (stageN (shiftSeq ξ a) ((n - a).toNat + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ n) t') = lamId (shiftSeq ξ a) ((n - a).toNat + t'))
    (hpres : ((stageN (shiftSeq ξ a) ((n - a).toNat + K)).edge (π e)).missing = false) :
    e ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true ∧
      ∃ i' : ℕ, i' < (n - a).toNat ∧ lamId (shiftSeq ξ a) i' = π e ∧ a + (i' : ℤ) ∈ betaLSet ξ n ∧
        π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatEdges' ξ n) ∧
        π e ∈ hatPrimePlaneSet ξ a ((n - a).toNat + K) (hatMissing' ξ n) := by
  set ζ := shiftSeq ξ n with hζdef
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have hδ : ((δ : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  have hζ : ∀ i, ζ' (δ + i) = ζ i := fun i => shiftSeq_shift ξ ha i
  have heK : e < (stageN ζ K).E.length := by
    have := stageN_E_mono ζ (show t + 1 ≤ K by omega)
    have := len_face hz
    omega
  obtain ⟨i', hi'K, hl⟩ := present_is_lam ζ' (δ + K) (π e) (hV'.emb.lt e heK) hpres
  have hi'δ : i' < δ := by
    by_contra hcon
    obtain ⟨j, rfl⟩ : ∃ j, i' = δ + j := ⟨i' - δ, by omega⟩
    have hjK : j ≤ K := by omega
    have := hV'.einj e (lamId ζ j) heK (lamId_lt_ext ζ hjK) (by rw [hlam j hjK, hl])
    exact hna ⟨j, this.symm⟩
  have hd : 2 * e ∈ KState.faceCycle (newFace (stageN ζ t) x y) := by
    rw [mem_faceCycle]
    refine Or.inl ⟨e, ?_, rfl⟩
    simp only [newFace, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨e - (stageN ζ t).E.length, by omega, by omega⟩
  have hfwd := face_dart_fwd δ hζ hz ht hV' hlam hd
  have hpd : pD π (2 * e) = lamDart ζ' i' false := by
    rw [pD_fwd]; unfold lamDart; simp [hl]
  rw [hpd] at hfwd
  have hpl := faceSidePlane_of_stage ξ a (K0 := δ + K) hi'K false hfwd
  have hL : faceLeftOf ξ (a + (i' : ℤ)) = some (n + ((t + 1 : ℕ) : ℤ)) := by
    show faceSidePlane ξ _ false = _
    rw [hpl]; congr 1; push_cast; omega
  obtain ⟨jL, jR, hL', hR'⟩ := faces_of_exh hO (a + (i' : ℤ))
  rw [hL] at hL'
  have hjL := Option.some.inj hL'
  have hTD := time_dictionary hL hR'
  have hstr := (straddle_iff hO n (a + (i' : ℤ)) _ jR hL hR').mp ⟨by omega, by omega⟩
  have hβ : a + (i' : ℤ) ∈ betaLSet ξ n := by
    rcases hstr with h | h | ⟨k, hk⟩
    · omega
    · exact h
    · have := h213.2.2.2.2.2 k _ hk
      omega
  refine ⟨?_, i', hi'δ, hl, hβ, ?_, ?_⟩
  · refine (stub_mem_D_iff hO hV hA h213 hG hB hz h1 h2 hna).2 ?_
    exact leftFace_seed (Or.inl hβ) hL
  · exact mem_hatPrimePlaneSet_iff.2 ⟨i', hi'K, hl, Or.inl hβ⟩
  · exact mem_hatPrimePlaneSet_iff.2 ⟨i', hi'K, hl, Or.inl hβ⟩

end BipolarBusemann.Internal.Section4

end
