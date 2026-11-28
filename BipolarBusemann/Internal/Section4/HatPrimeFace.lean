module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.PlaneDictBeta
public import BipolarBusemann.Internal.Section4.PlaneDictAe
public import BipolarBusemann.Internal.Section4.HalfPlane
public import BipolarBusemann.Internal.Section4.BetaMain
public import BipolarBusemann.Internal.Section4.BR2QAe

/-!
# `bh_hatMap'`, part 1: faces across an edge, left faces of `β_n` (packet BH4)

* `active_of_faceSides`: an edge id with an internal face on both sides is an active edge `λ_k`
  (a missing lower-left stub borders exactly one recorded face).
* `betaEdgesHalf_lam`: the edges of the half-plane `β_n` are active edges `λ_k` with `n + k ∈ betaVSet ξ n`.
* `leftFacesHalf_to_plane`: a face of `LeftFacesHalf ζ (betaEdgesHalf ζ)` is a shifted plane face of
  `LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)` created after time `n`.
* `lam_mem_side_true_imp`: the active edge `λ_k` of the closed left side of `β_n` has `n + k ∈ hatEdges' ξ n`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.LocalLimit.Ball

/-- An edge id with a face on both sides is an active edge. -/
theorem active_of_faceSides (ζ : ℕ → Step) {e f f' : ℕ} (h1 : faceSideHalf ζ e false = some f)
    (h2 : faceSideHalf ζ e true = some f') : ∃ k, e = lamId ζ k := by
  obtain ⟨t, x, y, hz, -, hl⟩ := faceSide_origin ζ h1
  obtain ⟨t', x', y', hz', -, hr⟩ := faceSide_origin ζ h2
  simp only [Bool.false_eq_true, ite_false] at hl
  simp only [ite_true] at hr
  rcases newFace_left hl with hul | ⟨hs1, hs2⟩
  · have hwf := (good_stageN ζ t).inv.wf
    have hmem : e ∈ (stageN ζ t).UL := List.mem_of_mem_drop hul
    have hlt := hwf.ul_lt e hmem
    obtain ⟨i, -, hi⟩ := present_is_lam ζ t e hlt (hwf.ul e hmem)
    exact ⟨i, hi.symm⟩
  · exfalso
    have hr' : e = (stageN ζ t').E.length + fm (stageN ζ t') x' ∨
        ∃ a, a < y' ∧ e = (stageN ζ t').E.length + fm (stageN ζ t') x' + 1 + a := by
      simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at hr
      rcases hr with h | ⟨a, ha, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, h.symm⟩
    have hlen := len_face hz'
    rcases lt_trichotomy t t' with htt | htt | htt
    · have := stageN_E_mono ζ (show t + 1 ≤ t' by omega)
      have hl1 := len_face hz
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega
    · subst htt
      rw [hz] at hz'
      obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega
    · have := stageN_E_mono ζ (show t' + 1 ≤ t by omega)
      rcases hr' with h | ⟨a, ha, h⟩ <;> omega

/-- Almost surely, for every `n`: the dictionary facts for `β_n` used below. -/
theorem hatPrime_ae (W : Weights) : ∀ᵐ ξ ∂W.lawZ, OscZ ξ ∧ VertexExh ξ ∧ PAcyclic ξ ∧
    (∀ n, Sub213 ξ n) ∧ (∀ n, ZlGoodSeq (shiftSeq ξ n)) := by
  filter_upwards [ae_oscZ W, ae_vertexExh W, prop_2_11_limit_properties W, lemma_2_13_submap W,
    ae_goodSeq_all W] with ξ hO hV hP h213 hG
  exact ⟨hO, hV, pAcyclic_of_paths ξ hP.2.2, h213, hG⟩

theorem betaEdgesHalf_lam {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ) {n : ℤ}
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n)) {e : ℕ}
    (he : e ∈ betaEdgesHalf (shiftSeq ξ n)) :
    ∃ k : ℕ, e = lamId (shiftSeq ξ n) k ∧ n + (k : ℤ) ∈ betaVSet ξ n := by
  obtain ⟨i, hi⟩ := he
  rw [leftPathHalf_bedge hG.1 hG.2 i] at hi
  obtain ⟨t, ht, hnt, hb, -⟩ := beta_half_plane hO hV hA h213 hG i
  have h1 := Option.some.inj hi
  refine ⟨(t - n).toNat, by rw [← h1, hb], ?_⟩
  have : n + (((t - n).toNat : ℕ) : ℤ) = t := by omega
  rw [this]
  exact ⟨_, ht⟩

/-- The face dictionary at an active edge, as an equivalence. -/
theorem side_dict (ξ : ℤ → Step) (n : ℤ) (k : ℕ) (right : Bool) {f : ℕ} :
    faceSideHalf (shiftSeq ξ n) (lamId (shiftSeq ξ n) k) right = some f ↔
      ∃ j : ℤ, n < j ∧ faceSidePlane ξ (n + k) right = some j ∧
        f = lamId (shiftSeq ξ n) (j - n).toNat := by
  rw [faceSideHalf_eq_plane ξ n k right]
  constructor
  · intro h
    obtain ⟨j, hj, hj2⟩ := Option.bind_eq_some_iff.mp h
    by_cases hnj : n < j
    · simp only [hnj, ite_true, Option.some.injEq] at hj2
      exact ⟨j, hnj, hj, hj2.symm⟩
    · simp [hnj] at hj2
  · rintro ⟨j, hnj, hj, rfl⟩
    rw [hj]
    simp [hnj]

theorem lamId_toNat_inj (ζ : ℕ → Step) {n j j' : ℤ} (hj : n < j) (hj' : n < j')
    (h : lamId ζ (j - n).toNat = lamId ζ (j' - n).toNat) : j = j' := by
  have := lamId_inj ζ h
  omega

theorem betaLSet_lt {ξ : ℤ → Step} {n : ℤ} (h : Sub213 ξ n) {t : ℤ} (ht : t ∈ betaLSet ξ n) : t < n := by
  obtain ⟨k, hk⟩ := ht
  exact h.2.2.2.2.1 k t hk

/-- A face of the left side of the half-plane `β_n` is a shifted face of the left side of the plane
`β_n^L ∪ β_n`, created after time `n`. -/
theorem leftFacesHalf_to_plane (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {f : ℕ} (hf : f ∈ LeftFacesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n))) :
    ∃ j : ℤ, n < j ∧ f = lamId (shiftSeq ξ n) (j - n).toNat ∧
      j ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) := by
  obtain ⟨e0, he0, f0, hf0, hrel⟩ := hf
  obtain ⟨k0, rfl, hk0⟩ := betaEdgesHalf_lam hO hV hA h213 hG he0
  obtain ⟨j0, hnj0, hj0, rfl⟩ := (side_dict ξ n k0 false).1 hf0
  have hseed : j0 ∈ LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n) :=
    leftFace_seed (t := n + k0) (Or.inr hk0) hj0
  clear hf0 hj0
  induction hrel with
  | refl => exact ⟨j0, hnj0, rfl, hseed⟩
  | tail _ hbc ih =>
    rename_i b c
    obtain ⟨jb, hnjb, rfl, hjb⟩ := ih
    have key : ∀ (e : ℕ) (x y : ℕ), e ∉ betaEdgesHalf (shiftSeq ξ n) →
        faceSideHalf (shiftSeq ξ n) e false = some x → faceSideHalf (shiftSeq ξ n) e true = some y →
        ∃ k, e = lamId (shiftSeq ξ n) k ∧ n + (k : ℤ) ∉ betaLSet ξ n ∪ betaVSet ξ n ∧
          ∃ jx jy : ℤ, n < jx ∧ n < jy ∧ faceLeftOf ξ (n + k) = some jx ∧
            faceRightOf ξ (n + k) = some jy ∧ x = lamId (shiftSeq ξ n) (jx - n).toNat ∧
            y = lamId (shiftSeq ξ n) (jy - n).toNat := by
      intro e x y he hx hy
      obtain ⟨k, rfl⟩ := active_of_faceSides _ hx hy
      refine ⟨k, rfl, ?_, ?_⟩
      · rintro (h | h)
        · have := betaLSet_lt h213 h
          omega
        · exact he ((hB k).2 h)
      · obtain ⟨jx, h1, h2, h3⟩ := (side_dict ξ n k false).1 hx
        obtain ⟨jy, h4, h5, h6⟩ := (side_dict ξ n k true).1 hy
        exact ⟨jx, jy, h1, h4, h2, h5, h3, h6⟩
    rcases hbc with ⟨e, he, hx, hy⟩ | ⟨e, he, hx, hy⟩
    · obtain ⟨k, rfl, hk, jx, jy, h1, h4, h2, h5, h3, h6⟩ := key e _ _ he hx hy
      have hjx : jx = jb := lamId_toNat_inj _ h1 hnjb h3.symm
      subst hjx
      exact ⟨jy, h4, h6, (leftFaces_adj hk h2 h5).1 hjb⟩
    · obtain ⟨k, rfl, hk, jx, jy, h1, h4, h2, h5, h3, h6⟩ := key e _ _ he hx hy
      have hjy : jy = jb := lamId_toNat_inj _ h4 hnjb h6.symm
      subst hjy
      exact ⟨jx, h1, h3, (leftFaces_adj hk h2 h5).2 hjb⟩

/-- **Forward direction of the left-side dictionary.**  An active edge `λ_k` of the closed left side of the
half-plane `β_n` is an edge of `M̂'_{n,∞}` in the plane. -/
theorem lam_mem_side_true_imp (ξ : ℤ → Step) {n : ℤ} (hO : OscZ ξ) (hV : VertexExh ξ) (hA : PAcyclic ξ)
    (h213 : Sub213 ξ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hB : ∀ i : ℕ, lamId (shiftSeq ξ n) i ∈ betaEdgesHalf (shiftSeq ξ n) ↔ n + (i : ℤ) ∈ betaVSet ξ n)
    {k : ℕ} (hk : lamId (shiftSeq ξ n) k ∈ SideEdgesHalf (shiftSeq ξ n) (betaEdgesHalf (shiftSeq ξ n)) true) :
    n + (k : ℤ) ∈ hatEdges' ξ n := by
  rcases hk with hk | ⟨f, hf, hs⟩
  · exact Or.inr (Or.inl ((hB k).1 hk))
  · simp only [ite_true] at hf
    obtain ⟨j, hnj, rfl, hjL⟩ := leftFacesHalf_to_plane ξ hO hV hA h213 hG hB hf
    refine Or.inr (Or.inr ⟨by omega, j, hjL, ?_⟩)
    rcases hs with hs | hs
    · obtain ⟨j', hj', hj'2, h3⟩ := (side_dict ξ n k false).1 hs
      have := lamId_toNat_inj _ hnj hj' h3
      subst this
      exact Or.inl hj'2
    · obtain ⟨j', hj', hj'2, h3⟩ := (side_dict ξ n k true).1 hs
      have := lamId_toNat_inj _ hnj hj' h3
      subst this
      exact Or.inr hj'2


end BipolarBusemann.Internal.Section4

end
