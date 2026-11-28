module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HatPrimeStubS1
public import BipolarBusemann.Frozen.Anchors.lemma_2_13_boundaries

/-!
# `bh_hatMap'`, stubs, part 3: a long upper-left list prevents new stubs (packet BH4)

* `ul_len_bound`: along a run, the upper-left list shrinks by at most the `x` of each face step.
* `stub_pres`: if the upper-left list of the plane stage after `δ` steps is longer than the total `x` of the
  first `k0` face steps of `M_{n,∞}`, then the plane stage creates no lower-left stub at the steps `δ + t`,
  `t < k0`, and a lower-left stub of `M_{n,∞}` created before `k0` is sent to a present edge.
* `ae_ul_long`: almost surely the upper-left list of `stage ξ a (n - a)` is arbitrarily long for `a ≪ 0`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory BipolarBusemann.Internal.Quadrant

/-- The number of upper-left edges consumed by a step. -/
def stepX : Step → ℕ
  | Step.east => 0
  | Step.face x _ => x

theorem ul_len_step (s : KState) (hs : s.UL ≠ []) (t : Step) :
    s.UL.length ≤ (s.step t).UL.length + stepX t := by
  cases t with
  | east =>
    show s.UL.length ≤ s.stepEast.UL.length + 0
    cases hUR : s.UR with
    | nil => rw [(stepEast_nil_fields s hUR).2.1]; simp
    | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.1]; simp
  | face x y =>
    show s.UL.length ≤ (s.stepFace x y).UL.length + x
    rw [stepFace_UL]
    have : 0 < s.UL.length := List.length_pos_iff.mpr hs
    simp only [List.length_append, List.length_take, List.length_singleton, fj, faceJ]
    omega

theorem ul_len_bound (ζ : ℕ → Step) (δ m : ℕ) :
    (stageN ζ δ).UL.length ≤ (stageN ζ (δ + m)).UL.length +
      ∑ i ∈ Finset.range m, stepX (ζ (δ + i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ul_len_step (stageN ζ (δ + m)) (good_stageN ζ (δ + m)).inv.wf.ne (ζ (δ + m))
    rw [Finset.sum_range_succ, ← add_assoc]
    have e : stageN ζ (δ + m + 1) = (stageN ζ (δ + m)).step (ζ (δ + m)) := stageN_succ413 ζ _
    rw [show δ + (m + 1) = δ + m + 1 by omega, e]
    omega

theorem fm_eq_zero {s : KState} {x : ℕ} (h : x + 1 ≤ s.UL.length) : fm s x = 0 := by
  unfold fm faceM
  omega

/-- The total number of upper-left edges consumed by the first `k0` steps. -/
def ulNeed (ζ : ℕ → Step) (k0 : ℕ) : ℕ := ∑ i ∈ Finset.range k0, stepX (ζ i)

/-- A lower-left stub created before `k0` is sent to a present edge, when the plane upper-left list is long. -/
theorem stub_pres {ζ ζ' : ℕ → Step} (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) {k0 K : ℕ} (hK : k0 ≤ K)
    (hUL : ulNeed ζ k0 + 1 ≤ (stageN ζ' δ).UL.length) {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ K) (stageN ζ' (δ + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ t') = lamId ζ' (δ + t'))
    {t x y e : ℕ} (hz : ζ t = Step.face x y) (ht : t + 1 ≤ k0)
    (h1 : (stageN ζ t).E.length ≤ e) (h2 : e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x) :
    ((stageN ζ' (δ + K)).edge (π e)).missing = false := by
  have hS := good_stageN ζ' (δ + K)
  have hz' : ζ' (δ + t) = Step.face x y := by rw [hζ]; exact hz
  -- no stub is created by the plane step `δ + t`
  have hfm : fm (stageN ζ' (δ + t)) x = 0 := by
    apply fm_eq_zero
    have hb := ul_len_bound ζ' δ t
    have hsum : ∑ i ∈ Finset.range t, stepX (ζ' (δ + i)) + x + 1 ≤ ulNeed ζ k0 + 1 := by
      have : ∑ i ∈ Finset.range (t + 1), stepX (ζ (i)) ≤ ulNeed ζ k0 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)
      rw [Finset.sum_range_succ] at this
      have hx : stepX (ζ t) = x := by rw [hz]; rfl
      rw [hx] at this
      have e2 : ∑ i ∈ Finset.range t, stepX (ζ' (δ + i)) = ∑ i ∈ Finset.range t, stepX (ζ i) :=
        Finset.sum_congr rfl fun i _ => by rw [hζ]
      rw [e2]
      omega
    omega
  -- the mapped record and the plane record have the same cycle
  have hrl : newFace (stageN ζ t) x y ∈ (stageN ζ K).faces :=
    (stage_faces_prefix ζ (show t + 1 ≤ K by omega)).subset (newFace_mem hz)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π (newFace (stageN ζ t) x y) ∈ (stageN ζ' (δ + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrl, rfl⟩)
  have hrl'' : newFace (stageN ζ' (δ + t)) x y ∈ (stageN ζ' (δ + K)).faces :=
    (stage_faces_prefix ζ' (show δ + t + 1 ≤ δ + K by omega)).subset (newFace_mem hz')
  have hl : lamId ζ (t + 1) = (stageN ζ t).E.length + KState.fm (stageN ζ t) x := lamId_face hz
  have hl' : lamId ζ' (δ + t + 1) = (stageN ζ' (δ + t)).E.length + KState.fm (stageN ζ' (δ + t)) x :=
    lamId_face hz'
  have hT1 : (mapFace π (newFace (stageN ζ t) x y)).2 =
      lamId ζ' (δ + t + 1) :: (List.map (fun i => (stageN ζ t).E.length +
        KState.fm (stageN ζ t) x + 1 + i) (List.range y)).map π := by
    have := hlam (t + 1) (by omega)
    rw [show δ + t + 1 = δ + (t + 1) by omega, ← this]
    simp [mapFace, newFace, hl]
  have hT2 : (newFace (stageN ζ' (δ + t)) x y).2 = lamId ζ' (δ + t + 1) ::
      (List.range y).map (fun i => (stageN ζ' (δ + t)).E.length +
        KState.fm (stageN ζ' (δ + t)) x + 1 + i) := by
    simp [newFace, hl']
  have hc := faceCycle_eq_of_mem hS hrl' hrl''
    (d := 2 * lamId ζ' (δ + t + 1) + 1)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT1]; simp, rfl⟩)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT2]; simp, rfl⟩)
  have hd : 2 * π e ∈ KState.faceCycle (newFace (stageN ζ' (δ + t)) x y) := by
    rw [← hc, mem_faceCycle]
    refine Or.inl ⟨π e, ?_, rfl⟩
    have hemem : e ∈ (newFace (stageN ζ t) x y).1 := by
      simp only [newFace, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨e - (stageN ζ t).E.length, by omega, by omega⟩
    exact List.mem_map.mpr ⟨e, hemem, rfl⟩
  rw [mem_faceCycle] at hd
  have hmem : π e ∈ (newFace (stageN ζ' (δ + t)) x y).1 := by
    rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · have : a = π e := by omega
      exact this ▸ ha
    · omega
  have hUL' : π e ∈ (stageN ζ' (δ + t)).UL := by
    rcases newFace_left hmem with h | ⟨h3, h4⟩
    · exact List.mem_of_mem_drop h
    · rw [hfm] at h4; omega
  have hwf := (good_stageN ζ' (δ + t)).inv.wf
  exact stageN_present ζ' (show δ + t ≤ δ + K by omega) (hwf.ul_lt _ hUL') (hwf.ul _ hUL')

/-- Almost surely, the upper-left list of `stage ξ a (n - a)` is arbitrarily long for `a ≪ 0`. -/
theorem ae_ul_long (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (n : ℤ) (L : ℕ),
    ∀ᶠ a in atBot, L < (stageN (shiftSeq ξ a) (n - a).toNat).UL.length := by
  filter_upwards [lemma_2_13_boundaries W] with ξ h n L
  obtain ⟨⟨-, -, -, hex⟩, -, -, -, -, -, h6⟩ := h n
  obtain ⟨t, ht⟩ := hex (Nat.succPNat L)
  filter_upwards [h6 (Nat.succPNat L) t ht] with a ha
  have hne : ((stage ξ a (n - a).toNat).UL.reverse[(Nat.succPNat L : ℕ)]?) ≠ none := by
    intro h0; rw [h0] at ha; simp at ha
  by_contra hcon
  have : (stage ξ a (n - a).toNat).UL.reverse[(Nat.succPNat L : ℕ)]? = none := by
    apply List.getElem?_eq_none
    simp only [List.length_reverse]
    simp only [Nat.succPNat_coe]
    have hlen : (stage ξ a (n - a).toNat).UL.length = (stageN (shiftSeq ξ a) (n - a).toNat).UL.length := rfl
    omega
  exact hne this

end BipolarBusemann.Internal.Section4

end
