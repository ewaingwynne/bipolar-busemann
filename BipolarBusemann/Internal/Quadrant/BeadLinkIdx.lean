/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadLinkChain
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Frozen.Infinite.firstCutIdx

/-!
# The cut index of the first bead (packet G78b, deliverable 4)

If `m + 1` is the first `A_n ∩ B_n` time, `firstCutIdx ζ = some (|UL_m|, |LR_m|)`, and the first
`|UL_m|` (resp. `|LR_m|`) entries `ulEntry`, `lrEntry` are the lists `UL_m`, `LR_m` of the stage `m`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem tail_is_endId (ζ : ℕ → Step) {m e : ℕ} (he : e < (stageN ζ m).E.length)
    (hp : ((stageN ζ m).edge e).missing = false) :
    ∃ n ≤ m, endId ζ n false = ((stageN ζ m).edge e).tail := by
  obtain ⟨i, hi, rfl⟩ := KState.present_is_lam ζ m e he hp
  refine ⟨i, hi, ?_⟩
  have := (KState.stageN_edge_ends ζ hi (KState.lamId_lt ζ i)).1
  rw [this]
  rfl

/-- Left boundary data at a cut time. -/
theorem leftBdy_at_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) {t : ℕ} (ht : t < (stageN ζ m).UL.length) :
    ∃ e, (stageN ζ m).UL[t]? = some e ∧ leftBdyVtx ζ t = some ((stageN ζ m).edge e).tail ∧
      leftBdyVtx ζ (t + 1) = some ((stageN ζ m).edge e).head := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  have hs := stageN_succ_eq_stepEast hz
  obtain ⟨hE, hUL, -⟩ := KState.stepEast_nil_fields _ hUR
  have hlen := (lengths_nonneg hL (m + 1)).2
  rw [hs, hUL] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  have ht' : (t : ℤ) < (ZwalkN ζ (m + 1)).1 := by push_cast at hlen; omega
  obtain ⟨e, he, -, -, helt, -, h1, h2, -, -⟩ := leftBdy_stage hL hB ht'
  rw [hs, hUL, List.getElem?_append_left ht] at he
  have hel : e < (stageN ζ m).E.length := (inv_stageN ζ m).wf.lt e (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (List.mem_of_getElem? he))))
  obtain ⟨k1, k2⟩ := KState.stageN_edge_ends ζ (Nat.le_succ m) hel
  exact ⟨e, he, by rw [h1, k1], by rw [h2, k2]⟩

theorem firstCutIdx_stage {ζ : ℕ → Step} (hg : BeadGood ζ) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
    (hmin : ∀ j, 1 ≤ j → j ≤ m → ¬(ζ ∈ quadA j ∧ ζ ∈ quadB j)) :
    firstCutIdx ζ = some ((stageN ζ m).UL.length, (stageN ζ m).LR.length) := by
  obtain ⟨hL, hinf⟩ := hg
  have hR := R_unbounded_of_cutTimes hinf
  have hI := inv_stageN ζ m
  obtain ⟨hULc, hLRc⟩ := stage_boundary_chains hL hA
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hL hA
  set ĉ := endId ζ (m + 1) false with hĉ
  have hne : (stageN ζ m).UL ≠ [] := hI.wf.ne
  have hlr : (stageN ζ m).LR ≠ [] := hI.lrne
  set a := (stageN ζ m).UL.length with ha
  set b := (stageN ζ m).LR.length with hb
  have ha1 : 1 ≤ a := List.length_pos_iff.mpr hne
  have hb1 : 1 ≤ b := List.length_pos_iff.mpr hlr
  -- the end vertices
  have hLa : leftBdyVtx ζ a = some ĉ := by
    obtain ⟨e, he, -, h2⟩ := leftBdy_at_cut hL hA hB (t := a - 1) (by omega)
    have : a - 1 + 1 = a := by omega
    rw [this] at h2
    have hlast : (stageN ζ m).UL.getLast hne = e := by
      have h3 : (stageN ζ m).UL.getLast? = some e := by
        rw [List.getLast?_eq_getElem?]; exact he
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at h3
      exact Option.some.inj h3
    rw [h2, ← fw_last_head hULc hne, hlast]
  have hEb : eastVtx ζ b = some ĉ := by
    obtain ⟨e, he, -, -, -, -, -, h2, -⟩ := rightBdy_stage (ζ := ζ) (n := m) (t := b - 1) (by omega)
    have : b - 1 + 1 = b := by omega
    rw [this] at h2
    have hlast : (stageN ζ m).LR.getLast hlr = e := by
      have h3 : (stageN ζ m).LR.getLast? = some e := by
        rw [List.getLast?_eq_getElem?]; exact he
      rw [List.getLast?_eq_getLast_of_ne_nil hlr] at h3
      exact Option.some.inj h3
    rw [h2, ← fw_last_head hLRc hlr, hlast]
  have hP : ∃ i, 1 ≤ i ∧ ∃ j v, leftBdyVtx ζ i = some v ∧ eastVtx ζ j = some v :=
    ⟨a, ha1, b, ĉ, hLa, hEb⟩
  -- minimality of the left index
  have hnot : ∀ i, 1 ≤ i → i < a → ¬ ∃ j v, leftBdyVtx ζ i = some v ∧ eastVtx ζ j = some v := by
    rintro i hi1 hia ⟨j, v, hl, he⟩
    obtain ⟨e, hei, h1, -⟩ := leftBdy_at_cut hL hA hB (t := i) hia
    have hmem : e ∈ (stageN ζ m).UL := List.mem_of_getElem? hei
    have hel : e < (stageN ζ m).E.length := hI.wf.lt e (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hmem)))
    have hv : v = ((stageN ζ m).edge e).tail := Option.some.inj (hl.symm.trans h1)
    obtain ⟨n0, hn0, hn0e⟩ := tail_is_endId ζ hel (hI.wf.ul e hmem)
    have hex : ∃ n, endId ζ n false = v := ⟨n0, by rw [hn0e, hv]⟩
    classical
    set n := Nat.find hex with hn
    have hnv : endId ζ n false = v := Nat.find_spec hex
    have hnm : n ≤ m := le_trans (Nat.find_min' hex (by rw [hn0e, hv])) hn0
    have hv0 : v ≠ 0 := by
      rw [hv]
      intro h0
      have := (hI.L0 i e hei).mp h0
      omega
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, endId_zero_false] at hnv; exact absurd hnv.symm hv0
      · exact h
    have hcut : CutVertex ζ (endId ζ n false) := by
      rw [hnv]; exact ⟨⟨i, hl⟩, ⟨j, he⟩⟩
    have hdist : ∀ j' < n, endId ζ j' false ≠ endId ζ n false := by
      intro j' hj' h
      exact Nat.find_min hex hj' (h.trans hnv)
    exact hmin n hn1 hnm ((lemma_3_8_iff hL hinf n).mp ⟨hcut, hdist⟩)
  classical
  unfold firstCutIdx
  rw [dif_pos hP]
  have h1 : Nat.find hP = a := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨ha1, b, ĉ, hLa, hEb⟩, fun i hi => ?_⟩
    rintro ⟨hi1, hP'⟩
    exact hnot i hi1 hi hP'
  have h2 : Nat.find (show ∃ j v, leftBdyVtx ζ (Nat.find hP) = some v ∧ eastVtx ζ j = some v from
      (Nat.find_spec hP).2) = b := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨ĉ, by rw [h1]; exact hLa, hEb⟩, fun j hj => ?_⟩
    rintro ⟨v, hv1, hv2⟩
    rw [h1] at hv1
    have : v = ĉ := Option.some.inj (hv1.symm.trans hLa)
    subst this
    have := rightBdy_inj hR hv2 hEb
    omega
  exact congrArg some (Prod.ext h1 h2)

theorem ulEntry_at_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) {t : ℕ} (ht : t < (stageN ζ m).UL.length) :
    ulEntry ζ t = (stageN ζ m).UL[t]? := by
  obtain ⟨hz, hUR, -⟩ := lemma_3_8_second hL hA
  have hs := stageN_succ_eq_stepEast hz
  obtain ⟨hE, hUL, -⟩ := KState.stepEast_nil_fields _ hUR
  have hlen := (lengths_nonneg hL (m + 1)).2
  rw [hs, hUL] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  have ht' : (t : ℤ) < (ZwalkN ζ (m + 1)).1 := by push_cast at hlen; omega
  obtain ⟨e, he, hue⟩ := ulEntry_stage hL hB ht'
  rw [hs, hUL, List.getElem?_append_left ht] at he
  rw [hue, he]

theorem leftBdyEdges_at_cut {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) :
    leftBdyEdges ζ (stageN ζ m).UL.length = {e | e ∈ (stageN ζ m).UL} := by
  ext e
  constructor
  · rintro ⟨i, hi, h⟩
    rw [ulEntry_at_cut hL hA hB hi] at h
    exact List.mem_of_getElem? h
  · intro h
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, hi, by rw [ulEntry_at_cut hL hA hB hi, List.getElem?_eq_getElem hi, hie]⟩

theorem rightBdyEdges_at_cut (ζ : ℕ → Step) (m : ℕ) :
    rightBdyEdges ζ (stageN ζ m).LR.length = {e | e ∈ (stageN ζ m).LR} := by
  ext e
  constructor
  · rintro ⟨i, hi, h⟩
    rw [lrEntry_eq ζ hi] at h
    exact (Option.some.inj h) ▸ List.getElem_mem hi
  · intro h
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, hi, by rw [lrEntry_eq ζ hi, hie]⟩

end BipolarBusemann.Internal.Quadrant

end
