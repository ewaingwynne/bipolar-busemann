module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelLStage
public import BipolarBusemann.Internal.Boundary.BetaRMain
public import BipolarBusemann.Frozen.Infinite.betaL
public import BipolarBusemann.Frozen.Infinite.leftInPathPlane
public import BipolarBusemann.Frozen.Infinite.leftInPlane

/-!
# Lemma 2.13, boundaries: the times of the edges of `UL` (packet IN4, base facts)

`ulT ξ n a k` is the time of the `k`-th edge of `UL (stage ξ a (n-a))` counted from the active edge.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The time of the `k`-th edge of `UL (stage ξ a (n-a))`, counted from the active edge (`k = 0`). -/
noncomputable def ulT (ξ : ℤ → Step) (n a : ℤ) (k : ℕ) : Option ℤ :=
  ((stage ξ a (n - a).toNat).UL.reverse[k]?).bind (planeEdgeTime ξ a (n - a).toNat)

theorem ulT_zero (ξ : ℤ → Step) {n a : ℤ} (han : a ≤ n) : ulT ξ n a 0 = some n := by
  have hs := inv_stage ξ a (n - a).toNat
  have h1 : (stage ξ a (n - a).toNat).UL.reverse[0]? = some (stage ξ a (n - a).toNat).active := by
    rw [← List.head?_eq_getElem?, List.head?_reverse]
    have := rl_drop_last hs (j := 0) (List.length_pos_iff.mpr hs.wf.ne)
    simpa using this
  unfold ulT
  rw [h1]
  simp only [Option.bind_some]
  have h0 := edgeTime_lamId (shiftSeq ξ a) (le_refl (n - a).toNat)
  have : lamId (shiftSeq ξ a) (n - a).toNat = (stage ξ a (n - a).toNat).active := rfl
  rw [← this]
  simp [planeEdgeTime, h0]
  omega

theorem ulT_some (ξ : ℤ → Step) (n a : ℤ) {k : ℕ}
    (hk : k < (stage ξ a (n - a).toNat).UL.length) : ∃ t, ulT ξ n a k = some t := by
  set N := (n - a).toNat
  have hs := inv_stage ξ a N
  have hl : k < (stage ξ a N).UL.reverse.length := by simpa using hk
  have he : (stage ξ a N).UL.reverse[k]? = some (stage ξ a N).UL.reverse[k] :=
    List.getElem?_eq_getElem hl
  have hmem : (stage ξ a N).UL.reverse[k] ∈ (stage ξ a N).UL := by
    simpa using List.getElem_mem hl
  have hlt := hs.wf.ul_lt _ hmem
  have hpres := hs.wf.ul _ hmem
  obtain ⟨i, hiN, hi⟩ := edgeTime_present (shiftSeq ξ a) N hlt hpres
  refine ⟨a + i, ?_⟩
  unfold ulT
  rw [he]
  simp only [Option.bind_some]
  exact planeEdgeTime_of_some hi

theorem ul_length_large (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) (k : ℕ) :
    ∃ a₀ : ℤ, a₀ ≤ n ∧ ∀ a ≤ a₀, k < (stage ξ a (n - a).toNat).UL.length := by
  obtain ⟨j, hjn, hj⟩ := exists_le_le (fun j => (Zwalk ξ j).1) hO.infL_neg n
    ((Zwalk ξ n).1 - (k : ℤ))
  refine ⟨j, hjn, fun a ha => ?_⟩
  have hlen := (lemma_2_7_lengths ξ a (n - a).toNat).2.2.1
  have e : a + ((n - a).toNat : ℤ) = n := by omega
  have hmem : j ∈ Finset.Icc a (a + ((n - a).toNat : ℤ)) := by
    rw [Finset.mem_Icc]; omega
  have hinf := Finset.inf'_le (fun j => (Zwalk ξ j).1) hmem
  have e2 : (Zwalk ξ (a + ((n - a).toNat : ℤ))).1 = (Zwalk ξ n).1 := by rw [e]
  omega

theorem ulT_prefix (ξ : ℤ → Step) (n : ℤ) {a a' : ℤ} (h : a' ≤ a) (han : a ≤ n) {k : ℕ} {t : ℤ}
    (ht : ulT ξ n a k = some t) : ulT ξ n a' k = some t := by
  unfold ulT at ht ⊢
  obtain ⟨e, he, hpt⟩ := Option.bind_eq_some_iff.mp ht
  set N := (n - a).toNat with hN
  set δ := (a - a').toNat with hδ
  have hn : (n - a').toNat = δ + N := toNat_sub_split h han
  obtain ⟨π, ψ, hE, hlam, hall⟩ := emb_lamId_eq (ζ := shiftSeq ξ a) (ζ' := shiftSeq ξ a') δ
    (shiftSeq_shift ξ h) N
  obtain ⟨P, hP⟩ := hE.ul
  have hkl : k < (stage ξ a N).UL.reverse.length := (List.getElem?_eq_some_iff.mp he).1
  have hkl' : k < (stage ξ a N).UL.length := by simpa using hkl
  have hmem : e ∈ (stage ξ a N).UL := by simpa using List.mem_of_getElem? he
  have hget : (stage ξ a' (n - a').toNat).UL.reverse[k]? = some (π e) := by
    rw [hn]
    change (stageN (shiftSeq ξ a') (δ + N)).UL.reverse[k]? = _
    rw [hP, List.reverse_append, List.getElem?_append_left (by
      rw [List.length_reverse, List.length_map]; exact hkl'), ← List.map_reverse, List.getElem?_map]
    have he2 : (stageN (shiftSeq ξ a) N).UL.reverse[k]? = some e := he
    rw [he2]; rfl
  rw [hget]
  simp only [Option.bind_some]
  obtain ⟨i, hk, rfl⟩ := exists_of_planeEdgeTime hpt
  obtain ⟨hi, hli⟩ := edgeTime_some _ hk
  rw [hn, ← hli, hlam i hi]
  rw [planeEdgeTime_of_some (edgeTime_lamId _ (show δ + i ≤ δ + N by omega))]
  congr 1
  push_cast
  omega

theorem ulT_eventually (ξ : ℤ → Step) (hO : OscZ ξ) (n : ℤ) (k : ℕ) :
    ∃ t, ∀ᶠ a in atBot, ulT ξ n a k = some t := by
  obtain ⟨a₀, han, ha₀⟩ := ul_length_large ξ hO n k
  obtain ⟨t, ht⟩ := ulT_some ξ n a₀ (ha₀ a₀ le_rfl)
  refine ⟨t, eventually_atBot.mpr ⟨a₀, fun a ha => ?_⟩⟩
  exact ulT_prefix ξ n ha han ht

end BipolarBusemann

end
