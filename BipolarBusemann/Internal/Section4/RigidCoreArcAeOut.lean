module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeVerts

/-!
# Rigidity core (packet RIGID-CORE), round 2, part 4: the clause `out` of `ArcR`, `ArcL`

* `sideHasOut_hasOut`: a vertex of a stage carrying a present forward dart has `HasOut`;
* `sideHasOut_of_fwd`: a present forward dart of `D` at the vertex of a dart `c` gives `SideHasOut s D c`;
* `arcR_out`: the first dart of the arc of a late frame is the only one whose start carries a present forward
  dart of the side (the first edge of `q`);
* `arcL_out`: the last dart of the arc is the only one whose end carries one (the first edge of `p`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- A vertex of a stage carrying a present forward dart has an outgoing edge in `M_{0,∞}`. -/
theorem sideHasOut_hasOut {ζ : ℕ → Step} {K : ℕ} {D : Set ℕ} {c : ℕ}
    (hc : c < 2 * (stageN ζ K).E.length) (h : SideHasOut (stageN ζ K) D c) :
    HasOut ζ ((stageN ζ K).vt c) := by
  obtain ⟨y, hy, hpar, hmiss⟩ := h
  obtain ⟨hylt, hyv⟩ := rtg_vt (good_stageN ζ K) hc hy
  have hm : ((stageN ζ K).edge (y / 2)).missing = false := by
    cases hh : ((stageN ζ K).edge (y / 2)).missing with
    | false => rfl
    | true => exact absurd ((edge_missing_iff hylt).2 hh) hmiss
  have := hasOut_of_stage_edge (ζ := ζ) (K := K) (e := y / 2) (by omega) hm
  rw [← hyv]
  obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a := ⟨y / 2, by omega⟩
  rw [vt_fwd]
  rwa [show 2 * a / 2 = a by omega] at this

/-- A present forward dart of `D` at the vertex of the dart `c` gives `SideHasOut`. -/
theorem sideHasOut_of_fwd {ζ : ℕ → Step} {K : ℕ} {D : Set ℕ} {c e : ℕ}
    (hc : c < 2 * (stageN ζ K).E.length) (he : e < (stageN ζ K).E.length) (heD : e ∈ D)
    (hm : ((stageN ζ K).edge e).missing = false)
    (hv : (stageN ζ K).vt c = ((stageN ζ K).edge e).tail) : SideHasOut (stageN ζ K) D c := by
  have hs := good_stageN ζ K
  have hsc := (hs.vt_eq_iff (x := ⟨c, hc⟩) (y := ⟨2 * e, by omega⟩)).1 (by rw [vt_fwd]; exact hv)
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  have hr := rotIter_eq_pow_bh3 hs n ⟨c, hc⟩
  rw [hn] at hr
  refine ⟨2 * e, rtg_of_rotIter n c (2 * e) hr ⟨by omega, by rw [show 2 * e / 2 = e by omega]; exact heD⟩,
    by omega, fun hh => ?_⟩
  have := (edge_missing_iff (s := stageN ζ K) (d := 2 * e) (by omega)).1 hh
  rw [show 2 * e / 2 = e by omega, hm] at this
  exact absurd this (by simp)

/-- **The clause `out`, right side.** -/
theorem arcR_out {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (L : SliceLate X ζ p q θ x x' K B hc) {D : Set ℕ} (hqD : q 0 ∈ D)
    (hqm : ((stageN ζ K).edge (q 0)).missing = false) :
    ∀ i (h : i < B.length), SideHasOut (stageN ζ K) D B[i] ↔ i = 0 := by
  have hs := good_stageN ζ K
  have hlt : ∀ b ∈ B, b < 2 * (stageN ζ K).E.length := fun b hb =>
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (L.F.sub b hb)
  have hq0 : q 0 < (stageN ζ K).E.length := L.hqK 0 (Nat.zero_le _)
  intro i h
  constructor
  · intro hso
    have hout := sideHasOut_hasOut (hlt _ (List.getElem_mem h)) hso
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rcases L.F.vtB _ (List.getElem_mem h) with h' | h'
      · exact L.F.enB_ne B[j] (List.getElem_mem _) ((walk_en_vt L.F.walk j h).trans h')
      · exact h' hout
  · rintro rfl
    refine sideHasOut_of_fwd (hlt _ (List.getElem_mem h)) hq0 hqD hqm ?_
    have h1 := edgeEnd_tail_eq ζ hq0
    rw [L.hq.1] at h1
    rw [walk_head_vt L.F.walk h]; exact Option.some.inj h1

/-- **The clause `out`, left side.** -/
theorem arcL_out {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ} {B : List ℕ}
    {hc : ℕ → ZMod 2} (L : SliceLate X ζ p q θ x x' K B hc) {D : Set ℕ} (hpD : p 0 ∈ D) :
    ∀ i (h : i < B.length), SideHasOut (stageN ζ K) D (B[i] ^^^ 1) ↔ i + 1 = B.length := by
  have hs := good_stageN ζ K
  have hlt : ∀ b ∈ B, b < 2 * (stageN ζ K).E.length := fun b hb =>
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (L.F.sub b hb)
  have hp0 : p 0 < (stageN ζ K).E.length := L.hpK 0 (Nat.zero_le _)
  intro i h
  constructor
  · intro hso
    have hout := sideHasOut_hasOut (xor1_lt (hlt _ (List.getElem_mem h))) hso
    rw [vt_xor_one_eq_en] at hout
    by_contra hne
    have hi : i + 1 < B.length := by omega
    rcases L.F.vtB _ (List.getElem_mem hi) with h' | h'
    · exact L.F.enB_ne B[i] (List.getElem_mem _) ((walk_en_vt L.F.walk i hi).trans h')
    · rw [← walk_en_vt L.F.walk i hi] at h'; exact h' hout
  · intro hi
    refine sideHasOut_of_fwd (xor1_lt (hlt _ (List.getElem_mem h))) hp0 hpD
      (L.HPp 0 (by have := L.hpos; omega)) ?_
    have h1 := edgeEnd_tail_eq ζ hp0
    rw [L.hp.1] at h1
    rw [vt_xor_one_eq_en, ← Option.some.inj h1]
    have h2 := walk_last_en L.F.walk L.F.ne
    rw [List.getLast_eq_getElem] at h2
    rw [← h2]
    congr 2
    omega

end BipolarBusemann.Internal.Section4

end
