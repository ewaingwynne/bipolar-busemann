/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab2
public import BipolarBusemann.Internal.Quadrant.Prop37SideKSub2
public import BipolarBusemann.Internal.Quadrant.Prop37SideAnc

/-!
# Prop 3.7, ball stabilisation in the stage (packet G6b; G3)

* `active_of_lt_stage`, `dart_lt_of_cutInt`: every edge of every stage is active, and a dart at a
  non-sink vertex of a bead is an old dart of the bead;
* `leftNb_persist`: the rotation at a non-sink bead vertex does not change in later stages;
* `ksub_reach_gball`: the vertices of the radius-`j` ball of a restriction lie in `GBall ζ j`;
* `ball_stage_const`: for a radius `r` and cut stages `M ≤ m ≤ k`, the radius-`r` balls of the
  restrictions of the stages `m` and `k` to the same edge set and root coincide.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

theorem active_of_lt_stage (hg : BeadGood ζ) {k e : ℕ} (he : e < (stageN ζ k).E.length) :
    IsActiveEdge ζ e := by
  obtain ⟨m', hm', hc⟩ := exists_cut_ge hg k
  exact isActive_of_lt hg.1 hc.1 (lt_of_lt_of_le he (KState.stageN_E_mono ζ hm'))

theorem dart_ends_stage (hg : BeadGood ζ) {k d : ℕ} (hd : d < 2 * (stageN ζ k).E.length) :
    ∃ a b, edgeEnd ζ (d / 2) false = some a ∧ edgeEnd ζ (d / 2) true = some b ∧
      (((stageN ζ k).vt d = a ∧ (stageN ζ k).en d = b) ∨
        ((stageN ζ k).vt d = b ∧ (stageN ζ k).en d = a)) := by
  have he : d / 2 < (stageN ζ k).E.length := by omega
  refine ⟨((stageN ζ k).edge (d / 2)).tail, ((stageN ζ k).edge (d / 2)).head,
    edgeEnd_tail_eq ζ he, edgeEnd_head_eq ζ he, ?_⟩
  unfold KState.vt KState.en
  by_cases h : d % 2 = 0
  · left; simp [h]
  · right; simp [h]

theorem dart_lt_of_cutInt (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {k d : ℕ}
    (hd : d < 2 * (stageN ζ k).E.length) (hv : cutInt ζ m ((stageN ζ k).vt d)) :
    d / 2 < m + 1 := by
  obtain ⟨a, b, ha, hb, h⟩ := dart_ends_stage hg hd
  have hact := active_of_lt_stage hg (show d / 2 < (stageN ζ k).E.length by omega)
  refine (edge_of_cutInt hg hc hact ha hb ?_).2.2
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · left; rw [← h1]; exact hv
  · right; rw [← h1]; exact hv

theorem vt_stage_old {m k d : ℕ} (hk : m ≤ k) (hd : d < 2 * (stageN ζ m).E.length) :
    (stageN ζ k).vt d = (stageN ζ m).vt d := by
  obtain ⟨-, h2, h3, -⟩ := stageN_edge_old ζ hk (show d / 2 < (stageN ζ m).E.length by omega)
  unfold KState.vt
  split_ifs
  · exact h2
  · exact h3

theorem leftNb_persist (hg : BeadGood ζ) {m k : ℕ} (hc : IsCut ζ m) (hk : m ≤ k) {d : ℕ}
    (hd : d < 2 * (stageN ζ m).E.length) (hv : cutInt ζ m ((stageN ζ m).vt d)) :
    (stageN ζ k).leftNb d = (stageN ζ m).leftNb d := by
  have hs := KState.good_stageN ζ m
  have hz := KState.leftNb_eq_rot hs ⟨d, hd⟩
  set z := ((KState.kmapCM (stageN ζ m) hs).rot ⟨d, hd⟩).1 with hzdef
  obtain ⟨M, hM, hMz, hmin⟩ := stage_firstRet hg.1 m k hk d hd z hz
  have hEk : (stageN ζ k).E.length ≥ (stageN ζ m).E.length := KState.stageN_E_mono ζ hk
  by_cases h1 : M = 1
  · subst h1
    simp only [KState.rotIter?, Option.bind_some] at hMz
    rw [hMz]; exact hz.symm
  · exfalso
    have hM2 : 1 < M := by omega
    obtain ⟨y, hy⟩ := KState.rotIter_some_of_le (s := stageN ζ k) (a := 1) (b := M) (d := d)
      (by omega) hMz
    have hgood := KState.good_stageN ζ k
    have hdk : d < 2 * (stageN ζ k).E.length := by omega
    obtain ⟨hyl, hyv⟩ := rotIter_vt hgood 1 d hdk y hy
    have hvk : (stageN ζ k).vt d = (stageN ζ m).vt d := vt_stage_old hk hd
    have hlt := dart_lt_of_cutInt hg hc hyl (by rw [hyv, hvk]; exact hv)
    exact hmin 1 Nat.one_pos hM2 y hy (by have := E_length_at_cut hg.1 hc.1; omega)

end BipolarBusemann.Internal.Quadrant

end
