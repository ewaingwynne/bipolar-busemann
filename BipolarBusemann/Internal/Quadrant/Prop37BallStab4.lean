/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab3

/-!
# Prop 3.7, radius-`r` balls of restrictions are stage-independent (packet G6b; G3)

* `ksub_reach_gball`: the vertices of the radius-`j` ball of a restriction of a stage lie in
  `GBall ζ j`, provided the root dart starts at the source `0`;
* `ball_stage_const`: for a radius `r` there is `M` such that for all cut stages `M ≤ m ≤ k`, any
  restrictions of the stages `m` and `k` to the same edge set with the same root (starting at `0`)
  have the same radius-`r` ball class.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

theorem ksub_reach_gball (hg : BeadGood ζ) {k : ℕ} {N : ℕ} {D Xm : Set ℕ} {r0 : ℕ} {A : RFMap N}
    (K : KSub (stageN ζ k) D Xm r0 A) (h0 : (stageN ζ k).vt r0 = 0) :
    ∀ j, ∀ x ∈ A.Reach j, GBall ζ j ((stageN ζ k).vt (K.e x).1) := by
  have hs := KState.good_stageN ζ k
  intro j
  induction j with
  | zero =>
    intro x hx
    have hx' : A.rot.SameCycle A.root x := hx
    have := ksub_sameCycle_vt hs K hx'
    show _ = 0
    rw [this, K.root, h0]
  | succ j ih =>
    intro x hx
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with hx | ⟨e', he', hsc⟩
    · exact Or.inl (ih x hx)
    · right
      have hv : (stageN ζ k).vt (K.e x).1 = (stageN ζ k).en (K.e e').1 := by
        rw [ksub_sameCycle_vt hs K hsc, ksub_inv_vt]
      obtain ⟨a, b, ha, hb, hab⟩ := dart_ends_stage hg (K.e e').2.1
      have hact := active_of_lt_stage hg (show (K.e e').1 / 2 < (stageN ζ k).E.length by
        have := (K.e e').2.1; omega)
      refine ⟨(stageN ζ k).vt (K.e e').1, (K.e e').1 / 2, a, b, ih e' he', hact, ha, hb, ?_⟩
      rw [hv]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩

theorem ball_stage_const (hg : BeadGood ζ) (r : ℕ) :
    ∃ M : ℕ, ∀ m k : ℕ, IsCut ζ m → M ≤ m → m ≤ k → ∀ (D : Set ℕ) (r0 : ℕ) {N N' : ℕ}
      {A : RFMap N} {A' : RFMap N'}, (stageN ζ m).vt r0 = 0 →
      KSub (stageN ζ m) D ∅ r0 A → KSub (stageN ζ k) D ∅ r0 A' → ballCls A' r = ballCls A r := by
  obtain ⟨M, hM⟩ := gball_cutInt hg r
  refine ⟨M, fun m k hc hMm hmk D r0 N N' A A' h0 K K' => ?_⟩
  have hEm := E_length_at_cut hg.1 hc.1
  have hmissm := (lemma_3_8_second hg.1 hc.1).2.2.2.2.1
  refine ksub_ball_eq (KState.good_stageN ζ m) (KState.good_stageN ζ k) K K' subset_rfl
    (KState.stageN_E_mono ζ hmk) r (cutInt ζ m) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact hM m hc hMm _ (ksub_reach_gball hg K h0 r x hx)
  · intro d hd _
    exact vt_stage_old hmk hd
  · intro d hd hv
    exact leftNb_persist hg hc hmk hd hv
  · intro y hy hv hyD
    have := dart_lt_of_cutInt hg hc hy hv
    exact ⟨by omega, hyD⟩
  · intro d hd _
    have hlt : d / 2 < (stageN ζ m).E.length := by omega
    have hkl : d / 2 < (stageN ζ k).E.length := by
      have := KState.stageN_E_mono ζ hmk; omega
    rw [edge_missing_iff (s := stageN ζ k) (d := d) (by have := KState.stageN_E_mono ζ hmk; omega),
      edge_missing_iff hd]
    have h1 := (hmissm (d / 2) hlt).1
    have h2 := KState.stageN_present ζ hmk hlt h1
    rw [h1, h2]

end BipolarBusemann.Internal.Quadrant

end
