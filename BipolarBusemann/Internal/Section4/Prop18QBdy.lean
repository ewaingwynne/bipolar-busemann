module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictG1
public import BipolarBusemann.Internal.Section4.PlaneDictBeta
public import BipolarBusemann.Internal.Section4.BetaVtx
public import BipolarBusemann.Internal.Transport.MirrorVtxBeta

/-!
# `prop_1_8_i`, `prop_1_8_ii` (packet T6bQ), part 3: the left boundary of `M̂_{n,∞}` in the plane

For `ζ = shiftSeq ξ n` the vertices `y_k` of the left boundary of the quadrant map `M(Ẑ)` (`yVtx Ẑ k`) are
the tails of the edges `β_n(k+1)` of the plane leftmost path `β_n` from `λ_n^-`:

`leftBdy_plane`: `hatPlaneVtx ξ n a_k = [(β_n(k+1), false)]`.

The proof composes the half-plane/quadrant dictionary of BD-CORE (`bd_left_step`) with the plane selector
dictionary of BH3 (`leftOut_half_plane`, at the shift `0`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation BipolarBusemann.Internal.Quadrant

/-- The plane leftmost out-edge at the tail of an edge selected at a vertex is that edge. -/
theorem leftOutPlane_self {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ}
    (h : leftOutPlane ξ j σ = some t) : leftOutPlane ξ t false = some t := by
  have hq := leftOutPlane_vtx h
  have hg : Glue ξ (t, false) (j, σ) := (MirrorPlaneIso.quot_eq_iff_glue ξ _ _).1 hq
  rw [leftOutPlane_glue ξ hg]; exact h

variable {ξ : ℤ → Step} {n : ℕ}

/-- **The left boundary of `M̂_{n,∞}`, in the plane.**  The vertex `y_k` of the quadrant map `M(Ẑ)` is
reachable from the root of `M̂_{n,∞}` and its plane vertex is the tail of the `(k+1)`-st edge of `β_n`. -/
theorem leftBdy_plane (hc : CmpCtx ξ n)
    (hout : ∀ i, HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i true)) (k : ℕ) :
    ∃ (a : UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (t : ℤ), HatReach ξ n a ∧
      HasOut (Zhat (shiftSeq ξ (n : ℤ))) a.1 ∧
      yVtx (Zhat (shiftSeq ξ (n : ℤ))) k = some a.1 ∧
      betaV ξ (n : ℤ) (Nat.succPNat k) = some t ∧
      hatPlaneVtx ξ (n : ℤ) a = (Quot.mk (Glue ξ) (t, false) : Vtx ξ) := by
  induction k with
  | zero =>
    obtain ⟨t, ht⟩ := betaV_exists hc.hV (n : ℤ) (Nat.succPNat 0)
    refine ⟨usedEnd ξ n 0 false, t, hatReach_root hc, ⟨0, rfl⟩, rfl, ht, ?_⟩
    rw [hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n 0 false) (i := 0) (σ := false) rfl, jdict_zero]
    simp only [Nat.cast_zero, add_zero]
    rw [betaV_zero] at ht
    exact (leftOutPlane_vtx ht).symm
  | succ k ih =>
    obtain ⟨a, t, ha, hta, hy, hb, hpl⟩ := ih
    obtain ⟨j, a', e1, e2, ha', hta', e3, e4⟩ := bd_left_step hc hout a ha hta
    obtain ⟨t', hb'⟩ := betaV_exists hc.hV (n : ℤ) (Nat.succPNat (k + 1))
    have hnt : (n : ℤ) ≤ t := betaV_ge hc.hO hc.hV hc.hA hc.h213 k t hb
    have hnt' : (n : ℤ) ≤ t' := betaV_ge hc.hO hc.hV hc.hA hc.h213 (k + 1) t' hb'
    have hself : leftOutPlane ξ t false = some t := by
      cases k with
      | zero => rw [betaV_zero] at hb; exact leftOutPlane_self hb
      | succ k' =>
        rw [betaV_succ] at hb
        obtain ⟨t0, ht0, h2⟩ := Option.bind_eq_some_iff.1 hb
        exact leftOutPlane_self h2
    rw [betaV_succ, hb] at hb'
    simp only [Option.bind_some] at hb'
    refine ⟨a', t', ha', hta', ?_, betaV_succ ξ (n : ℤ) k ▸ ?_, ?_⟩
    · unfold yVtx at hy ⊢
      simp only [leftVtxHalf, hy]
      change (leftOutHalf _ _).bind _ = _
      rw [e1]; exact e2
    · rw [hb]; exact hb'
    · -- the plane vertex of `a'`
      have hv : (hatToHalf0 ξ n a).1 = endId (shiftSeq ξ 0) t.toNat false := by
        have h1 := hatToHalf0_plane hc.hL hc.hR a
        have h2 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n a) =
            planeVtxOf ξ 0 (hatToHalf0 ξ n a).1 := rfl
        have h3 : planeVtxOf ξ 0 (endId (shiftSeq ξ 0) t.toNat false) =
            (Quot.mk (Glue ξ) (t, false) : Vtx ξ) := by
          rw [planeVtxOf_endId]
          have : (0 : ℤ) + ((t.toNat : ℕ) : ℤ) = t := by omega
          rw [this]
        refine planeVtxOf_injOn ξ 0 (hatToHalf0 ξ n a).2 ⟨_, false, rfl⟩ ?_
        rw [h3, ← hpl, ← h1, h2]
      have hh : leftOutHalf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) t.toNat false) =
          some (lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j)) := by
        rw [← hv]; exact e3
      have hp : leftOutPlane ξ ((0 : ℤ) + ((t.toNat : ℕ) : ℤ)) false = some t := by
        have : (0 : ℤ) + ((t.toNat : ℕ) : ℤ) = t := by omega
        rw [this]; exact hself
      have hx := leftOut_half_plane (n := 0) hc.hV hh hp (by omega)
      have hj : n + jdict (shiftSeq ξ (n : ℤ)) j = t.toNat := by
        have := KState.lamId_inj _ hx
        simpa using this
      have hend : endId (Zhat (shiftSeq ξ (n : ℤ))) j true = a'.1 := by
        rw [edgeEnd_lamId] at e2; exact Option.some.inj e2
      rw [hatPlaneVtx_eq hc.hL hc.hR hend]
      have hq : (Quot.mk (Glue ξ) (t', false) : Vtx ξ) = Quot.mk (Glue ξ) (t, true) :=
        leftOutPlane_vtx hb'
      rw [hq]
      have : (n : ℤ) + ((jdict (shiftSeq ξ (n : ℤ)) j : ℕ) : ℤ) = t := by omega
      rw [this]

end BipolarBusemann.Internal.Section4

end
