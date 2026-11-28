module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoLocal
public import BipolarBusemann.Internal.Section4.BetaVtx
public import BipolarBusemann.Internal.Section4.BetaPn

/-!
# GEO-D: paths and vertices (helpers for the face comparison)

* `rightInPlane_vtx`: the head of the rightmost incoming edge is the vertex;
* `rightInPath_succ_right`: appending one step to the rightmost in-path;
* `rightInPath_head`, `rightPath_reach`: the edges of the rightmost in-path and of the rightmost
  path, as paths of the quiver `PStep`.
-/

@[expose] public section

namespace BipolarBusemann

open KState Filter Relation Internal.LocalLimit.Ball

/-- The head of the rightmost incoming edge at `[(j, σ)]` is `[(j, σ)]`. -/
theorem rightInPlane_vtx {ξ : ℤ → Step} {j : ℤ} {σ : Bool} {t : ℤ}
    (h : rightInPlane ξ j σ = some t) :
    Quot.mk (Glue ξ) (t, true) = Quot.mk (Glue ξ) (j, σ) := by
  refine planeLim_vtx KState.rightIn true ?_ h
  intro s v e he
  unfold KState.rightIn at he
  split at he
  · rename_i d hd
    simp only [Option.some.injEq] at he
    subst he
    have hmem : d ∈ (s.inDarts v).filter s.isRightIn := by rw [hd]; simp
    rw [List.mem_filter] at hmem
    obtain ⟨hlt, hp, hv⟩ := KState.mem_inDarts.mp hmem.1
    have hodd : d % 2 = 1 := by
      have := hp; unfold KState.presentBwd at this; simp at this; exact this.1
    refine ⟨by omega, ?_⟩
    have : 2 * (d / 2) + 1 = d := by omega
    simpa [this] using hv
  · simp at he

variable {ζ : ℤ → Step}

/-- Appending one step to the rightmost in-path. -/
theorem rightInPath_succ_right (n : ℕ) (q : ℤ × Bool) (p : ℤ)
    (h : rightInPathPlane ζ n q = some p) :
    rightInPathPlane ζ (n + 1) q = rightInPlane ζ p false := by
  induction n generalizing q with
  | zero =>
    simp only [rightInPathPlane] at h ⊢
    rw [h]; rfl
  | succ n ih =>
    simp only [rightInPathPlane] at h ⊢
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
    rw [ht0]
    simp only [Option.bind_some]
    exact ih (t0, false) ht1

/-- Heads along the rightmost in-path. -/
theorem rightInPath_head (n : ℕ) (q : ℤ × Bool) (p : ℤ)
    (h : rightInPathPlane ζ (n + 1) q = some p) :
    ∃ p0, rightInPathPlane ζ n q = some p0 ∧
      (Quot.mk (Glue ζ) (p, true) : Vtx ζ) = Quot.mk (Glue ζ) (p0, false) := by
  have hk : ∃ p0, rightInPathPlane ζ n q = some p0 := by
    induction n generalizing q with
    | zero =>
      simp only [rightInPathPlane] at h ⊢
      obtain ⟨t0, ht0, -⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨t0, ht0⟩
    | succ n ih =>
      simp only [rightInPathPlane] at h ⊢
      obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p0, hp0⟩ := ih (t0, false) ht1
      exact ⟨p0, by rw [ht0]; exact hp0⟩
  obtain ⟨p0, hp0⟩ := hk
  refine ⟨p0, hp0, ?_⟩
  rw [rightInPath_succ_right n q p0 hp0] at h
  exact rightInPlane_vtx h

theorem rightInPath_zero_head (q : ℤ × Bool) (p : ℤ) (h : rightInPathPlane ζ 0 q = some p) :
    (Quot.mk (Glue ζ) (p, true) : Vtx ζ) = Quot.mk (Glue ζ) q :=
  rightInPlane_vtx h

/-- The edges of the rightmost path from `q` are reachable from `q`. -/
theorem rightPath_reach (n : ℕ) (q : ℤ × Bool) (p : ℤ) (h : rightPathPlane ζ n q = some p) :
    ReflTransGen (PStep ζ) (Quot.mk (Glue ζ) q) (Quot.mk (Glue ζ) (p, false)) ∧
      ReflTransGen (PStep ζ) (Quot.mk (Glue ζ) q) (Quot.mk (Glue ζ) (p, true)) := by
  induction n generalizing q with
  | zero =>
    have hv : (Quot.mk (Glue ζ) (p, false) : Vtx ζ) = Quot.mk (Glue ζ) q := rightOutPlane_vtx h
    refine ⟨by rw [hv]; exact ReflTransGen.refl, ?_⟩
    rw [← hv]
    exact ReflTransGen.single ⟨p, rfl, rfl⟩
  | succ n ih =>
    simp only [rightPathPlane] at h
    obtain ⟨t0, ht0, ht1⟩ := Option.bind_eq_some_iff.mp h
    have hv : (Quot.mk (Glue ζ) (t0, false) : Vtx ζ) = Quot.mk (Glue ζ) q := rightOutPlane_vtx ht0
    obtain ⟨h1, h2⟩ := ih (t0, true) ht1
    have hs : ReflTransGen (PStep ζ) (Quot.mk (Glue ζ) q) (Quot.mk (Glue ζ) (t0, true)) := by
      rw [← hv]
      exact ReflTransGen.single ⟨t0, rfl, rfl⟩
    exact ⟨hs.trans h1, hs.trans h2⟩

end BipolarBusemann

end
