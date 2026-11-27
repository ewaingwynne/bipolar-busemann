module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleFace
public import BipolarBusemann.Internal.Infinite.StepLoc

/-!
# Stability of `phi` on reverse darts of present edges (packet LL-T1)
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem rl_outer_last {s : KState} {d z0 : ℕ} (hz : s.LR.head? = some z0)
    (h : s.outerCycle.getLast? = some d) :
    ∃ e, d = 2 * e + 1 ∧ (s.LL.head? = some e ∨ (s.LL = [] ∧ s.LR.head? = some e)) := by
  unfold outerCycle at h
  cases hLL : s.LL with
  | nil =>
    rw [hLL] at h
    simp only [List.reverse_nil, List.map_nil, List.append_nil, List.getLast?_append,
      List.getLast?_map, List.getLast?_reverse, hz, Option.map_some, Option.some_or,
      Option.some.injEq] at h
    exact ⟨z0, h.symm, Or.inr ⟨rfl, hz⟩⟩
  | cons a L =>
    rw [hLL] at h
    simp only [List.reverse_cons, List.getLast?_append, List.getLast?_map, List.map_append,
      List.map_cons, List.map_nil, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at h
    exact ⟨a, h.symm, Or.inl rfl⟩

/-- The reverse dart of a present edge other than the initial one is never the last outer dart. -/
theorem rl_not_outer_last {s : KState} (hs : Inv s) (hLR : s.LR.head? = some 0) {f : ℕ}
    (hf0 : f ≠ 0) (hfl : f < s.E.length) (hfp : (s.edge f).missing = false) :
    s.outerCycle.getLast? ≠ some (2 * f + 1) := by
  intro h
  obtain ⟨e, he, hcase⟩ := rl_outer_last hLR h
  have hef : e = f := by omega
  subst hef
  rcases hcase with h1 | ⟨_, h1⟩
  · have hmem : e ∈ s.LL := by
      cases hLL : s.LL with
      | nil => simp [hLL] at h1
      | cons a L => rw [hLL] at h1; simp at h1; simp [h1]
    have := hs.wf.ll e hmem
    rw [hfp] at this; exact absurd this (by simp)
  · rw [hLR] at h1; exact hf0 (by simpa using h1.symm)

theorem rl_phi?_step_odd {s : KState} (hs : Inv s) (hLR : s.LR.head? = some 0) (t : Step) {f y : ℕ}
    (hf0 : f ≠ 0) (hfp : (s.edge f).missing = false) (h : s.phi? (2 * f + 1) = some y) :
    (s.step t).phi? (2 * f + 1) = some y := by
  have hd := rl_lt_of_phi? hs h
  have hfl : f < s.E.length := by omega
  have hR := rl_not_outer_last hs hLR hf0 hfl hfp
  cases t with
  | east =>
    show s.stepEast.phi? (2 * f + 1) = some y
    cases hUR : s.UR with
    | cons e UR' => rw [phi?_stepEast_cons s hUR]; exact h
    | nil =>
      rw [rl_phi?_stepEast_nil_old hs hUR (by omega) hR hd]; exact h
  | face x y' =>
    show (s.stepFace x y').phi? (2 * f + 1) = some y
    rw [rl_phi?_stepFace_old hs x y' (fun g _ _ => by omega) (by omega) hR hd]; exact h

theorem rl_present_step {s : KState} (hs : Good s) (t : Step) {f : ℕ} (hfl : f < s.E.length)
    (hfp : (s.edge f).missing = false) :
    f < (s.step t).E.length ∧ ((s.step t).edge f).missing = false :=
  ⟨(Loc.step hs t).lt f hfl, (Loc.step hs t).pres f hfl hfp⟩

end KState

end BipolarBusemann

end
