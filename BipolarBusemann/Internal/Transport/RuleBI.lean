module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleStable

/-!
# The east-block invariant `BI` (packet LL-T1)

For an edge `e = λ_n` created by an east step from `g = λ_{n-1}`, the outgoing darts at the tail of `e`
form a block `2 f₀, …, 2 f_r` (`f₀ = e`) with `phi (2 g) = 2 f_r`, `phi (2 f_{i+1} + 1) = 2 f_i`, and
`phi (2 e + 1)` a reverse dart.  This persists under every later step.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The east-block invariant of the pair `(g, e)` in the state `s`. -/
def BI (s : KState) (g e : ℕ) : Prop :=
  ∃ F : List ℕ, ∃ fl : ℕ, F.head? = some e ∧ F.getLast? = some fl ∧
    (∀ f ∈ F, f ≠ 0 ∧ f < s.E.length ∧ (s.edge f).missing = false) ∧
    s.phi? (2 * g) = some (2 * fl) ∧
    (∀ i (h : i + 1 < F.length), s.phi? (2 * F[i + 1] + 1) = some (2 * F[i])) ∧
    ∃ z, s.phi? (2 * e + 1) = some (2 * z + 1)

theorem rl_LR_head_step {s : KState} (h : s.LR.head? = some 0) (t : Step) :
    (s.step t).LR.head? = some 0 := by
  obtain ⟨l, hl⟩ := step_LR_prefix s t
  cases hLR : s.LR with
  | nil => simp [hLR] at h
  | cons a L =>
    rw [hLR] at hl h
    rw [← hl]; simpa using h

theorem rl_fm_zero {s : KState} {x : ℕ} (hj : 0 < fj s x) : fm s x = 0 := by
  unfold fj fm faceJ faceM at *
  omega

/-- Persistence of the east-block invariant under one step, as long as `g` is not the active edge. -/
theorem BI.step {s : KState} (hs : Good s) (hLR : s.LR.head? = some 0) (t : Step) {g e : ℕ}
    (h : BI s g e) (hg : g ≠ s.active) : BI (s.step t) g e := by
  obtain ⟨F, fl, hhd, hlast, hF, hpg, hchain, z, hz⟩ := h
  have hpres : ∀ f ∈ F, f < (s.step t).E.length ∧ ((s.step t).edge f).missing = false :=
    fun f hf => rl_present_step hs t (hF f hf).2.1 (hF f hf).2.2
  have hst : ∀ f ∈ F, ∀ y, s.phi? (2 * f + 1) = some y → (s.step t).phi? (2 * f + 1) = some y :=
    fun f hf y hy => rl_phi?_step_odd hs.inv hLR t (hF f hf).1 (hF f hf).2.2 hy
  have heF : e ∈ F := List.mem_of_mem_head? hhd
  have hglt : 2 * g < 2 * s.E.length := rl_lt_of_phi? hs.inv hpg
  have hne : F ≠ [] := by intro h; rw [h] at hhd; simp at hhd
  -- the case where `phi (2 g)` is unchanged and `F` is kept
  have key : (s.step t).phi? (2 * g) = some (2 * fl) → BI (s.step t) g e := by
    intro h2g
    refine ⟨F, fl, hhd, hlast, fun f hf => ⟨(hF f hf).1, (hpres f hf).1, (hpres f hf).2⟩, h2g, ?_, ?_⟩
    · intro i hi
      exact hst _ (List.getElem_mem _) _ (hchain i hi)
    · obtain ⟨z', hz'⟩ : ∃ z', s.phi? (2 * e + 1) = some (2 * z' + 1) := ⟨z, hz⟩
      exact ⟨z', hst e heF _ hz'⟩
  cases t with
  | east =>
    apply key
    show s.stepEast.phi? (2 * g) = some (2 * fl)
    cases hUR : s.UR with
    | cons e0 UR' => rw [phi?_stepEast_cons s hUR]; exact hpg
    | nil =>
      have hR : s.outerCycle.getLast? ≠ some (2 * g) := by
        intro hh
        obtain ⟨e', he', _⟩ := rl_outer_last hLR hh
        omega
      rw [rl_phi?_stepEast_nil_old hs.inv hUR (by omega) hR hglt]; exact hpg
  | face x y =>
    by_cases hP : 0 < fj s x ∧ s.UL[fj s x - 1]? = some g
    · -- the block is extended by the new active edge
      obtain ⟨hj0, hg1⟩ := hP
      have hm0 : fm s x = 0 := rl_fm_zero hj0
      have hk : 0 < s.UL.length := List.length_pos_iff.mpr hs.inv.wf.ne
      have hjl : fj s x < s.UL.length := faceJ_lt x hk
      obtain ⟨u, hu⟩ : ∃ u, s.UL[fj s x]? = some u := ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨hold, hnew⟩ := rl_stepFace_phi?_lastP hs.inv x y hj0 hg1 hu
      have hlam1 := rl_stepFace_phi?_lam1 hs.inv x y hm0 hu
      have hufl : u = fl := by
        rw [hpg] at hold; simpa using hold.symm
      subst hufl
      have hElen : (s.stepFace x y).E.length = s.E.length + fm s x + 1 + y := face_len s x y
      have hE0 : 0 < s.E.length := by
        have := hs.inv.wf.lt s.active (by simp [hs.inv.wf.active_mem]); omega
      have hlam_miss : ((s.stepFace x y).edge (s.E.length + fm s x)).missing = false := by
        rw [face_lam]; simp [faceLam]
      have hne' : F ≠ [] := hne
      refine ⟨F ++ [s.E.length + fm s x], s.E.length + fm s x, ?_, by simp, ?_, hnew, ?_, ?_⟩
      · rw [List.head?_append]; simp [hhd]
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact ⟨(hF f hf).1, (hpres f hf).1, (hpres f hf).2⟩
        · have : f = s.E.length + fm s x := by simpa using hf
          subst this
          exact ⟨by omega, (show s.E.length + fm s x < (s.stepFace x y).E.length by omega), hlam_miss⟩
      · intro i hi
        by_cases hi2 : i + 1 < F.length
        · rw [List.getElem_append_left hi2, List.getElem_append_left (by omega)]
          exact hst _ (List.getElem_mem _) _ (hchain i hi2)
        · have hi3 : i + 1 = F.length := by simp at hi; omega
          have e1 : (F ++ [s.E.length + fm s x])[i + 1]'hi = s.E.length + fm s x := by
            rw [List.getElem_append_right (by omega)]; simp [hi3]
          have e2 : (F ++ [s.E.length + fm s x])[i]'(by omega) = u := by
            rw [List.getElem_append_left (by omega)]
            have : F[i]'(by omega) = F.getLast hne' := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [this]
            have := List.getLast?_eq_getLast_of_ne_nil hne'
            rw [hlast] at this
            exact (Option.some.inj this).symm
          rw [e1, e2]; exact hlam1
      · obtain ⟨z', hz'⟩ : ∃ z', s.phi? (2 * e + 1) = some (2 * z' + 1) := ⟨z, hz⟩
        exact ⟨z', hst e heF _ hz'⟩
    · apply key
      show (s.stepFace x y).phi? (2 * g) = some (2 * fl)
      have hR : s.outerCycle.getLast? ≠ some (2 * g) := by
        intro hh
        obtain ⟨e', he', _⟩ := rl_outer_last hLR hh
        omega
      rw [rl_phi?_stepFace_old hs.inv x y (fun g0 h0 h1 => by
        intro hd; apply hP; refine ⟨h0, ?_⟩; have : g0 = g := by omega
        rw [← this]; exact h1) (by omega) hR hglt]
      exact hpg

end KState

end BipolarBusemann

end
