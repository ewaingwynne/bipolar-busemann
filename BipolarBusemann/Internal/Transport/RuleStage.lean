module

public import Mathlib
public import BipolarBusemann.Internal.Transport.RuleBI

/-!
# The east-block invariant along the stages (packet LL-T1)

Stage invariants (`LR` starts with the initial edge, the initial edge is present, the edges of `UR` lie on the
left boundary of recorded faces) and the creation of `BI` at an east step.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Every edge of `UR` is a missing edge of the left boundary of a recorded face. -/
def URF (s : KState) : Prop := ∀ e ∈ s.UR, ∃ rl ∈ s.faces, e ∈ rl.2.tail

theorem URF.step {s : KState} (h : URF s) (t : Step) : URF (s.step t) := by
  cases t with
  | east =>
    show URF s.stepEast
    cases hUR : s.UR with
    | nil =>
      intro e he
      rw [(stepEast_nil_fields s hUR).2.2.1] at he
      simp at he
    | cons e0 UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e0 UR' hUR
      intro e he
      rw [hUR'] at he
      rw [hfa]
      exact h e (by rw [hUR]; exact List.mem_cons_of_mem _ he)
  | face x y =>
    show URF (s.stepFace x y)
    intro e he
    rw [stepFace_UR, List.mem_append] at he
    rw [stepFace_faces]
    rcases he with he | he
    · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      simpa using he
    · obtain ⟨rl, hrl, hrl2⟩ := h e he
      exact ⟨rl, List.mem_append_left _ hrl, hrl2⟩

theorem rl_stageN_inv (ζ : ℕ → Step) (k : ℕ) :
    URF (stageN ζ k) ∧ (stageN ζ k).LR.head? = some 0 ∧
      ((stageN ζ k).edge 0).missing = false ∧ 0 < (stageN ζ k).E.length := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [stageN, init], ?_, ?_⟩
    · intro e he; simp [stageN, init] at he
    · simp [stageN, init, edge_def]
    · simp [stageN, init]
  | succ k ih =>
    obtain ⟨h1, h2, h4, h5⟩ := ih
    have hg := good_stageN ζ k
    have := rl_present_step hg (ζ k) h5 h4
    refine ⟨h1.step _, rl_LR_head_step h2 _, this.2, this.1⟩

/-- Creation of the east-block invariant at an east step. -/
theorem BI.create {s : KState} (hs : Good s) (hURF : URF s)
    (h0 : (s.edge 0).missing = false) (h5 : 0 < s.E.length) :
    BI (s.step Step.east) s.active (s.step Step.east).active := by
  show BI s.stepEast s.active s.stepEast.active
  cases hUR : s.UR with
  | cons e0 UR' =>
    rw [active_stepEast_cons hUR]
    have hmem : e0 ∈ s.UR := by simp [hUR]
    have hmiss := hs.inv.wf.ur e0 hmem
    have hlt := hs.inv.wf.lt e0 (by simp [hmem])
    have hne0 : e0 ≠ 0 := by intro h; rw [h, h0] at hmiss; simp at hmiss
    obtain ⟨hedge1, hedge2, hlen, hpres⟩ := stepEast_cons_edge hs.inv.wf hUR
    obtain ⟨rl, hrl, hrl2⟩ := hURF e0 hmem
    obtain ⟨z, hz⟩ := rl_odd_of_face hs.inv hrl hrl2
    refine ⟨[e0], e0, rfl, rfl, ?_, rl_phi?_east_cons hs.inv hUR, ?_, ⟨z, ?_⟩⟩
    · intro f hf
      have : f = e0 := by simpa using hf
      subst this
      exact ⟨hne0, by omega, hpres⟩
    · intro i hi; simp at hi
    · rw [phi?_stepEast_cons s hUR]; exact hz
  | nil =>
    rw [active_stepEast_nil hUR]
    obtain ⟨hE, hUL, hUR', hLR', hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
    have hLRne : s.LR ≠ [] := hs.inv.lrne
    obtain ⟨z, hz⟩ : ∃ z, s.LR.getLast? = some z := by
      cases h : s.LR.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hLRne
      | some z => exact ⟨z, rfl⟩
    obtain ⟨h1, h2, h3⟩ := rl_phi?_east_nil hs.inv hUR hz
    have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
    have hmiss : (s.stepEast.edge s.E.length).missing = false := by simp [edge_def, hE]
    refine ⟨[s.E.length], s.E.length, rfl, rfl, ?_, h1, ?_, ⟨z, h3⟩⟩
    · intro f hf
      have : f = s.E.length := by simpa using hf
      subst this
      exact ⟨by omega, by omega, hmiss⟩
    · intro i hi; simp at hi

/-- The east-block invariant at every stage after the creation of `λ_{n+1}` by an east step. -/
theorem BI_stageN (ζ : ℕ → Step) {n : ℕ} (hn : ζ n = Step.east) :
    ∀ k, n + 1 ≤ k → BI (stageN ζ k) (lamId ζ n) (lamId ζ (n + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨h1, _, h3, h4⟩ := rl_stageN_inv ζ n
    have := BI.create (good_stageN ζ n) h1 h3 h4
    show BI ((stageN ζ n).step (ζ n)) (stageN ζ n).active ((stageN ζ n).step (ζ n)).active
    rw [hn]; exact this
  | succ k hk ih =>
    show BI ((stageN ζ k).step (ζ k)) _ _
    exact BI.step (good_stageN ζ k) (rl_stageN_inv ζ k).2.1 _ ih
      (lamId_ne_of_lt ζ (by omega))

end KState

end BipolarBusemann

end
