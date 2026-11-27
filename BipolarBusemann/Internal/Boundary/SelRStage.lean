module

public import Mathlib
public import BipolarBusemann.Internal.Boundary.SelRKeep

/-!
# Lemma 2.13, boundaries: the right selector (KR) along a run (packet IN3)

If an edge `e` of `UR (stageN ζ N)` is activated at the index `k` (that is `lamId ζ k = e`), then in
every stage `m ≥ k` the rightmost outgoing edge at the tail of `e` is `e`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem RQ.activate {s : KState} (hs : Good s) (hU : URF s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : RQ (s.step Step.east) ((s.edge e).tail) e := by
  have hw := hs.inv.wf
  have hmem : e ∈ s.UR := by simp [hUR]
  have helt := hw.lt e (by simp [hmem])
  obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
  have hv : (s.edge e).tail ∈ urV s := Inv.tail_mem_urV hs.inv hmem
  obtain ⟨rl, hrl, hrl2⟩ := hU e hmem
  obtain ⟨z, hz⟩ := rl_odd_of_face hs.inv hrl hrl2
  refine ⟨?_, hem, (hth e).1, ?_, ⟨z, ?_⟩, ?_⟩
  · show e < s.stepEast.E.length
    omega
  · show 2 * e + 1 ∉ s.stepEast.outerCycle
    rw [mem_outerCycle_iff]
    rintro (⟨a, _, h⟩ | ⟨a, _, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · omega
    · omega
    · rw [hLR] at ha
      have : a = e := by omega
      subst this
      have h1 := hw.lr a ha
      have h2 := hw.ur a hmem
      rw [h1] at h2; exact absurd h2 (by simp)
    · rw [hLL] at ha
      have : a = e := by omega
      subst this
      exact hs.inv.disj a hmem ha
  · show s.stepEast.phi? (2 * e + 1) = _
    rw [phi?_stepEast_cons s hUR]; exact hz
  · intro d hd hp hvd hne
    exfalso
    have hd' : d < 2 * s.E.length := by
      have : d < 2 * s.stepEast.E.length := hd
      omega
    obtain ⟨hev, hdd⟩ := (presentFwd_iff hd).mp hp
    have hf : d / 2 ≠ e := by omega
    have hm0 : (s.edge (d / 2)).missing = false := by
      have := hmiss (d / 2) hf
      have h2 : ((s.step Step.east).edge (d / 2)).missing = (s.stepEast.edge (d / 2)).missing := rfl
      rw [← this]; exact hdd
    have hflt : d / 2 < s.E.length := by omega
    have h1 : (s.step Step.east).vt d = (s.edge (d / 2)).tail := by
      have := (hth (d / 2)).1
      simp only [vt, hev, if_true]
      exact this
    rw [h1] at hvd
    exact hs.inv.snk_pres _ hflt hm0 (by rw [hvd]; exact hv)

/-- The edge activated at the step `k - 1 → k` was the head of `UR`, and the step is east. -/
theorem activation_east (ζ : ℕ → Step) {N k e : ℕ} (hNk : N < k) (heN : e < (stageN ζ N).E.length)
    (hl : lamId ζ k = e) :
    ∃ j UR', k = j + 1 ∧ N ≤ j ∧ ζ j = Step.east ∧ (stageN ζ j).UR = e :: UR' := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hNj : N ≤ j := by omega
  have hEj := stageN_E_mono ζ hNj
  refine ⟨j, ?_⟩
  have hs := (good_stageN ζ j).inv
  rw [lamId_succ] at hl
  cases hz : ζ j with
  | face x y =>
    exfalso
    rw [hz] at hl
    have : ((stageN ζ j).step (Step.face x y)).active = (stageN ζ j).E.length + fm (stageN ζ j) x :=
      active_stepFace _ _ _
    omega
  | east =>
    rw [hz] at hl
    cases hUR : (stageN ζ j).UR with
    | nil =>
      exfalso
      have : ((stageN ζ j).step Step.east).active = (stageN ζ j).E.length := active_stepEast_nil hUR
      omega
    | cons e0 UR' =>
      have : ((stageN ζ j).step Step.east).active = e0 := active_stepEast_cons hUR
      rw [this] at hl
      subst hl
      exact ⟨UR', rfl, hNj, rfl, rfl⟩

/-- **KR along a run.** -/
theorem rightOut_after_activation (ζ : ℕ → Step) {N k e : ℕ} (hNk : N < k)
    (heN : e < (stageN ζ N).E.length) (hl : lamId ζ k = e) :
    ∀ m, k ≤ m → (stageN ζ m).rightOut ((stageN ζ N).edge e).tail = some e := by
  obtain ⟨j, UR', rfl, hNj, hz, hUR⟩ := activation_east ζ hNk heN hl
  have hg := good_stageN ζ j
  have hU := (rl_stageN_inv ζ j).1
  have hq := RQ.activate hg hU hUR
  have htl : ((stageN ζ j).edge e).tail = ((stageN ζ N).edge e).tail :=
    (stageN_edge_ends ζ hNj heN).1
  rw [htl] at hq
  have hst : stageN ζ (j + 1) = (stageN ζ j).step Step.east := by
    rw [stageN_succ, hz]
  rw [← hst] at hq
  have key : ∀ m, j + 1 ≤ m → RQ (stageN ζ m) ((stageN ζ N).edge e).tail e := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hq
    | succ m hm ih => exact ih.step (good_stageN ζ m) (ζ m)
  intro m hm
  exact (key m hm).rightOut

end KState

end BipolarBusemann

end
