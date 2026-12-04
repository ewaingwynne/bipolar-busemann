module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidHdetSetStage
public import BipolarBusemann.Internal.Section4.BR2QCanon
public import BipolarBusemann.Internal.Section4.Lemma413Times
public import BipolarBusemann.Internal.Section4.RigidHdetStructShared
public import BipolarBusemann.Internal.Section4.RigidHdetStructFinal
public import BipolarBusemann.Internal.Section4.ContainTau

/-!
# `BallDet` set identifications, part 5: the lower-right boundary is made of `S_1` edges (packet BD-S)

* `east_b_S1c`: an east step with empty upper-right list creates an edge `λ_{m+1}` of the lower-right boundary,
  which is created at an `S_1` time (`S1c`); otherwise `R` would reach a new minimum inside an `S_2` block.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Infrastructure.Walk

variable {ζ : ℕ → Step}

theorem east_b_S1c (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {m : ℕ}
    (hz : ζ m = Step.east) (hUR : (stageN ζ m).UR = []) : S1c ζ (lamId ζ (m + 1)) := by
  have hstep : (stageN ζ m).step Step.east = (stageN ζ m).stepEast := rfl
  have hlam : lamId ζ (m + 1) = (stageN ζ m).E.length := by
    rw [lamId_succ, hz, hstep]; exact active_stepEast_nil hUR
  have hE : (stageN ζ (m + 1)).E.length = (stageN ζ m).E.length + 1 := by
    rw [stageN_succ413, hz, hstep, (stepEast_nil_fields _ hUR).1]
    simp
  refine ⟨m + 1, ?_, ?_, Or.inr (by rw [hlam]; simp)⟩
  · obtain ⟨i, ⟨h1, h2⟩, -⟩ := partition_times hL hR (m + 1)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [tmSeq_even, show 2 * k + 1 = 2 * k + 1 from rfl, tmSeq_odd] at *
      exact ⟨k, h1, h2⟩
    · exfalso
      rw [tmSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tmSeq_even] at *
      have h3 := Rw2_gt_between hL hR k (m + 1) h1 h2
      have h4 : Rw2 ζ (m + 1) = Rw2 ζ m - 1 := by
        rw [Rw2_succ, hz]; simp [Step.vec]; ring
      have h5 := (lengths_stageN ζ m).2.2
      rw [hUR] at h5
      have h6 := walkMin_le (fun j => (ZwalkN ζ j).2) (j := NLk ζ k - 1) (n := m) (by omega)
      simp only [List.length_nil, Nat.cast_zero] at h5
      have h7 : Rw2 ζ (NLk ζ k - 1) = (ZwalkN ζ (NLk ζ k - 1)).2 := rfl
      have h8 : Rw2 ζ m = (ZwalkN ζ m).2 := rfl
      omega
  · rw [hlam]; omega

variable {ξ : ℤ → Step} {n : ℕ}

/-- **The activated upper-right stubs of `M_{0,n}` are images of edges of `M(ẑ)`.**  An upper-right stub `e` of the
stage `n` which is later on the upper-left list is the edge `λ_{n+j+1}` created by an east step with empty
upper-right list of the shifted walk (the first non-activated stub is not shared), hence an `S_1` edge of
`M_{n,∞}`, hence `ι` of an edge of `M(ẑ)`. -/
theorem stub_hat (hc : CmpCtx ξ n) {e t1 : ℕ} (he : e ∈ (stageN (shiftSeq ξ 0) n).UR)
    (hUL : e ∈ (stageN (shiftSeq ξ 0) t1).UL) (hn : n ≤ t1) :
    ∃ i, hatEdgeId ξ n (lamId (Zhat (shiftSeq ξ (n : ℤ))) i) = e := by
  classical
  set ζ0 := shiftSeq ξ 0 with hζ0
  -- `e` is not in `UR` at time `t1`
  have hnUR : e ∉ (stageN ζ0 t1).UR := by
    intro h
    have hw := (good_stageN ζ0 t1).inv.wf
    have h1 := hw.ul _ hUL
    have h2 := hw.ur _ h
    rw [h1] at h2; simp at h2
  have hex : ∃ d, e ∉ (stageN ζ0 (n + d)).UR := ⟨t1 - n, by rw [show n + (t1 - n) = t1 by omega]; exact hnUR⟩
  have hd0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    exact this he
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 : e ∈ (stageN ζ0 (n + j)).UR := by
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    push Not at this; exact this
  have h2 : e ∉ (stageN ζ0 (n + j + 1)).UR := by
    have := Nat.find_spec hex
    rw [hj] at this
    simpa [Nat.add_assoc] using this
  -- the step at time `n + j` is an east step popping `e`
  have hstepe : ζ0 (n + j) = Step.east ∧ ∃ UR', (stageN ζ0 (n + j)).UR = e :: UR' := by
    rw [stageN_succ413] at h2
    rcases hz : ζ0 (n + j) with _ | ⟨x, y⟩
    · refine ⟨rfl, ?_⟩
      rw [hz] at h2
      have hstep : (stageN ζ0 (n + j)).step Step.east = (stageN ζ0 (n + j)).stepEast := rfl
      rw [hstep] at h2
      cases hUR : (stageN ζ0 (n + j)).UR with
      | nil => rw [hUR] at h1; simp at h1
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR).2.2.1] at h2
        rw [hUR] at h1
        rcases List.mem_cons.mp h1 with h | h
        · exact ⟨UR', by rw [h]⟩
        · exact absurd h h2
    · exfalso
      rw [hz] at h2
      have hstep : (stageN ζ0 (n + j)).step (Step.face x y) = (stageN ζ0 (n + j)).stepFace x y := rfl
      rw [hstep, stepFace_UR] at h2
      exact h2 (List.mem_append_right _ h1)
  obtain ⟨hzE, UR', hUR'⟩ := hstepe
  have hlam : lamId ζ0 (n + j + 1) = e := by
    rw [lamId_succ, hzE]
    have hstep : (stageN ζ0 (n + j)).step Step.east = (stageN ζ0 (n + j)).stepEast := rfl
    rw [hstep]; exact active_stepEast_cons hUR'
  -- the lockstep structure
  obtain ⟨π, ψ, k, r, hE, hC, hF, hI, hSh⟩ := glue_iface ζ0 n j
  have hT := good_stageN ζ0 n
  have heold : e < (stageN ζ0 n).E.length := Internal.LocalLimit.Exhaust.edge_lt_of_mem_UR he
  obtain ⟨X, hX, hXnew⟩ := hF.ur
  have hXnil : X = [] := by
    cases X with
    | nil => rfl
    | cons x X' =>
      exfalso
      rw [hUR'] at hX
      have : x = e := (List.cons.inj hX).1.symm
      have := hXnew x List.mem_cons_self
      omega
  rw [hXnil, List.nil_append, hUR'] at hX
  have hrlt : r < (stageN ζ0 n).UR.length := by
    have : (stageN ζ0 n).UR.drop r ≠ [] := by rw [← hX]; simp
    by_contra hcon
    exact this (List.drop_eq_nil_of_le (by omega))
  have heUR : e = (stageN ζ0 n).UR[r] := by
    have := congrArg List.head? hX
    rw [List.head?_drop] at this
    simpa [List.getElem?_eq_getElem hrlt] using this
  obtain ⟨-, hns⟩ := stub_not_shared hT (k := k) hrlt
  have hsUR : (stageN (shiftN n ζ0) j).UR = [] := by
    obtain ⟨Q, hQ⟩ := hE.emb.ur
    cases hs : (stageN (shiftN n ζ0) j).UR with
    | nil => rfl
    | cons w s' =>
      exfalso
      rw [hs, hUR'] at hQ
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hQ
      have hwlt : w < (stageN (shiftN n ζ0) j).E.length :=
        Internal.LocalLimit.Exhaust.edge_lt_of_mem_UR (by rw [hs]; exact List.mem_cons_self)
      have hπ : π w = e := hQ.1.symm
      have := hSh w hwlt (by rw [hπ]; exact heold)
      rw [hπ] at this
      rcases this with h | h
      · exact (stub_not_shared hT (k := k) hrlt).1 (heUR ▸ h)
      · exact hns (heUR ▸ h)
  have hzs : shiftSeq ξ (n : ℤ) = shiftN n ζ0 := shiftSeq_natCast ξ n
  have hzj : (shiftSeq ξ (n : ℤ)) j = Step.east := by
    rw [hzs]; simpa [shiftN] using hzE
  have hs1 := east_b_S1c hc.hL hc.hR hzj (by rw [hzs]; exact hsUR)
  obtain ⟨i, hi⟩ := canon_surj hc.hL hc.hR ⟨j + 1, rfl⟩ hs1
  have hij : jdict (shiftSeq ξ (n : ℤ)) i = j + 1 := KState.lamId_inj _ hi
  refine ⟨i, ?_⟩
  rw [hatEdgeId_lam, hij, ← hlam]
  congr 1

end BipolarBusemann.Internal.Section4

end
