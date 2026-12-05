module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1CGlue
public import BipolarBusemann.Internal.Section4.BallDetH1CStar
public import BipolarBusemann.Internal.Section4.BallDetH1CShift
public import BipolarBusemann.Internal.Section4.BallDetH1BHall
public import BipolarBusemann.Internal.Section4.BallDetOld
public import BipolarBusemann.Internal.Section4.RigidCoreGeodSector

/-!
# `h1`: the per-walk data at an east time (packet H1B-F)

Route (decomposition of clause 1 of Lemma 4.5, `k ≥ 1`, `n = τ_k = m + 1`): the step `m` is an east step creating
the boundary edge `λ_n`; `T⁻ = stageN ζ₀ m` is the map of the past without `λ_n`.

1. `M̂'` and `ι '' (left side of q)` are glued along `β_n` inside `M_{n,∞}` (clause 2 for the shifted walk).
2. The glued piece is read in `M_{0,∞}` as the flagged restriction to `D = PrimeEdges ξ n ∪ leftA ξ n q`
   (`piece_shift_eq`).
3. `D` is glued to `T⁻` along the finite path `T⁻.UL` (`ballEq_glueC`), anchored by `star_prev`.

This file:
* `edge_ul_or_face`: an edge of a stage is on the upper-left list or borders a recorded face.
* `oldEdges_lt_east`: the edges bordering an old face are edges of `T⁻`.
* `east_time_struct`: the step before `η_k`, `k ≥ 1`, is an east step from an empty upper-right list.
* `outer_at_east_old`: the outer dart at the frozen vertex `x_k` is the reverse dart of `λ_{η_{k-1}}`.
* `ballEq_glueC`: Stage 3 for a pair of walks.

The per-walk data `H1Walk` and `h1walk_of_good` are in `BallDetH1CMain`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Infrastructure.Walk Relation

/-- an edge of a stage is on the upper-left list or on the boundary of a recorded face -/
theorem edge_ul_or_face (ζ : ℕ → Step) : ∀ K e, e < (stageN ζ K).E.length →
    e ∈ (stageN ζ K).UL ∨ ∃ t, t < K ∧ ∃ x y, ζ t = Step.face x y ∧ ∃ right : Bool,
      (if right then e ∈ (newFace (stageN ζ t) x y).2 else e ∈ (newFace (stageN ζ t) x y).1) := by
  intro K
  induction K with
  | zero =>
    intro e he
    left
    have h0 : stageN ζ 0 = KState.init := rfl
    rw [h0] at he ⊢
    simp only [KState.init, List.length_singleton] at he
    simp only [KState.init, List.mem_singleton]
    omega
  | succ K ih =>
    intro e he
    by_cases hold : e < (stageN ζ K).E.length
    · rcases ih e hold with hU | ⟨t, ht, rest⟩
      · rcases hz : ζ K with _ | ⟨x, y⟩
        · left
          rw [stageN_succ413, hz]
          have hstep : (stageN ζ K).step Step.east = (stageN ζ K).stepEast := rfl
          rw [hstep]
          cases hUR : (stageN ζ K).UR with
          | cons e0 UR' =>
            rw [(stepEast_cons_fields _ e0 UR' hUR).2.1]
            exact List.mem_append_left _ hU
          | nil =>
            rw [(stepEast_nil_fields _ hUR).2.1]
            exact List.mem_append_left _ hU
        · by_cases hmem : e ∈ (stageN ζ K).UL.take (fj (stageN ζ K) x)
          · left
            rw [stageN_face hz, stepFace_UL]
            exact List.mem_append_left _ hmem
          · right
            have hd : e ∈ (stageN ζ K).UL.drop (fj (stageN ζ K) x) := by
              have := hU
              rw [← List.take_append_drop (fj (stageN ζ K) x) (stageN ζ K).UL] at this
              rcases List.mem_append.1 this with h | h
              · exact absurd h hmem
              · exact h
            refine ⟨K, by omega, x, y, hz, false, ?_⟩
            rw [if_neg (by simp)]
            exact List.mem_append_right _ hd
      · exact Or.inr ⟨t, by omega, rest⟩
    · rcases hz : ζ K with _ | ⟨x, y⟩
      · left
        have hstep : (stageN ζ K).step Step.east = (stageN ζ K).stepEast := rfl
        rw [stageN_succ413, hz, hstep] at he ⊢
        cases hUR : (stageN ζ K).UR with
        | cons e0 UR' =>
          rw [(stepEast_cons_fields _ e0 UR' hUR).1, List.length_set] at he
          exact absurd he hold
        | nil =>
          rw [(stepEast_nil_fields _ hUR).1, List.length_append, List.length_singleton] at he
          rw [(stepEast_nil_fields _ hUR).2.1]
          have : e = (stageN ζ K).E.length := by omega
          rw [this]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · right
        have hl := len_face hz
        rw [hl] at he
        refine ⟨K, by omega, x, y, hz, ?_⟩
        by_cases h1 : e < (stageN ζ K).E.length + fm (stageN ζ K) x
        · refine ⟨false, ?_⟩
          rw [if_neg (by simp)]
          exact List.mem_append_left _ (List.mem_map.2 ⟨e - (stageN ζ K).E.length,
            List.mem_range.2 (by omega), by omega⟩)
        · refine ⟨true, ?_⟩
          rw [if_pos rfl]
          by_cases h2 : e = (stageN ζ K).E.length + fm (stageN ζ K) x
          · exact List.mem_cons.2 (Or.inl h2)
          · exact List.mem_cons.2 (Or.inr (List.mem_map.2
              ⟨e - ((stageN ζ K).E.length + fm (stageN ζ K) x + 1), List.mem_range.2 (by omega), by omega⟩))

/-- the edges bordering an old face at the time `m + 1` after an east step are edges of the stage `m` -/
theorem oldEdges_lt_east {ξ : ℤ → Step} {m : ℕ} (hz : shiftSeq ξ 0 m = Step.east) {e : ℕ}
    (he : e ∈ OldEdges ξ (m + 1)) : e < (stageN (shiftSeq ξ 0) m).E.length := by
  obtain ⟨f, ⟨t, ht, x, y, hzt, hf⟩, s, hs⟩ := he
  obtain ⟨t', x', y', hz', hF, hmem⟩ := faceSide_origin _ hs
  have htt : t' = t := by
    have := KState.lamId_inj _ (hF.symm.trans hf); omega
  subst htt
  have htm : t' < m := by
    rcases Nat.lt_or_ge t' m with h | h
    · exact h
    · have : t' = m := by omega
      rw [this, hz] at hz'
      cases hz'
  have hmono := stageN_E_mono (shiftSeq ξ 0) (show t' + 1 ≤ m by omega)
  have hl := len_face hz'
  cases s with
  | true =>
    have h1 : e ∈ (newFace (stageN (shiftSeq ξ 0) t') x' y').2 := by simpa using hmem
    have := (newFace_cr hz' h1).1.1
    omega
  | false =>
    have h1 : e ∈ (newFace (stageN (shiftSeq ξ 0) t') x' y').1 := by simpa using hmem
    have := newFace_left_lt hz' h1
    omega

/-- the step before `η_k`, `k ≥ 1`, is an east step from an empty upper-right list -/
theorem east_time_struct {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℕ} (hk : 0 < k) :
    ∃ m, eta ζ k = m + 1 ∧ ζ m = Step.east ∧ (stageN ζ m).UR = [] := by
  obtain ⟨m, hm, -, hLR, -⟩ := eta_new hR hk
  rcases LR_step_cases ζ m with h | ⟨-, hz, hUR, -⟩
  · rw [h] at hLR
    have := congrArg List.length hLR
    simp at this
  · exact ⟨m, hm, hz, hUR⟩

/-- the outer dart at the frozen vertex `x_k`, `k ≥ 1`, is the reverse dart of `λ_{η_{k-1}}` -/
theorem outer_at_east_old {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℕ} (hk : 0 < k) {K : ℕ}
    (hfz : p41Fz (stageN ζ K) (endId ζ (eta ζ k) false)) {g : ℕ} (hg : g ∈ (stageN ζ K).outerCycle)
    (hv : (stageN ζ K).vt g = endId ζ (eta ζ k) false) : g = 2 * lamId ζ (eta ζ (k - 1)) + 1 := by
  rcases mem_outerCycle_iff.mp hg with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [vt_fwd] at hv
    exact absurd (Or.inl ⟨b, hb, Or.inl hv⟩) hfz.2
  · rw [vt_fwd] at hv
    exact absurd (Or.inr (Or.inl ⟨b, hb, Or.inl hv⟩)) hfz.2
  · rw [vt_bwd] at hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hent := lrEntry_eq ζ hi
    rw [lrEntry_eta hR i] at hent
    have hb' : (stageN ζ K).LR[i] = lamId ζ (eta ζ i) := (Option.some.inj hent).symm
    obtain ⟨-, -, h3⟩ := t17_edge hR i
    have helt : lamId ζ (eta ζ i) < (stageN ζ K).E.length := by
      rw [← hb']; exact (good_stageN ζ K).inv.wf.lt _ (by simp [List.getElem_mem hi])
    have hhead := Option.some.inj ((edgeEnd_head_eq ζ helt).symm.trans h3)
    rw [hb', hhead] at hv
    have hik : i + 1 = k := by
      rcases lt_trichotomy (i + 1) k with h | h | h
      · exact absurd hv (endId_ne_eta hR hk (eta_lt_of_lt hR h))
      · exact h
      · exact absurd hv.symm (endId_ne_eta hR (show 0 < i + 1 by omega) (eta_lt_of_lt hR h))
    rw [hb', ← hik]
    simp
  · exfalso
    have hb' : b ∈ (stageN ζ K).LL.reverse := List.mem_reverse.mpr hb
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hb'
    have hw := ll_dart_vt (ζ := ζ) (K := K) hp
    rw [hv] at hw
    have hx := t17_xk_nat hR k
    have hcast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
    rw [← hcast] at hx
    exact westVtx_ne_east hR (k - 1) hx hw

variable {Z Z' : ℕ → Step}

/-- **Stage 3 for a pair of walks**: the piece `D` (flags `X`, old edges) glued to the old map `T` along `T.UL`,
anchored by the first return of `D` from the reverse dart of the active edge of `T` to the root. -/
theorem ballEq_glueC {r R : ℕ} {D D' X X' : Set ℕ} {e0 e0' v0 v0' : ℕ} {n : ℕ} (T : KState)
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN Z m).1 ≤ c) (hR0 : ∀ c : ℤ, ∃ m, (ZwalkN Z m).2 ≤ c)
    (hL' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).1 ≤ c) (hR0' : ∀ c : ℤ, ∃ m, (ZwalkN Z' m).2 ≤ c)
    (hDe : e0 ∈ D) (hDe' : e0' ∈ D') (hv0 : edgeEnd Z e0 false = some v0)
    (hv0' : edgeEnd Z' e0' false = some v0')
    (hTe : stageN Z n = T) (hTe' : stageN Z' n = T) (hUR : T.UR = [])
    (hSh : ∀ e, e < T.E.length → (e ∈ D ↔ e ∈ T.UL)) (hSh' : ∀ e, e < T.E.length → (e ∈ D' ↔ e ∈ T.UL))
    (hpred : ∃ j1, ∀ j, j1 ≤ j → StageNext (stageN Z (n + j)) D (2 * T.active + 1) (2 * e0))
    (hpred' : ∃ j1, ∀ j, j1 ≤ j → StageNext (stageN Z' (n + j)) D' (2 * T.active + 1) (2 * e0'))
    (hXold : ∀ e ∈ X, e < T.E.length) (hXold' : ∀ e ∈ X', e < T.E.length)
    (hRr : r + T.UL.length + 1 ≤ R)
    (hEq : BallEq R (ballOfSub Z D X e0) (ballOfSub Z' D' X' e0')) :
    BallEq r (ballOfSub Z ({e | e < T.E.length} ∪ D) ∅ e0)
      (ballOfSub Z' ({e | e < T.E.length} ∪ D') ∅ e0') := by
  obtain ⟨y, hy, j0, hlate⟩ := glueB_late hL hR0 hDe hv0 T hTe hUR hSh R
  obtain ⟨y', hy', j0', hlate'⟩ := glueB_late hL' hR0' hDe' hv0' T hTe' hUR hSh' R
  obtain ⟨j1, hj1⟩ := hpred
  obtain ⟨j1', hj1'⟩ := hpred'
  have hyy : y.1 R = y'.1 R := hEq y y' hy hy'
  have hT0 : Good T := hTe ▸ good_stageN Z n
  have hne : 1 ≤ T.UL.length := List.length_pos_iff.2 hT0.inv.wf.ne
  have hPlt : ∀ e ∈ T.UL, e < T.E.length := fun e he => ul_lt_E hT0 he
  have hancL : ∀ d, IsTop T d → ∃ s, s < 2 * T.E.length ∧ s / 2 ∈ T.UL ∧ T.vt s = T.vt d :=
    east_anchor hT0 hUR (P := {e | e ∈ T.UL}) (fun e he => he)
  have hlast := ul_getLast_eq_active hT0 hne
  refine ballEq_of_eventually_restrPartIso (D := {e | e < T.E.length} ∪ D) (X := ∅)
    (D' := {e | e < T.E.length} ∪ D') (X' := ∅) ⟨n + max j0 j1, n + max j0' j1', fun k hk k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', k' = n + j' := ⟨k' - n, by omega⟩
  have hjj : max j0 j1 ≤ j := by omega
  have hjj' : max j0' j1' ≤ j' := by omega
  obtain ⟨G, ⟨N, A, ⟨K⟩, hA⟩, hch, hfl⟩ := hlate j ((le_max_left _ _).trans hjj)
  obtain ⟨G', ⟨N', A', ⟨K'⟩, hA'⟩, hch', hfl'⟩ := hlate' j' ((le_max_left _ _).trans hjj')
  have hp := hj1 j ((le_max_right _ _).trans hjj)
  have hp' := hj1' j' ((le_max_right _ _).trans hjj')
  obtain ⟨f₂, hf₂⟩ := restrPartIso_of_ksub_ballCls K K' (R := R) (by rw [hA, hA', hyy])
  refine ⟨_, restrPartIso_glue_ulchain_pred G G' T.UL hne hRr hPlt hf₂ hSh hSh'
    (by rw [hlast]; exact hp) (by rw [hlast]; exact hp') hch hch' hancL hXold hXold' ?_⟩
  intro e he
  exact (hfl' e he).trans (hfl e he).symm

end BipolarBusemann.Internal.Section4

end
