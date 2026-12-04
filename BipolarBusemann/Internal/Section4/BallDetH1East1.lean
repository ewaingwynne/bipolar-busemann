module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH1Stub
public import BipolarBusemann.Internal.Boundary.TDStage

/-!
# `h1`, step 1a: new and old edges at an east time (packet H1)

Setting: `ζ₀ = shiftSeq ξ 0`, `ζ' = shiftSeq ξ n`, `T = stageN ζ₀ n` with empty upper-right list (an east time
`η_k`, `ur_empty_eta`).

* `ur_ge_east`, `lamId_new_east`: all later upper-right stubs and active edges are new edges (`≥ |T.E|`).
* `ul_old_mono`: an old edge on the upper-left list of a later stage was on the upper-left list of all earlier stages
  after `n` (old edges only leave the list, by consumption).
* `stub_image_dich`: the image of a stub of `M_{n,∞}` is an old edge of `T` (not the old active edge) or a
  lower-left stub of the stage `n + K` of `M_{0,∞}`.
* `prime_edge_image_east`: east variant of `prime_edge_image`: an edge of `PrimeEdges ξ n` present if active and not
  on the upper-left list of the stage `n + K` is an image of an edge of the stage `K` of `M_{n,∞}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Infrastructure.Walk Relation

/-- when the upper-right list is empty at the stage `n`, all later upper-right stubs are new edges -/
theorem ur_ge_east {ζ : ℕ → Step} {n : ℕ} (hUR : (stageN ζ n).UR = []) :
    ∀ t, ∀ e ∈ (stageN ζ (n + t)).UR, (stageN ζ n).E.length ≤ e := by
  intro t
  induction t with
  | zero => intro e he; simp [hUR] at he
  | succ t ih =>
    intro e he
    have hm := stageN_E_mono ζ (show n ≤ n + t by omega)
    rw [← add_assoc, stageN_succ413] at he
    cases hz : ζ (n + t) with
    | east =>
      rw [hz] at he
      have hstep : (stageN ζ (n + t)).step Step.east = (stageN ζ (n + t)).stepEast := rfl
      rw [hstep] at he
      cases hUR' : (stageN ζ (n + t)).UR with
      | nil => rw [(stepEast_nil_fields _ hUR').2.2.1] at he; simp at he
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR').2.2.1] at he
        exact ih e (by rw [hUR']; exact List.mem_cons_of_mem _ he)
    | face x y =>
      rw [hz] at he
      have hstep : (stageN ζ (n + t)).step (Step.face x y) = (stageN ζ (n + t)).stepFace x y := rfl
      rw [hstep, stepFace_UR] at he
      rcases List.mem_append.1 he with h | h
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; omega
      · exact ih e h

/-- all later active edges are new edges -/
theorem lamId_new_east {ζ : ℕ → Step} {n : ℕ} (hUR : (stageN ζ n).UR = []) (i : ℕ) (hi : 1 ≤ i) :
    (stageN ζ n).E.length ≤ lamId ζ (n + i) := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  have hm := stageN_E_mono ζ (show n ≤ n + t by omega)
  rw [← add_assoc]
  rcases lamId_succ_cases ζ (n + t) with h | h
  · omega
  · exact ur_ge_east hUR t _ h

/-- old upper-left edges of a later stage were already upper-left edges of every earlier stage after `n` -/
theorem ul_old_mono {ζ : ℕ → Step} {n : ℕ} (hUR : (stageN ζ n).UR = []) {K : ℕ} :
    ∀ t, K ≤ t → ∀ e, e < (stageN ζ n).E.length → e ∈ (stageN ζ (n + t)).UL → e ∈ (stageN ζ (n + K)).UL := by
  intro t hKt
  induction t, hKt using Nat.le_induction with
  | base => intro e _ he; exact he
  | succ t hKt ih =>
    intro e hold he
    apply ih e hold
    have hm := stageN_E_mono ζ (show n ≤ n + t by omega)
    rw [← add_assoc, stageN_succ413] at he
    cases hz : ζ (n + t) with
    | east =>
      rw [hz] at he
      have hstep : (stageN ζ (n + t)).step Step.east = (stageN ζ (n + t)).stepEast := rfl
      rw [hstep] at he
      cases hUR' : (stageN ζ (n + t)).UR with
      | nil =>
        rw [(stepEast_nil_fields _ hUR').2.1] at he
        rcases List.mem_append.1 he with h | h
        · exact h
        · simp at h; omega
      | cons e0 UR' =>
        rw [(stepEast_cons_fields _ e0 UR' hUR').2.1] at he
        rcases List.mem_append.1 he with h | h
        · exact h
        · simp at h
          have := ur_ge_east hUR t e0 (by rw [hUR']; exact List.mem_cons_self)
          omega
    | face x y =>
      rw [hz] at he
      have hstep : (stageN ζ (n + t)).step (Step.face x y) = (stageN ζ (n + t)).stepFace x y := rfl
      rw [hstep, stepFace_UL] at he
      rcases List.mem_append.1 he with h | h
      · exact List.mem_of_mem_take h
      · simp at h; omega

/-- **Dichotomy for the image of a stub.**  The image of a lower-left stub of `M_{n,∞}` is an old edge of `T` (not the
old active edge) or a lower-left stub of the stage `n + K` of `M_{0,∞}`. -/
theorem stub_image_dich {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ' t') = lamId Z (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN ζ' t) (stageN Z (n + t)) πt ψt ∧
        ∀ e < (stageN ζ' t).E.length, π e = πt e)
    {t x y e : ℕ} (hz : ζ' t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN ζ' t).E.length ≤ e) (h2 : e < (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x) :
    ((π e < (stageN Z n).E.length ∧ π e ≠ lamId Z n) ∨ π e ∈ (stageN Z (n + K)).LL) ∧
      ∀ i', i' ≤ K → π e ≠ lamId Z (n + i') := by
  have hz' : Z (n + t) = Step.face x y := by rw [hζ]; exact hz
  have hna := ll_stub_not_active ζ' hz h1 h2
  have hltK : e < (stageN ζ' K).E.length := by
    have := lamId_lt_ext ζ' (show t + 1 ≤ K by omega)
    have hl : lamId ζ' (t + 1) = (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x := lamId_face hz
    omega
  have hne : ∀ i', i' ≤ K → π e ≠ lamId Z (n + i') := by
    intro i' hi' heq
    rw [← hlam i' hi'] at heq
    have := hV.einj e _ hltK (lamId_lt_ext ζ' hi') heq
    exact hna ⟨i', this.symm⟩
  refine ⟨?_, hne⟩
  obtain ⟨hmem, -⟩ := stub_image_east hζ hV hlam hcoh hz ht h1 h2
  rcases newFace_left hmem with h | h
  · left
    have hUL := List.mem_of_mem_drop h
    have hwf := (good_stageN Z (n + t)).inv.wf
    obtain ⟨i, hi, hie⟩ := present_is_lam Z (n + t) _ (hwf.ul_lt _ hUL) (hwf.ul _ hUL)
    by_cases hin : n ≤ i
    · exfalso
      obtain ⟨i', rfl⟩ : ∃ i', i = n + i' := ⟨i - n, by omega⟩
      exact hne i' (by omega) hie.symm
    · have : lamId Z i < (stageN Z n).E.length := lamId_lt_ext Z (by omega)
      refine ⟨by rw [← hie]; exact this, ?_⟩
      intro heq
      have := KState.lamId_inj _ (hie.trans heq)
      omega
  · right
    have hLL : π e ∈ (stageN Z (n + t + 1)).LL := by
      rw [stageN_face hz', stepFace_LL]
      exact List.mem_append_left _ (List.mem_map.2 ⟨π e - (stageN Z (n + t)).E.length,
        List.mem_range.2 (by omega), by omega⟩)
    exact LL_stageN_mono Z (show n + t + 1 ≤ n + K by omega) _ hLL

/-- **East-time variant of `prime_edge_image`.** -/
theorem prime_edge_image_east {ξ : ℤ → Step} {n : ℕ}
    (hUR : (stageN (shiftSeq ξ 0) n).UR = []) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN (shiftSeq ξ (n : ℤ)) K) (stageN (shiftSeq ξ 0) (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId (shiftSeq ξ (n : ℤ)) t') = lamId (shiftSeq ξ 0) (n + t'))
    {e' : ℕ} (heP : e' ∈ PrimeEdges ξ n) (hlt : e' < (stageN (shiftSeq ξ 0) (n + K)).E.length)
    (hfp : IsActiveEdge (shiftSeq ξ 0) e' → ((stageN (shiftSeq ξ 0) (n + K)).edge e').missing = false)
    (hnUL : e' ∉ (stageN (shiftSeq ξ 0) (n + K)).UL) :
    ∃ e, e < (stageN (shiftSeq ξ (n : ℤ)) K).E.length ∧ π e = e' := by
  have hζ := shiftSeq_west (ξ := ξ) n
  obtain ⟨f, hP, σ, hσ⟩ := heP
  obtain ⟨J, hJ1, rfl, -⟩ := prime_face_id hP
  obtain ⟨t', x, y, hz, hF, hmem⟩ := faceSide_origin _ hσ
  have ht' : t' + 1 = n + J := KState.lamId_inj _ hF.symm
  obtain ⟨t, rfl⟩ : ∃ t, t' = n + t := ⟨t' - n, by omega⟩
  have hz' : shiftSeq ξ (n : ℤ) t = Step.face x y := by rw [← hζ]; exact hz
  by_cases htK : t + 1 ≤ K
  · refine face_rec_image hζ hV hlam hz' htK ?_
    cases σ
    · exact Or.inl (by simpa using hmem)
    · exact Or.inr (by simpa using hmem)
  · have hKt : n + K ≤ n + t := by omega
    have hmono := stageN_E_mono (shiftSeq ξ 0) hKt
    have hUL : e' ∈ (stageN (shiftSeq ξ 0) (n + t)).UL := by
      cases σ
      · have h1 : e' ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).1 := by simpa using hmem
        rcases newFace_left h1 with h | h
        · exact List.mem_of_mem_drop h
        · omega
      · exfalso
        have h1 : e' ∈ (newFace (stageN (shiftSeq ξ 0) (n + t)) x y).2 := by simpa using hmem
        simp only [newFace, List.mem_cons, List.mem_map, List.mem_range] at h1
        rcases h1 with h | ⟨a, ha, h⟩ <;> omega
    have hwf := (good_stageN (shiftSeq ξ 0) (n + t)).inv.wf
    obtain ⟨i, hi, hie⟩ := present_is_lam _ (n + t) _ (hwf.ul_lt _ hUL) (hwf.ul _ hUL)
    have hact : IsActiveEdge (shiftSeq ξ 0) e' := ⟨i, hie⟩
    obtain ⟨i', hi', hie'⟩ := present_is_lam _ (n + K) e' hlt (hfp hact)
    have hii : i = i' := KState.lamId_inj _ (hie.trans hie'.symm)
    subst hii
    by_cases hin : n ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have hjK : j ≤ K := by omega
      exact ⟨lamId (shiftSeq ξ (n : ℤ)) j, lamId_lt_ext _ hjK, by rw [hlam j hjK, hie']⟩
    · exfalso
      have hold : e' < (stageN (shiftSeq ξ 0) n).E.length := by
        rw [← hie']; exact lamId_lt_ext _ (by omega)
      exact hnUL (ul_old_mono hUR t (by omega) e' hold hUL)

end BipolarBusemann.Internal.Section4

end
