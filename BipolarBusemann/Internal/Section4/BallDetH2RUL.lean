module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetH2Stub

/-!
# `h2`: the half-plane stage of a west time inside `M_{0,∞}` (packet H2-rest, gap 1 tools)

Setting: `Z = shiftSeq ξ 0`, `ζ' = shiftSeq ξ n` (so `Z (n + i) = ζ' i`), and `(stageN Z n).UL.length = 1` (a west
time).

* `ul_len_west`: the upper-left lists of `stageN Z (n + m)` and `stageN ζ' m` have the same length.
* `embV_run_coh`: the run of stage embeddings with the coherence of the embeddings of earlier stages.
* `emb_UL_west`: hence the upper-left list of the large stage is the image of that of the small one.
* `stub_image`: a lower-left stub of the face step `t` of `ζ'` is sent to a lower-left stub of the face step
  `n + t` of `Z`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball

theorem ul_len_step_eq {s s' : KState} (h : s.UL.length = s'.UL.length) (t : Step) :
    (s.step t).UL.length = (s'.step t).UL.length := by
  cases t with
  | east =>
    show s.stepEast.UL.length = s'.stepEast.UL.length
    have a : s.stepEast.UL.length = s.UL.length + 1 := by
      cases hUR : s.UR with
      | nil => rw [(stepEast_nil_fields s hUR).2.1]; simp
      | cons e UR' => rw [(stepEast_cons_fields s e UR' hUR).2.1]; simp
    have b : s'.stepEast.UL.length = s'.UL.length + 1 := by
      cases hUR : s'.UR with
      | nil => rw [(stepEast_nil_fields s' hUR).2.1]; simp
      | cons e UR' => rw [(stepEast_cons_fields s' e UR' hUR).2.1]; simp
    rw [a, b, h]
  | face x y =>
    show (s.stepFace x y).UL.length = (s'.stepFace x y).UL.length
    rw [stepFace_UL, stepFace_UL]
    simp only [List.length_append, List.length_take, List.length_singleton, fj, h]

theorem ul_len_west {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    (hW : (stageN Z n).UL.length = 1) :
    ∀ m, (stageN Z (n + m)).UL.length = (stageN ζ' m).UL.length := by
  intro m
  induction m with
  | zero => simp [stageN, KState.init, hW]
  | succ m ih =>
    rw [← add_assoc, stageN_succ413, stageN_succ413, hζ]
    exact ul_len_step_eq ih _





theorem embV_run_coh {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i) :
    ∀ K, ∃ π ψ, EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ ∧
      (∀ t ≤ K, π (lamId ζ' t) = lamId Z (n + t)) ∧
      ∀ t ≤ K, ∃ πt ψt, EmbV (stageN ζ' t) (stageN Z (n + t)) πt ψt ∧
        ∀ e < (stageN ζ' t).E.length, π e = πt e := by
  intro K
  induction K with
  | zero =>
    refine ⟨_, _, EmbV.init (good_stageN Z n), fun t ht => ?_, fun t ht => ?_⟩
    · obtain rfl : t = 0 := by omega
      simp [lamId, active]
    · obtain rfl : t = 0 := by omega
      exact ⟨_, _, EmbV.init (good_stageN Z n), fun e _ => rfl⟩
  | succ K ih =>
    obtain ⟨π, ψ, hE, hlam, hcoh⟩ := ih
    have hs := good_stageN ζ' K
    have hS := good_stageN Z (n + K)
    obtain ⟨π', ψ', hE', hold⟩ := EmbV.step hs hS hE (ζ' K)
    have e1 : stageN Z (n + (K + 1)) = (stageN Z (n + K)).step (ζ' K) := by
      rw [← hζ K]; rfl
    refine ⟨π', ψ', ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [e1]; exact hE'
    · by_cases htn : t ≤ K
      · have hlt : lamId ζ' t < (stageN ζ' K).E.length :=
          lt_of_lt_of_le (lamId_lt ζ' t) (stageN_E_mono ζ' htn)
        rw [hold _ hlt, hlam t htn]
      · obtain rfl : t = K + 1 := by omega
        have hw' := (good_stageN ζ' (K + 1)).inv.wf
        have := hE'.emb.active_eq hw'
        show π' (stageN ζ' (K + 1)).active = lamId Z (n + (K + 1))
        have h2 : (stageN Z (n + (K + 1))).active = lamId Z (n + (K + 1)) := rfl
        rw [← h2]
        rw [e1]
        exact this.symm
    · by_cases htn : t ≤ K
      · obtain ⟨πt, ψt, hVt, hct⟩ := hcoh t htn
        refine ⟨πt, ψt, hVt, fun e he => ?_⟩
        rw [hold e (lt_of_lt_of_le he (stageN_E_mono ζ' htn)), hct e he]
      · obtain rfl : t = K + 1 := by omega
        refine ⟨π', ψ', ?_, fun e _ => rfl⟩
        rw [e1]; exact hE'

theorem emb_UL_west {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    (hW : (stageN Z n).UL.length = 1) {t : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' t) (stageN Z (n + t)) π ψ) :
    (stageN Z (n + t)).UL = (stageN ζ' t).UL.map π := by
  obtain ⟨P, hP⟩ := hV.emb.ul
  have hl := ul_len_west hζ hW t
  have h2 : P.length = 0 := by
    have := congrArg List.length hP
    simp only [List.length_append, List.length_map] at this
    omega
  rw [hP, List.length_eq_zero_iff.1 h2]
  simp





/-- the image of a stub of the small stage is a stub of the same face step of the large stage -/
theorem stub_image {Z ζ' : ℕ → Step} {n : ℕ} (hζ : ∀ i, Z (n + i) = ζ' i)
    (hW : (stageN Z n).UL.length = 1) {K : ℕ} {π ψ : ℕ → ℕ}
    (hV : EmbV (stageN ζ' K) (stageN Z (n + K)) π ψ)
    (hlam : ∀ t' ≤ K, π (lamId ζ' t') = lamId Z (n + t'))
    (hcoh : ∀ t ≤ K, ∃ πt ψt, EmbV (stageN ζ' t) (stageN Z (n + t)) πt ψt ∧
        ∀ e < (stageN ζ' t).E.length, π e = πt e)
    {t x y e : ℕ} (hz : ζ' t = Step.face x y) (ht : t + 1 ≤ K)
    (h1 : (stageN ζ' t).E.length ≤ e) (h2 : e < (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x) :
    fm (stageN Z (n + t)) x = fm (stageN ζ' t) x ∧
    (stageN Z (n + t)).E.length ≤ π e ∧ π e < (stageN Z (n + t)).E.length + fm (stageN Z (n + t)) x := by
  have hS := good_stageN Z (n + K)
  have hz' : Z (n + t) = Step.face x y := by rw [hζ]; exact hz
  have hfmeq : fm (stageN Z (n + t)) x = fm (stageN ζ' t) x := by
    unfold fm faceM; rw [ul_len_west hζ hW t]
  refine ⟨hfmeq, ?_⟩
  have hrl : newFace (stageN ζ' t) x y ∈ (stageN ζ' K).faces :=
    (stage_faces_prefix ζ' (show t + 1 ≤ K by omega)).subset (newFace_mem hz)
  obtain ⟨F, hFS⟩ := hV.emb.faces
  have hrl' : mapFace π (newFace (stageN ζ' t) x y) ∈ (stageN Z (n + K)).faces := by
    rw [hFS]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrl, rfl⟩)
  have hrl'' : newFace (stageN Z (n + t)) x y ∈ (stageN Z (n + K)).faces :=
    (stage_faces_prefix Z (show n + t + 1 ≤ n + K by omega)).subset (newFace_mem hz')
  have hl : lamId ζ' (t + 1) = (stageN ζ' t).E.length + KState.fm (stageN ζ' t) x := lamId_face hz
  have hl' : lamId Z (n + t + 1) = (stageN Z (n + t)).E.length + KState.fm (stageN Z (n + t)) x :=
    lamId_face hz'
  have hT1 : (mapFace π (newFace (stageN ζ' t) x y)).2 =
      lamId Z (n + t + 1) :: (List.map (fun i => (stageN ζ' t).E.length +
        KState.fm (stageN ζ' t) x + 1 + i) (List.range y)).map π := by
    have := hlam (t + 1) (by omega)
    rw [show n + t + 1 = n + (t + 1) by omega, ← this]
    simp [mapFace, newFace, hl]
  have hT2 : (newFace (stageN Z (n + t)) x y).2 = lamId Z (n + t + 1) ::
      (List.range y).map (fun i => (stageN Z (n + t)).E.length +
        KState.fm (stageN Z (n + t)) x + 1 + i) := by
    simp [newFace, hl']
  have hc := faceCycle_eq_of_mem hS hrl' hrl''
    (d := 2 * lamId Z (n + t + 1) + 1)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT1]; simp, rfl⟩)
    (by rw [mem_faceCycle]; exact Or.inr ⟨_, by rw [hT2]; simp, rfl⟩)
  have hd : 2 * π e ∈ KState.faceCycle (newFace (stageN Z (n + t)) x y) := by
    rw [← hc, mem_faceCycle]
    refine Or.inl ⟨π e, ?_, rfl⟩
    have hemem : e ∈ (newFace (stageN ζ' t) x y).1 := by
      simp only [newFace, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨e - (stageN ζ' t).E.length, by omega, by omega⟩
    exact List.mem_map.mpr ⟨e, hemem, rfl⟩
  rw [mem_faceCycle] at hd
  have hmem : π e ∈ (newFace (stageN Z (n + t)) x y).1 := by
    rcases hd with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · have : a = π e := by omega
      exact this ▸ ha
    · omega
  rcases newFace_left hmem with h | h
  · exfalso
    have hUL := List.mem_of_mem_drop h
    obtain ⟨πt, ψt, hVt, hct⟩ := hcoh t (by omega)
    rw [emb_UL_west hζ hW hVt] at hUL
    obtain ⟨e'', he'', hee⟩ := List.mem_map.1 hUL
    have hlt'' : e'' < (stageN ζ' t).E.length := (good_stageN ζ' t).inv.wf.ul_lt _ he''
    have hlt : e < (stageN ζ' K).E.length := by
      have := lamId_lt_ext ζ' (show t + 1 ≤ K by omega)
      omega
    have : π e'' = π e := by rw [hct e'' hlt'', hee]
    have := hV.einj e'' e (by
      exact lt_of_lt_of_le hlt'' (stageN_E_mono ζ' (by omega))) hlt this
    omega
  · exact h


end BipolarBusemann.Internal.Section4

end
