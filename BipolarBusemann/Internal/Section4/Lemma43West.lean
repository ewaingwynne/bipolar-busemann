module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma43Vertex
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.llEntry

/-!
# Lemma 4.3 (packet B1): the lower-left chain, list level

The lower-left boundary `LL` of the stages grows by prepending the `m = fm` new missing edges of a face
step.  Reading `LL.reverse` from the east, the `p`-th entry is created at the unique face step `n0`
with `|LL n0| ≤ p < |LL (n0+1)|`, and its tail is the vertex `nv + (|LL (n0+1)| - 1 - p)` where `nv` is
the vertex count before the step.  Only the westernmost entry of the chunk (offset `0`) is the tail of the
new active edge; the others are skipped (`not_hasOut_of_sk`).  Consequently
`WestOut ζ t ↔ ∃ n, |LL n| = t`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The length of the lower-left boundary at stage `n`. -/
abbrev LLn (ζ : ℕ → Step) (n : ℕ) : ℕ := (stageN ζ n).LL.length

theorem LLn_mono (ζ : ℕ → Step) {a b : ℕ} (h : a ≤ b) : LLn ζ a ≤ LLn ζ b :=
  (lemma_2_7_mono_LL ζ h).length_le

theorem LLn_zero (ζ : ℕ → Step) : LLn ζ 0 = 0 := by simp [LLn, stageN, KState.init]

theorem llEntry_eq (ζ : ℕ → Step) {m i : ℕ} (hi : i < LLn ζ m) :
    llEntry ζ i = some ((stageN ζ m).LL.reverse[i]'(by simpa using hi)) := by
  unfold llEntry
  apply evLim_eq_some
  rw [Filter.eventually_atTop]
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨t, ht⟩ := lemma_2_7_mono_LL ζ hk
  rw [← ht, List.reverse_append, List.getElem?_append_left (by simpa using hi)]
  exact List.getElem?_eq_getElem _

/-- The chunk structure of the lower-left chain. -/
theorem LL_chunk (ζ : ℕ → Step) (N : ℕ) :
    ∀ p, p < LLn ζ N → ∃ n0 x y, n0 < N ∧ ζ n0 = Step.face x y ∧ LLn ζ n0 ≤ p ∧
      p < LLn ζ (n0 + 1) ∧
      (stageN ζ N).LL.reverse[p]? = some ((stageN ζ n0).E.length + (LLn ζ (n0 + 1) - 1 - p)) := by
  induction N with
  | zero => intro p hp; simp [LLn_zero] at hp
  | succ N ih =>
    intro p hp
    have hs : stageN ζ (N + 1) = (stageN ζ N).step (ζ N) := KState.stageN_succ ζ N
    cases hz : ζ N with
    | east =>
      have hLL : (stageN ζ (N + 1)).LL = (stageN ζ N).LL := by
        rw [hs, hz]
        show (stageN ζ N).stepEast.LL = _
        cases hUR : (stageN ζ N).UR with
        | nil => exact (KState.stepEast_nil_fields _ hUR).2.2.2.2.1
        | cons e UR' => exact (KState.stepEast_cons_fields _ e UR' hUR).2.2.2.2.1
      have hp' : p < LLn ζ N := by simpa [LLn, hLL] using hp
      obtain ⟨n0, x, y, h1, h2, h3, h4, h5⟩ := ih p hp'
      exact ⟨n0, x, y, by omega, h2, h3, h4, by rw [hLL]; exact h5⟩
    | face x y =>
      have hLL : (stageN ζ (N + 1)).LL =
          (List.range (KState.fm (stageN ζ N) x)).map (fun i => (stageN ζ N).E.length + i) ++
            (stageN ζ N).LL := by
        rw [hs, hz]; exact KState.stepFace_LL _ x y
      have hlen : LLn ζ (N + 1) = KState.fm (stageN ζ N) x + LLn ζ N := by
        simp [LLn, hLL]
      by_cases hpN : p < LLn ζ N
      · obtain ⟨n0, x', y', h1, h2, h3, h4, h5⟩ := ih p hpN
        refine ⟨n0, x', y', by omega, h2, h3, h4, ?_⟩
        rw [hLL, List.reverse_append, List.getElem?_append_left (by simpa using hpN)]
        exact h5
      · have hpN' : LLn ζ N ≤ p := by omega
        refine ⟨N, x, y, by omega, hz, hpN', by omega, ?_⟩
        have hl : (stageN ζ N).LL.reverse.length = LLn ζ N := by simp [LLn]
        rw [hLL, List.reverse_append, List.getElem?_append_right (by omega), hl]
        have hq : p - LLn ζ N < (List.map (fun i => (stageN ζ N).E.length + i)
            (List.range (KState.fm (stageN ζ N) x))).length := by
          simp only [List.length_map, List.length_range]; omega
        rw [List.getElem?_reverse hq]
        simp only [List.length_map, List.length_range, List.getElem?_map]
        have hq2 : KState.fm (stageN ζ N) x - 1 - (p - LLn ζ N) < KState.fm (stageN ζ N) x := by omega
        rw [List.getElem?_eq_getElem (by simpa using hq2)]
        simp only [List.getElem_range, Option.map_some]
        congr 2
        omega

theorem stageN_face {ζ : ℕ → Step} {n x y : ℕ} (hz : ζ n = Step.face x y) :
    stageN ζ (n + 1) = (stageN ζ n).stepFace x y := by
  rw [KState.stageN_succ, hz]; rfl

theorem LLn_face {ζ : ℕ → Step} {n x y : ℕ} (hz : ζ n = Step.face x y) :
    LLn ζ (n + 1) = KState.fm (stageN ζ n) x + LLn ζ n := by
  simp [LLn, stageN_face hz, KState.stepFace_LL]

theorem westVtx_chunk (ζ : ℕ → Step) {t N : ℕ} (ht : 1 ≤ t) (hN : t ≤ LLn ζ N) :
    ∃ n0 x y, n0 < N ∧ ζ n0 = Step.face x y ∧ LLn ζ n0 < t ∧ t ≤ LLn ζ (n0 + 1) ∧
      westVtx ζ t = some ((stageN ζ n0).nv + (LLn ζ (n0 + 1) - t)) := by
  obtain ⟨n0, x, y, h1, h2, h3, h4, h5⟩ := LL_chunk ζ N (t - 1) (by omega)
  refine ⟨n0, x, y, h1, h2, by omega, by omega, ?_⟩
  have hlen := LLn_face h2
  have hlt : t - 1 < LLn ζ N := by omega
  have hl := llEntry_eq ζ hlt
  have hg : (stageN ζ N).LL.reverse[t - 1]'(by rw [List.length_reverse]; exact hlt) = (stageN ζ n0).E.length + (LLn ζ (n0 + 1) - 1 - (t - 1)) := by
    have := List.getElem?_eq_getElem (l := (stageN ζ N).LL.reverse) (i := t - 1) (by rw [List.length_reverse]; exact hlt)
    rw [h5] at this
    exact (Option.some.inj this).symm
  rw [hg] at hl
  have hc : LLn ζ (n0 + 1) - 1 - (t - 1) < KState.fm (stageN ζ n0) x := by omega
  have hel : (stageN ζ n0).E.length + (LLn ζ (n0 + 1) - 1 - (t - 1)) < (stageN ζ (n0 + 1)).E.length := by
    rw [stageN_face h2, KState.face_len]; omega
  have hee := edgeEnd_eq ζ hel false
  have hn := KState.face_nR (stageN ζ n0) x y hc
  rw [← stageN_face h2] at hn
  have hw : westVtx ζ t = (llEntry ζ (t - 1)).bind fun e => edgeEnd ζ e false := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp [westVtx]
  rw [hw, hl, Option.bind_some, hee]
  simp only [hn, Bool.false_eq_true, ite_false]
  congr 2
  omega

theorem westOut_iff (ζ : ℕ → Step) {t N : ℕ} (ht : 1 ≤ t) (hN : t ≤ LLn ζ N) :
    WestOut ζ t ↔ ∃ n, LLn ζ n = t := by
  obtain ⟨n0, x, y, h1, h2, h3, h4, h5⟩ := westVtx_chunk ζ ht hN
  have hlen := LLn_face h2
  constructor
  · rintro ⟨v, hv, hout⟩
    rw [h5] at hv
    obtain rfl := (Option.some.inj hv)
    by_cases hc : LLn ζ (n0 + 1) = t
    · exact ⟨n0 + 1, hc⟩
    · exfalso
      refine not_hasOut_of_sk ζ (n := n0) (by omega) ?_ hout
      have := sk_face (ζ := ζ) (n := n0) (x := x) (y := y) (c := LLn ζ (n0 + 1) - t) h2 (by omega) (by omega)
      exact this
  · rintro ⟨n, hn⟩
    have hmono : n0 + 1 ≤ n := by
      by_contra hlt
      have := LLn_mono ζ (show n ≤ n0 by omega)
      omega
    have h6 := LLn_mono ζ hmono
    have hc : LLn ζ (n0 + 1) = t := by omega
    refine ⟨_, h5, ?_⟩
    refine ⟨n0 + 1, ?_⟩
    rw [endId_false_eq', stageN_face h2, KState.active_stepFace, KState.face_lam]
    have hm : 0 < KState.fm (stageN ζ n0) x := by omega
    simp [KState.faceLam, hm]
    omega

end BipolarBusemann.Internal.Section4

end
