module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Times
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.LocalLimit.ExhaustRun

/-!
# Lemma 4.13 (packet B3), stage level: the upper-right stack during an `S_2` excursion

While `R` stays weakly above its value at time `i`, the upper-right list of the stage map only grows on top
of its value at `i` (a stack discipline), and the lower-right list does not change (`ur_stack`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem stageN_succ413 (ζ : ℕ → Step) (j : ℕ) : stageN ζ (j + 1) = (stageN ζ j).step (ζ j) := rfl

/-- **Stack discipline.**  If `R(m) ≥ R(i)` for all `i ≤ m ≤ j`, then `UR(j) = Y ++ UR(i)` with
`|Y| = R(j) - R(i)` and `LR(j) = LR(i)`. -/
theorem ur_stack (ζ : ℕ → Step) (i : ℕ) :
    ∀ d : ℕ, (∀ m, i ≤ m → m ≤ i + d → Rw2 ζ i ≤ Rw2 ζ m) →
      ∃ Y : List ℕ, (stageN ζ (i + d)).UR = Y ++ (stageN ζ i).UR ∧
        (Y.length : ℤ) = Rw2 ζ (i + d) - Rw2 ζ i ∧ (stageN ζ (i + d)).LR = (stageN ζ i).LR := by
  intro d
  induction d with
  | zero => intro _; exact ⟨[], by simp, by simp, rfl⟩
  | succ d ih =>
    intro h
    obtain ⟨Y, hY, hlen, hLR⟩ := ih fun m h1 h2 => h m h1 (by omega)
    have hn := h (i + d + 1) (by omega) le_rfl
    have hR := Rw2_succ ζ (i + d)
    rw [show i + (d + 1) = i + d + 1 by omega, stageN_succ413]
    cases hz : ζ (i + d) with
    | east =>
      rw [hz] at hR
      simp only [Step.vec] at hR
      cases hY' : Y with
      | nil => rw [hY'] at hlen; simp at hlen; omega
      | cons e Y2 =>
        rw [hY'] at hY hlen
        refine ⟨Y2, ?_, ?_, ?_⟩
        · simp [KState.step, KState.stepEast, hY]
        · simp at hlen; omega
        · simp [KState.step, KState.stepEast, hY, hLR]
    | face x y =>
      rw [hz] at hR
      simp only [Step.vec] at hR
      refine ⟨(List.range y).map (fun t => (stageN ζ (i + d)).E.length +
        KState.fm (stageN ζ (i + d)) x + 1 + t) ++ Y, ?_, ?_, ?_⟩
      · simp only [KState.step, KState.stepFace_UR, hY, List.append_assoc]
      · simp; omega
      · simp only [KState.step, KState.stepFace_LR, hLR]

/-- The terminal vertex of the last upper-right edge (of the active edge if `UR` is empty). -/
def sinkV (s : KState) : ℕ := (s.UR.getLast?.map fun e => (s.edge e).head).getD (s.edge s.active).head

/-- The terminal vertex of the last lower-right edge. -/
def lrV (s : KState) : ℕ := (s.LR.getLast?.map fun e => (s.edge e).head).getD 0

theorem east_edge_head {s : KState} {f : ℕ} (hf : f < s.E.length) :
    (s.stepEast.edge f).head = (s.edge f).head := by
  unfold KState.stepEast
  cases hU : s.UR with
  | nil => simp [hU, KState.edge_def, List.getElem?_append_left hf]
  | cons e UR' =>
    simp only [hU]
    rw [KState.edge_of_E_eq s _ (by rfl) f]
    split_ifs <;> simp_all

theorem getLast_head_congr {l : List ℕ} {g g' : ℕ → ℕ} (h : ∀ f ∈ l, g f = g' f) :
    (l.getLast?.map g) = (l.getLast?.map g') := by
  cases hl : l.getLast? with
  | none => rfl
  | some a => simp only [Option.map_some]; rw [h a (List.mem_of_getLast? hl)]

theorem sink_east {s : KState} (h : KState.Inv s) (hs : sinkV s = lrV s) :
    sinkV s.stepEast = lrV s.stepEast := by
  have hwf := h.wf
  have hLR : ∀ f ∈ s.LR, f < s.E.length := fun f hf => hwf.lt f (by simp [hf])
  have hUR : ∀ f ∈ s.UR, f < s.E.length := fun f hf => hwf.lt f (by simp [hf])
  have hact : s.active < s.E.length := h.active_spec.2.2
  cases hU : s.UR with
  | nil =>
    simp [sinkV, lrV, KState.active, KState.edge_def, KState.stepEast, hU]
  | cons e UR' =>
    have he : e < s.E.length := hUR e (by simp [hU])
    have hE : ∀ f, f < s.E.length → (s.stepEast.edge f).head = (s.edge f).head := fun f hf =>
      east_edge_head hf
    have hE' : ∀ f, f < s.E.length → (s.stepEast.edge f).head = (s.edge f).head := hE
    unfold sinkV lrV at hs ⊢
    rw [hU] at hs
    have h1 : s.stepEast.LR = s.LR := by simp [KState.stepEast, hU]
    have h2 : s.stepEast.UR = UR' := by simp [KState.stepEast, hU]
    have h3 : s.stepEast.active = e := by simp [KState.active, KState.stepEast, hU]
    rw [h1, h2, h3]
    rw [getLast_head_congr (g' := fun f => (s.edge f).head) (l := s.LR)
      (fun f hf => hE f (hLR f hf))]
    rw [← hs]
    rw [getLast_head_congr (g' := fun f => (s.edge f).head) (l := UR')
      (fun f hf => hE f (hUR f (by simp [hU, hf])))]
    rw [hE e he]
    cases UR' with
    | nil => simp
    | cons a l =>
      simp only [List.getLast?_cons_cons]
      rcases hz : (a :: l).getLast? with _ | z
      · simp at hz
      · simp

theorem sink_face {s : KState} (h : KState.Inv s) (hs : sinkV s = lrV s) (x y : ℕ) :
    sinkV (s.stepFace x y) = lrV (s.stepFace x y) := by
  have hwf := h.wf
  have hLR : ∀ f ∈ s.LR, f < s.E.length := fun f hf => hwf.lt f (by simp [hf])
  have hUR : ∀ f ∈ s.UR, f < s.E.length := fun f hf => hwf.lt f (by simp [hf])
  have hold : ∀ f, f < s.E.length → ((s.stepFace x y).edge f).head = (s.edge f).head := fun f hf => by
    rw [KState.face_old s x y hf]
  have hlr : lrV (s.stepFace x y) = lrV s := by
    unfold lrV
    rw [KState.stepFace_LR]
    exact congrArg (fun o => o.getD 0) (getLast_head_congr fun f hf => hold f (hLR f hf))
  rw [hlr, ← hs]
  have hact : ((s.stepFace x y).edge (s.stepFace x y).active) =
      (s.stepFace x y).edge (s.E.length + KState.fm s x) := by
    simp [KState.active, KState.stepFace_UL]
  unfold sinkV
  rw [KState.stepFace_UR, hact, KState.face_lam]
  have hft : (s.edge s.active).head = KState.ft s := rfl
  by_cases hu : s.UR = []
  · rw [hu]
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      simp [KState.faceLam, hft]
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil,
        List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
        Option.getD_some]
      rw [KState.face_mR s x (y' + 1) (by omega)]
      simp [hft]
  · obtain ⟨z, hz⟩ : ∃ z, s.UR.getLast? = some z := by
      rcases hl : s.UR.getLast? with _ | z
      · exact absurd (List.getLast?_eq_none_iff.mp hl) hu
      · exact ⟨z, rfl⟩
    have hz' := List.mem_of_getLast? hz
    rw [List.getLast?_append_of_ne_nil _ hu, hz]
    simp only [Option.map_some, Option.getD_some]
    have hz'' : z ∈ s.UR := hz'
    rw [hold z (hUR z hz'')]

theorem east_edge_tail {s : KState} {f : ℕ} (hf : f < s.E.length) :
    (s.stepEast.edge f).tail = (s.edge f).tail := by
  unfold KState.stepEast
  cases hU : s.UR with
  | nil => simp [KState.edge_def, List.getElem?_append_left hf]
  | cons e UR' =>
    simp only [hU]
    rw [KState.edge_of_E_eq s _ (by rfl) f]
    split_ifs <;> simp_all

theorem sink_stageN (ζ : ℕ → Step) (j : ℕ) : sinkV (stageN ζ j) = lrV (stageN ζ j) := by
  induction j with
  | zero => simp [stageN, sinkV, lrV, KState.init, KState.active, KState.edge_def]
  | succ j ih =>
    rw [stageN_succ413]
    have hI := inv_stageN ζ j
    cases ζ j with
    | east => exact sink_east hI ih
    | face x y => exact sink_face hI ih x y

theorem step_E_length_le (s : KState) (t : Step) : s.E.length ≤ (s.step t).E.length := by
  cases t with
  | east =>
    show s.E.length ≤ s.stepEast.E.length
    unfold KState.stepEast
    cases s.UR <;> simp
  | face x y => simp only [KState.step, KState.face_len]; omega

theorem stage_E_length_mono (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b) :
    (stageN ζ a).E.length ≤ (stageN ζ b).E.length := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact ih.trans (by rw [stageN_succ413]; exact step_E_length_le _ _)

theorem step_edge_persist (s : KState) (t : Step) {f : ℕ} (hf : f < s.E.length) :
    ((s.step t).edge f).tail = (s.edge f).tail ∧ ((s.step t).edge f).head = (s.edge f).head := by
  cases t with
  | east => exact ⟨east_edge_tail hf, east_edge_head hf⟩
  | face x y => simp [KState.step, KState.face_old s x y hf]

theorem stage_end_persist (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b) {f : ℕ}
    (hf : f < (stageN ζ a).E.length) :
    ((stageN ζ b).edge f).tail = ((stageN ζ a).edge f).tail ∧
      ((stageN ζ b).edge f).head = ((stageN ζ a).edge f).head := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ b hb ih =>
    have hlen : f < (stageN ζ b).E.length :=
      lt_of_lt_of_le hf (stage_E_length_mono ζ hb)
    rw [stageN_succ413]
    obtain ⟨p1, p2⟩ := step_edge_persist (stageN ζ b) (ζ b) hlen
    exact ⟨by rw [p1, ih.1], by rw [p2, ih.2]⟩

theorem active_head_of_ur {s : KState} (h : KState.Inv s) {e : ℕ} {u : List ℕ} (hU : s.UR = e :: u) :
    (s.edge e).tail = (s.edge s.active).head := by
  have hc := h.ur_chain
  simp only [KState.urV] at hc
  rw [hU] at hc
  cases u with
  | nil => simpa [List.dropLast] using hc
  | cons a l =>
    simp [List.dropLast] at hc
    exact hc.1

/-- The tail of the edge created or promoted by an east step is the head of the old active edge. -/
theorem east_active_tail {s : KState} (h : KState.Inv s) :
    (s.stepEast.edge s.stepEast.active).tail = (s.edge s.active).head := by
  cases hU : s.UR with
  | nil => simp [KState.stepEast, hU, KState.active, KState.edge_def]
  | cons e UR' =>
    have he : e < s.E.length := h.wf.lt e (by simp [hU])
    have h3 : s.stepEast.active = e := by simp [KState.active, KState.stepEast, hU]
    rw [h3, east_edge_tail he]
    exact active_head_of_ur h hU

/-- **Property 4, vertex part, stage level.**  For `k ≥ 0`, the initial vertex of `λ_{N^R_{k+1}}` is the
terminal vertex of `λ_{N^L_k - 1}` (so `λ^-_{N^R_{k+1}} = λ^+_{N^L_k - 1}`). -/
theorem P4_vertex {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (k : ℕ) : endId ζ (NRk ζ (k + 1)) false = endId ζ (NLk ζ k - 1) true := by
  obtain ⟨hlt, hv, hmin⟩ := NRk_spec hL hR k
  have hN := NRk_step_east hL hR k
  have hn0 : 0 < NLk ζ k := (NLk_spec hL k).1.trans_le' (Nat.zero_le _)
  have hgt := Rw2_gt_between hL hR k
  clear hmin
  generalize NLk ζ k = n at *
  generalize NRk ζ (k + 1) = N at *
  obtain ⟨d, hd⟩ : ∃ d, N - 1 = (n - 1) + d := ⟨N - 1 - (n - 1), by omega⟩
  have hle : ∀ m, (n - 1) ≤ m → m ≤ (n - 1) + d → Rw2 ζ (n - 1) ≤ Rw2 ζ m := by
    intro m h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]
    · have := hgt m (by omega) (by omega)
      omega
  obtain ⟨Y, hY, hlen, hLRe⟩ := ur_stack ζ (n - 1) d hle
  rw [← hd] at hY hlen hLRe
  have hRN : Rw2 ζ (N - 1) = Rw2 ζ (n - 1) := by
    have a1 := Rw2_succ ζ (N - 1)
    rw [show N - 1 + 1 = N by omega, hN] at a1
    simp only [Step.vec] at a1
    omega
  have hY0 : Y = [] := by
    rw [hRN] at hlen; simpa using hlen
  rw [hY0, List.nil_append] at hY
  have hI1 := inv_stageN ζ (N - 1)
  have hI2 := inv_stageN ζ (n - 1)
  have hle' : n - 1 ≤ N - 1 := by omega
  have hactive : ((stageN ζ (N - 1)).edge (stageN ζ (N - 1)).active).head =
      ((stageN ζ (n - 1)).edge (stageN ζ (n - 1)).active).head := by
    have hs1 := sink_stageN ζ (N - 1)
    have hs2 := sink_stageN ζ (n - 1)
    cases hU : (stageN ζ (n - 1)).UR with
    | nil =>
      have hU' : (stageN ζ (N - 1)).UR = [] := by rw [hY, hU]
      unfold sinkV at hs1 hs2
      rw [hU'] at hs1; rw [hU] at hs2
      simp only [List.getLast?_nil, Option.map_none, Option.getD_none] at hs1 hs2
      rw [hs1, hs2]
      unfold lrV
      rw [hLRe]
      exact congrArg (fun o => o.getD 0) (getLast_head_congr
        (l := (stageN ζ (n - 1)).LR) (g := fun f => ((stageN ζ (N - 1)).edge f).head)
        (g' := fun f => ((stageN ζ (n - 1)).edge f).head) fun f hf =>
        (stage_end_persist ζ hle' (hI2.wf.lt f (by simp [hf]))).2)
    | cons e u =>
      have hU' : (stageN ζ (N - 1)).UR = e :: u := by rw [hY, hU]
      have he : e < (stageN ζ (n - 1)).E.length := hI2.wf.lt e (by simp [hU])
      rw [← active_head_of_ur hI1 hU', ← active_head_of_ur hI2 hU]
      exact (stage_end_persist ζ hle' he).1
  have hs : stageN ζ N = (stageN ζ (N - 1)).stepEast := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, stageN_succ413, hN]
    rfl
  unfold endId
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hs, east_active_tail hI1, hactive]

end BipolarBusemann.Internal.Section4

end
