module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.StructureInv

/-!
# Quadrant map: the invariant behind the cut property (packet G1)

Let `s0` be a stage with empty upper-right boundary, `c` the terminal vertex of its active edge,
`N = s0.nv`, and `ℓ = |s0.UL|`.  After the east step at `s0` the new edge starts at `c`.  As long as the
upper-left boundary never gets shorter than `ℓ + 1` (that is, `L̂ ≥ ℓ`, the event `B_n`), `CutInv s0 s`
holds for the later stage `s`:

* `u1`: the edges at positions `≥ ℓ` of `UL` end in vertices `≥ N` and start at `c` or at vertices `≥ N`;
* `u2`: all vertices of the upper-right side are `≥ N`;
* `e1`: every edge created after `s0` starts at `c` or at a vertex `≥ N`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem UL_last_active {s : KState} (h : s.UL ≠ []) :
    s.UL[s.UL.length - 1]? = some s.active := by
  rw [← List.getLast?_eq_getElem?]
  cases hh : s.UL.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hh) h
  | some a => simp [KState.active, hh]

/-- The cut invariant relative to the base stage `s0`. -/
structure CutInv (s0 s : KState) : Prop where
  u0 : ∀ p, p < s0.UL.length → s.UL[p]? = s0.UL[p]?
  u1 : ∀ p e, s0.UL.length ≤ p → s.UL[p]? = some e → s0.nv ≤ (s.edge e).head ∧
    ((s.edge e).tail = (s0.edge s0.active).head ∨ s0.nv ≤ (s.edge e).tail)
  u2 : ∀ v ∈ KState.urV s, s0.nv ≤ v
  e1 : ∀ e, s0.E.length ≤ e → e < s.E.length →
    (s.edge e).tail = (s0.edge s0.active).head ∨ s0.nv ≤ (s.edge e).tail

theorem CutInv.base {s0 : KState} (h : KState.Inv s0) (hUR : s0.UR = []) :
    CutInv s0 s0.stepEast := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s0 hUR
  have new : s0.stepEast.edge s0.E.length = ⟨(s0.edge s0.active).head, s0.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hact : s0.stepEast.active = s0.E.length := by
    apply active_eq; rw [hUL]; simp
  have hlen : s0.stepEast.E.length = s0.E.length + 1 := by rw [hE]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hUL, List.getElem?_append_left hp]
  · intro p e hp he
    rw [hUL] at he
    have hp' : p = s0.UL.length := by
      by_contra hne
      have : s0.UL.length < p := by omega
      rw [List.getElem?_append_right (by omega)] at he
      have : p - s0.UL.length ≠ 0 := by omega
      obtain ⟨t, ht⟩ : ∃ t, p - s0.UL.length = t + 1 := ⟨p - s0.UL.length - 1, by omega⟩
      simp [ht] at he
    subst hp'
    rw [List.getElem?_append_right (le_refl _)] at he
    simp at he
    subst he
    rw [new]
    exact ⟨le_refl _, Or.inl rfl⟩
  · intro v hv
    simp only [KState.urV, hact, hUR', new, List.map_nil, List.mem_singleton] at hv
    omega
  · intro e he he'
    rw [hlen] at he'
    have : e = s0.E.length := by omega
    subst this
    rw [new]; exact Or.inl rfl

theorem CutInv.stepEast_cons {s0 s : KState} (h : KState.Inv s) (hc : CutInv s0 s)
    (hk : s0.UL.length < s.UL.length) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    CutInv s0 s.stepEast := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  have hact : s.stepEast.active = e := by
    apply active_eq; rw [hUL]; simp
  have hurV : KState.urV s = (s.edge s.active).head :: (s.edge e).head ::
      UR'.map (fun e => (s.edge e).head) := by simp [KState.urV, hUR]
  have hurV' : KState.urV s.stepEast = (s.edge e).head :: UR'.map (fun e => (s.edge e).head) := by
    simp only [KState.urV, hact, hUR', (hth _).2]
  -- the active edge sits at a position `≥ ℓ`
  have hlast : s.UL[s.UL.length - 1]? = some s.active := UL_last_active hw.ne
  have hact_head := (hc.u1 (s.UL.length - 1) s.active (by omega) hlast).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hUL, List.getElem?_append_left (by omega)]
    exact hc.u0 p hp
  · intro p e' hp he'
    rw [hUL] at he'
    rcases Nat.lt_or_ge p s.UL.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at he'
      rw [(hth _).1, (hth _).2]
      exact hc.u1 p e' hp he'
    · rw [List.getElem?_append_right hge] at he'
      have hp0 : p - s.UL.length = 0 := by
        by_contra hne
        obtain ⟨t, ht⟩ : ∃ t, p - s.UL.length = t + 1 := ⟨p - s.UL.length - 1, by omega⟩
        simp [ht] at he'
      simp [hp0] at he'
      subst he'
      rw [(hth _).1, (hth _).2, Inv.ur_first h hUR]
      refine ⟨?_, Or.inr hact_head⟩
      exact hc.u2 _ (by rw [hurV]; simp)
  · intro v hv
    rw [hurV'] at hv
    apply hc.u2
    rw [hurV]
    exact List.mem_cons_of_mem _ hv
  · intro e' he1 he2
    rw [hlen] at he2
    rw [(hth _).1]
    exact hc.e1 e' he1 he2

theorem CutInv.stepEast_nil {s0 s : KState} (h : KState.Inv s) (hc : CutInv s0 s)
    (hnv : s0.nv ≤ s.nv) (hk : s0.UL.length < s.UL.length) (hUR : s.UR = []) :
    CutInv s0 s.stepEast := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields s hUR
  have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
  have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
  have hact : s.stepEast.active = s.E.length := by
    apply active_eq; rw [hUL]; simp
  have hlast : s.UL[s.UL.length - 1]? = some s.active := UL_last_active hw.ne
  have hact_head := (hc.u1 (s.UL.length - 1) s.active (by omega) hlast).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hUL, List.getElem?_append_left (by omega)]
    exact hc.u0 p hp
  · intro p e' hp he'
    rw [hUL] at he'
    rcases Nat.lt_or_ge p s.UL.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at he'
      have helt : e' < s.E.length := hw.lt e' (by simp [List.mem_of_getElem? he'])
      rw [old e' helt]
      exact hc.u1 p e' hp he'
    · rw [List.getElem?_append_right hge] at he'
      have hp0 : p - s.UL.length = 0 := by
        by_contra hne
        obtain ⟨t, ht⟩ : ∃ t, p - s.UL.length = t + 1 := ⟨p - s.UL.length - 1, by omega⟩
        simp [ht] at he'
      simp [hp0] at he'
      subst he'
      rw [new]
      exact ⟨by omega, Or.inr hact_head⟩
  · intro v hv
    simp only [KState.urV, hact, hUR', new, List.map_nil, List.mem_singleton] at hv
    omega
  · intro e' he1 he2
    rw [hlen] at he2
    by_cases hlt : e' < s.E.length
    · rw [old e' hlt]; exact hc.e1 e' he1 hlt
    · have : e' = s.E.length := by omega
      subst this
      rw [new]; exact Or.inr hact_head

theorem CutInv.urV_face {s0 s : KState} (h : KState.Inv s) (hc : CutInv s0 s)
    (hnv : s0.nv ≤ s.nv) (hk : s0.UL.length < s.UL.length) (x y : ℕ) :
    ∀ v ∈ KState.urV (s.stepFace x y), s0.nv ≤ v := by
  have hw := h.wf
  have old : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => KState.face_old s x y hf
  have hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i) =
      ⟨s.nv + KState.fm s x + i,
        if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s, true⟩ :=
    fun i hi => KState.face_mR s x y hi
  have hUL := KState.stepFace_UL s x y
  have hUR := KState.stepFace_UR s x y
  have hact : (s.stepFace x y).active = s.E.length + KState.fm s x := by
    apply active_eq; rw [hUL]; simp
  have hlamF : (s.stepFace x y).edge (s.E.length + KState.fm s x) =
      ⟨if 0 < KState.fm s x then s.nv else KState.fu s x,
        if 0 < y then s.nv + KState.fm s x else KState.ft s, false⟩ := KState.face_lam s x y
  have hlast : s.UL[s.UL.length - 1]? = some s.active := UL_last_active hw.ne
  have hft : s0.nv ≤ KState.ft s := (hc.u1 (s.UL.length - 1) s.active (by omega) hlast).1
  intro v hv
  have hurV' : KState.urV (s.stepFace x y) =
      (if 0 < y then s.nv + KState.fm s x else KState.ft s) ::
        (((List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i)).map
          (fun e => ((s.stepFace x y).edge e).head) ++
          s.UR.map (fun e => ((s.stepFace x y).edge e).head)) := by
    simp only [KState.urV, hact, hlamF, hUR, List.map_append]
  rw [hurV'] at hv
  rcases List.mem_cons.mp hv with h1 | h1
  · rw [h1]; by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte]; omega
    · simp only [hy, ↓reduceIte]; exact hft
  · rcases List.mem_append.mp h1 with h2 | h2
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hi' := List.mem_range.mp hi
      rw [hmR i hi']
      simp only
      split_ifs
      · omega
      · exact hft
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
      have hflt : f < s.E.length := hw.lt f (by simp [hf])
      rw [old f hflt]
      apply hc.u2
      simp only [KState.urV, List.mem_cons, List.mem_map]
      exact Or.inr ⟨f, hf, rfl⟩

theorem CutInv.stepFace {s0 s : KState} (h : KState.Inv s) (hc : CutInv s0 s)
    (hnv : s0.nv ≤ s.nv) (hk : s0.UL.length < s.UL.length) (x y : ℕ)
    (hk' : s0.UL.length < (s.stepFace x y).UL.length) :
    CutInv s0 (s.stepFace x y) := by
  have hw := h.wf
  have old : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => KState.face_old s x y hf
  have hnR : ∀ i, i < KState.fm s x → (s.stepFace x y).edge (s.E.length + i) =
      ⟨s.nv + i, if i + 1 < KState.fm s x then s.nv + i + 1 else KState.fu s x, true⟩ :=
    fun i hi => KState.face_nR s x y hi
  have hlam := KState.face_lam s x y
  have hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i) =
      ⟨s.nv + KState.fm s x + i,
        if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s, true⟩ :=
    fun i hi => KState.face_mR s x y hi
  have hlen := KState.face_len s x y
  have hUL := KState.stepFace_UL s x y
  have hUR := KState.stepFace_UR s x y
  have hnv' := KState.stepFace_nv s x y
  have hact : (s.stepFace x y).active = s.E.length + KState.fm s x := by
    apply active_eq; rw [hUL]; simp
  have hlamF : (s.stepFace x y).edge (s.E.length + KState.fm s x) =
      ⟨if 0 < KState.fm s x then s.nv else KState.fu s x,
        if 0 < y then s.nv + KState.fm s x else KState.ft s, false⟩ := hlam
  have hjk : KState.fj s x < s.UL.length := KState.faceJ_lt x (List.length_pos_iff.mpr hw.ne)
  have hjl : s0.UL.length ≤ KState.fj s x := by
    rw [hUL] at hk'
    simp only [List.length_append, List.length_take, List.length_singleton] at hk'
    omega
  have hlast : s.UL[s.UL.length - 1]? = some s.active := UL_last_active hw.ne
  have hft : s0.nv ≤ KState.ft s := (hc.u1 (s.UL.length - 1) s.active (by omega) hlast).1
  have hfu : s0.nv ≤ KState.fu s x ∨ KState.fu s x = (s0.edge s0.active).head := by
    have hje : s.UL[KState.fj s x]? = some s.UL[KState.fj s x] := List.getElem?_eq_getElem hjk
    have := (hc.u1 _ _ hjl hje).2
    have hfu' : KState.fu s x = (s.edge s.UL[KState.fj s x]).tail := by
      unfold KState.fu
      rw [List.drop_eq_getElem_cons hjk]
      rfl
    rw [hfu']
    rcases this with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  have hnvnv : s.nv ≤ (s.stepFace x y).nv := by rw [hnv']; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hUL, List.getElem?_append_left (by simp [List.length_take]; omega),
      List.getElem?_take_of_lt (by omega)]
    exact hc.u0 p hp
  · intro p e' hp he'
    rw [hUL] at he'
    rcases Nat.lt_or_ge p (KState.fj s x) with hlt | hge
    · rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take_of_lt hlt]
        at he'
      have helt : e' < s.E.length := hw.lt e' (by simp [List.mem_of_getElem? he'])
      rw [old e' helt]
      exact hc.u1 p e' hp he'
    · have hlt_take : (s.UL.take (KState.fj s x)).length = KState.fj s x := by
        simp [List.length_take]; omega
      rw [List.getElem?_append_right (by rw [hlt_take]; omega), hlt_take] at he'
      have hp0 : p - KState.fj s x = 0 := by
        by_contra hne
        obtain ⟨t, ht⟩ : ∃ t, p - KState.fj s x = t + 1 := ⟨p - KState.fj s x - 1, by omega⟩
        rw [ht] at he'
        simp at he'
      rw [hp0] at he'
      simp at he'
      subst he'
      rw [hlamF]
      refine ⟨?_, ?_⟩
      · by_cases hy : 0 < y
        · simp only [hy, ↓reduceIte]; omega
        · simp only [hy, ↓reduceIte]; exact hft
      · by_cases hm : 0 < KState.fm s x
        · right; simp only [hm, ↓reduceIte]; omega
        · simp only [hm, ↓reduceIte]
          rcases hfu with h1 | h1
          · right; exact h1
          · left; exact h1
  · intro v hv
    have hurV' : KState.urV (s.stepFace x y) =
        (if 0 < y then s.nv + KState.fm s x else KState.ft s) ::
          (((List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i)).map
            (fun e => ((s.stepFace x y).edge e).head) ++
            s.UR.map (fun e => ((s.stepFace x y).edge e).head)) := by
      simp only [KState.urV, hact, hlamF, hUR, List.map_append]
    rw [hurV'] at hv
    rcases List.mem_cons.mp hv with h1 | h1
    · rw [h1]; by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte]; omega
      · simp only [hy, ↓reduceIte]; exact hft
    · rcases List.mem_append.mp h1 with h2 | h2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hi' := List.mem_range.mp hi
        rw [hmR i hi']
        simp only
        split_ifs
        · omega
        · exact hft
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        have hflt : f < s.E.length := hw.lt f (by simp [hf])
        rw [old f hflt]
        apply hc.u2
        simp only [KState.urV, List.mem_cons, List.mem_map]
        exact Or.inr ⟨f, hf, rfl⟩
  · intro e' he1 he2
    rw [hlen] at he2
    by_cases hlt : e' < s.E.length
    · rw [old e' hlt]; exact hc.e1 e' he1 hlt
    · by_cases hf1 : e' < s.E.length + KState.fm s x
      · rw [show e' = s.E.length + (e' - s.E.length) by omega, hnR _ (by omega)]
        right; simp only; omega
      · by_cases hf2 : e' = s.E.length + KState.fm s x
        · subst hf2; rw [hlamF]
          by_cases hm : 0 < KState.fm s x
          · right; simp only [hm, ↓reduceIte]; omega
          · simp only [hm, ↓reduceIte]
            rcases hfu with h1 | h1
            · right; exact h1
            · left; exact h1
        · rw [show e' = s.E.length + KState.fm s x + 1 + (e' - (s.E.length + KState.fm s x + 1)) by omega,
            hmR _ (by omega)]
          right; simp only; omega

theorem CutInv.step {s0 s : KState} (h : KState.Inv s) (hc : CutInv s0 s)
    (hnv : s0.nv ≤ s.nv) (hk : s0.UL.length < s.UL.length) (t : Step)
    (hk' : s0.UL.length < (s.step t).UL.length) : CutInv s0 (s.step t) := by
  cases t with
  | east =>
    show CutInv s0 s.stepEast
    cases hUR : s.UR with
    | nil => exact CutInv.stepEast_nil h hc hnv hk hUR
    | cons e UR' => exact CutInv.stepEast_cons h hc hk hUR
  | face x y => exact CutInv.stepFace h hc hnv hk x y hk'

end BipolarBusemann.Internal.Quadrant

end
