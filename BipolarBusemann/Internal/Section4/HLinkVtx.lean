module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.Lemma413Stack
public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.KMSW.GeoEast
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Internal.Quadrant.Len

/-!
# `hlink`, part 1: the `S_1`-created vertices of the half-plane stage (packet HL)

`S1V ζ v`: the vertex id `v` is created at an `S_1` time (`Cv ζ t v`: created by the step leading to stage `t`).
`ColQ (S1c ζ) (S1V ζ) (stageN ζ t)` is the colour invariant of every stage `t` of `M_{n,∞}` (`ζ = shiftSeq ξ n`
with `L`, `R` unbounded below): an edge created at an `S_1` time has both endpoints created at `S_1` times, and
an edge created at an `S_2` time has its tail created at an `S_2` time.  It is proved by induction on the stage,
from the block structure of the colours of the upper-left and upper-right lists (`blockH_all`, `s1_part`,
`s2_part`).

Consequences, for the active edges `λ_j`:

* `s1c_of_tail` (out-closure of the `S_1` quiver): if the tail of `λ_j` is `S_1`-created, then `λ_j` is
  `S_1`-created;
* `s1v_of_s1c`: both endpoints of an `S_1`-created active edge are `S_1`-created vertices;
* `s1v_root`: the root `λ_0^-` is `S_1`-created.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant

def ColQ (S V : ℕ → Prop) (s : KState) : Prop :=
  ∀ e, e < s.E.length →
    (S e → V (s.edge e).tail ∧ V (s.edge e).head) ∧ (¬ S e → ¬ V (s.edge e).tail)

theorem colQ_stepFace {S V : ℕ → Prop} {s : KState} (hs : ColQ S V s) (x y : ℕ) (b : Prop)
    (hS : ∀ e, s.E.length ≤ e → e < (s.stepFace x y).E.length → (S e ↔ b))
    (hV : ∀ v, s.nv ≤ v → v < (s.stepFace x y).nv → (V v ↔ b))
    (h1 : b → V (fu s x) ∧ V (ft s))
    (h2 : ¬ b → fm s x = 0 → ¬ V (fu s x)) : ColQ S V (s.stepFace x y) := by
  intro e he
  have hlen := face_len s x y
  have hnv := stepFace_nv s x y
  by_cases hold : e < s.E.length
  · rw [face_old s x y hold]
    exact hs e hold
  · push Not at hold
    have hSe := hS e hold he
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hold
    rw [hlen] at he
    have hVnew : ∀ v, s.nv ≤ v → v < s.nv + fm s x + y → (V v ↔ b) := fun v a c => hV v a (by omega)
    by_cases hi1 : i < fm s x
    · rw [face_nR s x y hi1]
      simp only
      have ht := hVnew (s.nv + i) (by omega) (by omega)
      refine ⟨fun hS' => ⟨ht.2 (hSe.1 hS'), ?_⟩, fun hn => ?_⟩
      · split_ifs
        · exact (hVnew _ (by omega) (by omega)).2 (hSe.1 hS')
        · exact (h1 (hSe.1 hS')).1
      · rw [ht]; exact fun hb => hn (hSe.2 hb)
    · by_cases hi2 : i = fm s x
      · subst hi2
        rw [face_lam]
        simp only [faceLam]
        refine ⟨fun hS' => ⟨?_, ?_⟩, fun hn => ?_⟩
        · split_ifs with hm
          · exact (hVnew _ (by omega) (by omega)).2 (hSe.1 hS')
          · exact (h1 (hSe.1 hS')).1
        · split_ifs with hy
          · exact (hVnew _ (by omega) (by omega)).2 (hSe.1 hS')
          · exact (h1 (hSe.1 hS')).2
        · have hb : ¬ b := fun hb => hn (hSe.2 hb)
          split_ifs with hm
          · rw [hVnew _ (by omega) (by omega)]; exact hb
          · exact h2 hb (by omega)
      · obtain ⟨j, hj⟩ : ∃ j, i = fm s x + 1 + j := ⟨i - fm s x - 1, by omega⟩
        have hjy : j < y := by omega
        have hidx : s.E.length + i = s.E.length + fm s x + 1 + j := by omega
        rw [hidx, face_mR s x y hjy]
        rw [hidx] at hSe
        simp only
        have ht := hVnew (s.nv + fm s x + j) (by omega) (by omega)
        refine ⟨fun hS' => ⟨ht.2 (hSe.1 hS'), ?_⟩, fun hn => ?_⟩
        · split_ifs
          · exact (hVnew _ (by omega) (by omega)).2 (hSe.1 hS')
          · exact (h1 (hSe.1 hS')).2
        · rw [ht]; exact fun hb => hn (hSe.2 hb)

theorem colQ_stepEast_nil {S V : ℕ → Prop} {s : KState} (hs : ColQ S V s) (hU : s.UR = [])
    (hS : S s.E.length) (hV : V s.nv) (h1 : V (s.edge s.active).head) :
    ColQ S V s.stepEast := by
  obtain ⟨hE, -, -, -, -, hnv, -⟩ := stepEast_nil_fields s hU
  intro e he
  rw [hE] at he
  simp only [List.length_append, List.length_singleton] at he
  by_cases hold : e < s.E.length
  · have : s.stepEast.edge e = s.edge e := by
      rw [edge_def, hE, List.getElem?_append_left hold, edge_def]
    rw [this]
    exact hs e hold
  · have he' : e = s.E.length := by omega
    subst he'
    have : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
      rw [edge_def, hE]; simp
    rw [this]
    exact ⟨fun _ => ⟨h1, hV⟩, fun h => absurd hS h⟩

theorem colQ_stepEast_cons {S V : ℕ → Prop} {s : KState} (hw : WfP s) (hs : ColQ S V s) {e0 : ℕ}
    {U : List ℕ} (hU : s.UR = e0 :: U) : ColQ S V s.stepEast := by
  obtain ⟨h1, -, h3, -⟩ := stepEast_cons_edge hw hU
  intro e he
  rw [h3] at he
  rw [(h1 e).1, (h1 e).2]
  exact hs e he


/-- The vertex `v` is created by the step leading to stage `t` (or is an initial vertex, `t = 0`). -/
def Cv (ζ : ℕ → Step) (t v : ℕ) : Prop :=
  v < (stageN ζ t).nv ∧ (t = 0 ∨ (stageN ζ (t - 1)).nv ≤ v)

def S1V (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ t, T1 ζ t ∧ Cv ζ t v

theorem cv_unique {ζ : ℕ → Step} {t t' v : ℕ} (h : Cv ζ t v) (h' : Cv ζ t' v) : t = t' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases h'.2 with h0 | h0
    · omega
    · have := nv_stageN_mono ζ (show t ≤ t' - 1 by omega)
      have := h.1
      omega
  · rcases h.2 with h0 | h0
    · omega
    · have := nv_stageN_mono ζ (show t' ≤ t - 1 by omega)
      have := h'.1
      omega

theorem s1v_new {ζ : ℕ → Step} {t v : ℕ} (h1 : (stageN ζ t).nv ≤ v) (h2 : v < (stageN ζ (t + 1)).nv) :
    S1V ζ v ↔ T1 ζ (t + 1) := by
  have hc : Cv ζ (t + 1) v := ⟨h2, Or.inr (by simpa using h1)⟩
  constructor
  · rintro ⟨t', hT, hc'⟩
    rw [cv_unique hc' hc] at hT
    exact hT
  · intro hT
    exact ⟨t + 1, hT, hc⟩

theorem s1c_new {ζ : ℕ → Step} {t e : ℕ} (h1 : (stageN ζ t).E.length ≤ e)
    (h2 : e < (stageN ζ (t + 1)).E.length) : S1c ζ e ↔ T1 ζ (t + 1) := by
  have hc := cr_succ h1 h2
  constructor
  · rintro ⟨t', hT, hc'⟩
    rw [cr_unique hc' hc] at hT
    exact hT
  · intro hT
    exact ⟨t + 1, hT, hc⟩


theorem fu_spec {s : KState} (hk : 0 < s.UL.length) (x : ℕ) :
    ∃ c0, s.UL[fj s x]? = some c0 ∧ c0 ∈ s.UL ∧ fu s x = (s.edge c0).tail := by
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  refine ⟨s.UL[fj s x], by simp [hjk], List.getElem_mem _, ?_⟩
  unfold fu
  congr 3
  have := List.head?_drop (l := s.UL) (i := fj s x)
  simp [List.headD_eq_head?_getD, this, hjk]

theorem face_T1_ctx {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t x y : ℕ} (hz : ζ t = Step.face x y) (hT : T1 ζ (t + 1))
    (h : ColQ (S1c ζ) (S1V ζ) (stageN ζ t)) :
    S1V ζ (fu (stageN ζ t) x) ∧ S1V ζ (ft (stageN ζ t)) := by
  obtain ⟨k, h1, h2⟩ := hT
  have h1' : NRk ζ k ≤ t := by
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exfalso
      cases k with
      | zero => rw [NRk_zero] at h3; omega
      | succ k =>
        have := NRk_step_east hL hR k
        rw [h3, Nat.add_sub_cancel, hz] at this
        cases this
    · omega
  have hB := blockH_all hL hR k
  have hs1 := (s1_part hB h1' (by omega : t < NLk ζ k)).1
  have hwf := (inv_stageN ζ t).wf
  constructor
  · obtain ⟨hpK, -⟩ := s1_face hL h1' h2 hz
    obtain ⟨c0, hc0, hmem, hfu⟩ := fu_spec (List.length_pos_iff.mpr hwf.ne) x
    have hd : c0 ∈ (stageN ζ t).UL.drop (fj (stageN ζ t) x) := by
      have := List.head?_drop (l := (stageN ζ t).UL) (i := fj (stageN ζ t) x)
      rw [hc0] at this
      exact List.mem_of_mem_head? this
    have hd' := mem_drop_of_le (p := (stageN ζ (NRk ζ k)).UL.length - 1) hpK hd
    have hlt : c0 < (stageN ζ t).E.length := hwf.lt c0 (by simp [hmem])
    rw [hfu]
    exact ((h c0 hlt).1 (hs1 c0 hd')).1
  · have hm := lam_mem_drop hL (k := k) (T := t) h1' (by omega)
    have hlt := lamId_lt ζ t
    exact ((h _ hlt).1 (hs1 _ hm)).2

theorem face_T2_ctx {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t x y : ℕ} (hz : ζ t = Step.face x y) (hT : ¬ T1 ζ (t + 1))
    (h : ColQ (S1c ζ) (S1V ζ) (stageN ζ t)) (hm : fm (stageN ζ t) x = 0) :
    ¬ S1V ζ (fu (stageN ζ t) x) := by
  obtain ⟨k, h1, h2⟩ : T2 ζ (t + 1) := by
    rcases T1_or_T2 hL hR (t + 1) with h | h
    · exact absurd h hT
    · exact h
  have hwf := (inv_stageN ζ t).wf
  obtain ⟨c0, hc0, hmem, hfu⟩ := fu_spec (List.length_pos_iff.mpr hwf.ne) x
  have hlt : c0 < (stageN ζ t).E.length := hwf.lt c0 (by simp [hmem])
  have hns : ¬ S1c ζ c0 := by
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · -- t + 1 = NLk
      have ht : t = NLk ζ k - 1 := by omega
      obtain ⟨x', y', hz', -, hfj, hx⟩ := NL_face hL k
      rw [← ht, hz] at hz'
      cases hz'
      rw [← ht] at hfj hx
      have hNR := NRk_lt_NLk hL k
      obtain ⟨z0, Z, hZ, -⟩ := s1_UL hL (k := k) (t := t) (by omega) (by omega)
      have hlenUL : 0 < (stageN ζ t).UL.length := List.length_pos_iff.mpr hwf.ne
      have hfj' : fj (stageN ζ t) x < (stageN ζ (NRk ζ k)).UL.length - 1 := by
        unfold KState.fm KState.faceM at hm
        unfold KState.fj KState.faceJ at hfj ⊢
        omega
      have hc0' : c0 ∈ (stageN ζ (NRk ζ k)).UL.take ((stageN ζ (NRk ζ k)).UL.length - 1) := by
        rw [hZ] at hc0
        rw [List.getElem?_append_left (by rw [take_pK_length]; exact hfj')] at hc0
        exact List.mem_of_getElem? hc0
      exact (blockH_all hL hR k).2.2 c0 hc0'
    · exact s2_part hL hR (blockH_all hL hR k) (t := t) (by omega) (by omega) c0 hmem
  rw [hfu]
  exact (h c0 hlt).2 hns


theorem east_nil_T1 {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t : ℕ} (hz : ζ t = Step.east) (hU : (stageN ζ t).UR = []) : T1 ζ (t + 1) := by
  by_contra hT
  obtain ⟨k, h1, h2⟩ : T2 ζ (t + 1) := by
    rcases T1_or_T2 hL hR (t + 1) with h | h
    · exact absurd h hT
    · exact h
  have hNLt : NLk ζ k ≤ t := by
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exfalso
      obtain ⟨x, y, -, hf⟩ := NLk_step hL k
      rw [show NLk ζ k - 1 = t by omega, hz] at hf
      cases hf
    · omega
  have hgt := Rw2_gt_between hL hR k t hNLt (by omega)
  have hlen := (lengths_stageN ζ t).2.2
  rw [hU] at hlen
  have hle := walkMin_le (fun j => (ZwalkN ζ j).2) (j := NLk ζ k - 1) (n := t) (by omega)
  simp only [List.length_nil, Nat.cast_zero] at hlen
  have hsucc := Rw2_succ ζ t
  rw [hz] at hsucc
  simp only [Step.vec] at hsucc
  have hne := (NRk_spec hL hR k).2.2 (t + 1) (by omega) h2
  unfold Rw2 at hgt hsucc hne
  omega

theorem east_nil_ctx {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    {t : ℕ} (hz : ζ t = Step.east) (hU : (stageN ζ t).UR = [])
    (h : ColQ (S1c ζ) (S1V ζ) (stageN ζ t)) :
    S1V ζ (((stageN ζ t).edge (stageN ζ t).active).head) := by
  obtain ⟨k, h1, h2⟩ := east_nil_T1 hL hR hz hU
  rcases Nat.eq_or_lt_of_le h1 with h3 | h3
  · -- t + 1 = NRk k
    cases k with
    | zero => rw [NRk_zero] at h3; omega
    | succ k =>
      have hP4 := P4_vertex hL hR k
      have hNLk := NLk_lt_NRk hL hR k
      have hNRk := NRk_lt_NLk hL k
      have hN : NRk ζ (k + 1) = t + 1 := h3
      -- left side: tail of the new edge
      have hl : endId ζ (NRk ζ (k + 1)) false = ((stageN ζ t).edge (stageN ζ t).active).head := by
        rw [endId_eq_edge_ends ζ (le_refl (NRk ζ (k + 1))) false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hN]
        obtain ⟨hE, hUL', -⟩ := stepEast_nil_fields _ hU
        have hst : stageN ζ (t + 1) = (stageN ζ t).stepEast := by
          rw [stageN_succ413, hz]; rfl
        unfold lamId
        rw [hst]
        have : (stageN ζ t).stepEast.active = (stageN ζ t).E.length := by simp [KState.active, hUL']
        rw [this, edge_def, hE]
        simp
      -- right side: head of lam (NLk k - 1)
      have hr : endId ζ (NLk ζ k - 1) true = (((stageN ζ t).edge (lamId ζ (NLk ζ k - 1))).head) := by
        rw [endId_eq_edge_ends ζ (show NLk ζ k - 1 ≤ t by omega) true]
        simp
      have hm := lam_mem_drop hL (k := k) (T := NLk ζ k - 1) (by omega) (by omega)
      have hs1 := (s1_part (blockH_all hL hR k) (t := NLk ζ k - 1) (by omega) (by omega)).1 _ hm
      have hlt := lt_of_lt_of_le (lamId_lt ζ (NLk ζ k - 1)) (stageN_E_mono ζ (show NLk ζ k - 1 ≤ t by omega))
      rw [← hl, hP4, hr]
      exact ((h _ hlt).1 hs1).2
  · have h1' : NRk ζ k ≤ t := by omega
    have hm := lam_mem_drop hL (k := k) (T := t) h1' (by omega)
    have hs1 := (s1_part (blockH_all hL hR k) (t := t) h1' (by omega)).1 _ hm
    exact ((h _ (lamId_lt ζ t)).1 hs1).2


theorem colQ_succ {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (t : ℕ) (h : ColQ (S1c ζ) (S1V ζ) (stageN ζ t)) :
    ColQ (S1c ζ) (S1V ζ) (stageN ζ (t + 1)) := by
  have hS : ∀ e, (stageN ζ t).E.length ≤ e → e < (stageN ζ (t + 1)).E.length →
      (S1c ζ e ↔ T1 ζ (t + 1)) := fun e h1 h2 => s1c_new h1 h2
  have hV : ∀ v, (stageN ζ t).nv ≤ v → v < (stageN ζ (t + 1)).nv → (S1V ζ v ↔ T1 ζ (t + 1)) :=
    fun v h1 h2 => s1v_new h1 h2
  rcases hz : ζ t with _ | ⟨x, y⟩
  · have hst : stageN ζ (t + 1) = (stageN ζ t).stepEast := by
      rw [stageN_succ413, hz]; rfl
    rw [hst] at hS hV ⊢
    cases hU : (stageN ζ t).UR with
    | nil =>
      obtain ⟨hE, -, -, -, -, hnv, -⟩ := stepEast_nil_fields _ hU
      have hT := east_nil_T1 hL hR hz hU
      refine colQ_stepEast_nil h hU ((hS _ le_rfl (by rw [hE]; simp)).2 hT)
        ((hV _ le_rfl (by rw [hnv]; omega)).2 hT) (east_nil_ctx hL hR hz hU h)
    | cons e0 U =>
      exact colQ_stepEast_cons (inv_stageN ζ t).wf h hU
  · have hst : stageN ζ (t + 1) = (stageN ζ t).stepFace x y := by
      rw [stageN_succ413, hz]; rfl
    rw [hst] at hS hV ⊢
    refine colQ_stepFace h x y (T1 ζ (t + 1)) hS hV ?_ ?_
    · intro hT
      exact face_T1_ctx hL hR hz hT h
    · intro hT hm
      exact face_T2_ctx hL hR hz hT h hm

theorem colQ_zero (ζ : ℕ → Step) (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) :
    ColQ (S1c ζ) (S1V ζ) (stageN ζ 0) := by
  intro e he
  have hE : (stageN ζ 0).E.length = 1 := by simp [stageN, KState.init]
  have he0 : e = 0 := by omega
  subst he0
  have hT : T1 ζ 0 := ⟨0, by rw [NRk_zero], by have := NRk_lt_NLk hL 0; rw [NRk_zero] at this; exact this⟩
  have hS : S1c ζ 0 := ⟨0, hT, by simp [Cr, hE]⟩
  have hed : (stageN ζ 0).edge 0 = ⟨0, 1, false⟩ := by
    simp [stageN, KState.init, KState.edge]
  have hnv : (stageN ζ 0).nv = 2 := by simp [stageN, KState.init]
  rw [hed]
  refine ⟨fun _ => ⟨⟨0, hT, by simp [Cv, hnv]⟩, ⟨0, hT, by simp [Cv, hnv]⟩⟩, fun h => absurd hS h⟩

theorem colQ_all {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (t : ℕ) : ColQ (S1c ζ) (S1V ζ) (stageN ζ t) := by
  induction t with
  | zero => exact colQ_zero ζ hL
  | succ t ih => exact colQ_succ hL hR t ih

/-- Out-closure: an active edge whose tail is `S_1`-created is `S_1`-created. -/
theorem s1c_of_tail {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (j : ℕ) (h : S1V ζ (endId ζ j false)) : S1c ζ (lamId ζ j) := by
  by_contra hn
  have := (colQ_all hL hR j (lamId ζ j) (lamId_lt ζ j)).2 hn
  have e := endId_eq_edge_ends ζ (le_refl j) false
  simp only [Bool.false_eq_true, ↓reduceIte] at e
  rw [← e] at this
  exact this h

theorem s1v_of_s1c {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (j : ℕ) (σ : Bool) (h : S1c ζ (lamId ζ j)) : S1V ζ (endId ζ j σ) := by
  have := (colQ_all hL hR j (lamId ζ j) (lamId_lt ζ j)).1 h
  rw [endId_eq_edge_ends ζ (le_refl j) σ]
  cases σ
  · exact this.1
  · exact this.2

theorem s1v_root {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) : S1V ζ (endId ζ 0 false) := by
  have hT : T1 ζ 0 := ⟨0, by rw [NRk_zero], by have := NRk_lt_NLk hL 0; rw [NRk_zero] at this; exact this⟩
  refine ⟨0, hT, ?_⟩
  rw [endId_zero_false]
  simp [Cv, stageN, KState.init]

end BipolarBusemann.Internal.Section4
