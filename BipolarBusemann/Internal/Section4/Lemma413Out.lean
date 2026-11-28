module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Corner
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Internal.Infinite.LocalOut
public import BipolarBusemann.Internal.KMSW.GlueStepBase

/-!
# Lemma 4.13 (packet B3F): the leftmost outgoing edge at an interior vertex of a face boundary

`RInt s f` says that `f` is a non-first edge of the right boundary of a recorded face of the state `s` (so the
tail of `f` is an interior vertex of that boundary and the face lies immediately to the left of `f`).  The
invariant `OutInv` of reachable states (`outInv_stageN`) records that every recorded face starts its left
boundary with a present edge younger than its right boundary, and that at the tail of an `RInt` edge `f` no
other present outgoing edge is on the upper-left boundary or is itself `RInt`.  Consequently
(`leftOut_of_rint`) the frozen selector `KState.leftOut` at the tail of a present `RInt` edge `f` is `f`:
this is the uniqueness half of "every edge of `Z` is the leftmost outgoing edge of its tail".
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- `f` is a non-first edge of the right boundary of a recorded face. -/
def RInt (s : KState) (f : ℕ) : Prop :=
  ∃ rl ∈ s.faces, ∃ (X Y : List ℕ) (g : ℕ), rl.1 = X ++ g :: f :: Y

/-- The invariant behind the leftmost outgoing edges at consumed vertices. -/
structure OutInv (s : KState) : Prop where
  hd : ∀ rl ∈ s.faces, ∃ (l : ℕ) (Lb : List ℕ), rl.2 = l :: Lb ∧ l < s.E.length ∧
    (s.edge l).missing = false ∧ ∀ e ∈ rl.1, e < l
  uniq : ∀ f, RInt s f → ∀ f', f' < s.E.length → (s.edge f').missing = false →
    (s.edge f').tail = (s.edge f).tail → f' ≠ f → f' ∉ s.UL ∧ ¬ RInt s f'

theorem OutInv.init : OutInv KState.init :=
  ⟨by simp [KState.init], by rintro f ⟨rl, hrl, -⟩; simp [KState.init] at hrl⟩

theorem ul_nodup_of_wf {s : KState} (h : KState.WfP s) : s.UL.Nodup := by
  have h1 : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have h2 : s.outerCycle.Nodup := by
    simp only [KState.cycles, List.flatten_cons] at h1
    exact (List.nodup_append.mp h1).1
  simp only [KState.outerCycle, List.nodup_append] at h2
  obtain ⟨⟨⟨h3, _, _⟩, _⟩, _⟩ := h2
  exact List.Nodup.of_map _ h3

theorem rint_lt {s : KState} (h : KState.Inv s) {f : ℕ} (hf : RInt s f) : f < s.E.length := by
  obtain ⟨rl, hrl, X, Y, g, hR⟩ := hf
  exact KState.WfP.face_lt h.wf hrl f (by rw [List.mem_append, hR]; simp)

theorem rint_not_outer {s : KState} (h : KState.Good s) {f : ℕ} (hf : RInt s f) :
    2 * f ∉ s.outerCycle := by
  obtain ⟨rl, hrl, X, Y, g, hR⟩ := hf
  exact KState.face_not_outer h (List.mem_map.mpr ⟨rl, hrl, rfl⟩) _
    (by simp [KState.faceCycle, hR])

theorem rint_not_UL {s : KState} (h : KState.Good s) {f : ℕ} (hf : RInt s f) : f ∉ s.UL := by
  intro hU
  exact rint_not_outer h hf (by simp [KState.outerCycle, hU])

theorem rint_not_UR {s : KState} (h : KState.Good s) {f : ℕ} (hf : RInt s f) : f ∉ s.UR := by
  intro hU
  exact rint_not_outer h hf (by simp [KState.outerCycle, hU])

theorem rint_tail_not_urV {s : KState} (h : KState.Good s) {f : ℕ} (hf : RInt s f) :
    (s.edge f).tail ∉ KState.urV s := by
  have hlt := rint_lt h.inv hf
  cases hm : (s.edge f).missing with
  | false => exact h.inv.snk_pres f hlt hm
  | true =>
    rcases h.geo.miss f hlt hm with hU | hL
    · exact absurd hU (rint_not_UR h hf)
    · intro hv
      exact h.inv.ur_ss _ hv (h.inv.src_ll f hL).1

theorem ul_tail_inj {s : KState} (h : KState.Good s) {a b : ℕ} (ha : a ∈ s.UL) (hb : b ∈ s.UL)
    (hab : (s.edge a).tail = (s.edge b).tail) : a = b := by
  obtain ⟨a0, t1, t2, b0, hUL, -⟩ := h.geo.ex
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hij : i = j := tails_inj h.acyc s.UL
    (fun e he => ⟨h.inv.wf.lt e (by simp [he]), h.inv.wf.ul e he⟩)
    (fun i a b h1 h2 => by
      obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp h1
      obtain ⟨hi2, rfl⟩ := List.getElem?_eq_some_iff.mp h2
      exact KState.FW.chain_succ hUL i hi2)
    (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hab
  subst hij
  rfl

theorem OutInv.stepEast_cons {s : KState} (hs : KState.Good s) (h : OutInv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : OutInv s.stepEast := by
  obtain ⟨hE, hUL, -, -, -, -, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  have he : e < s.E.length := hs.inv.wf.lt e (by simp [hUR])
  have hem : (s.edge e).missing = true := hs.inv.wf.ur e (by simp [hUR])
  have hlen : s.stepEast.E.length = s.E.length := by rw [hE]; simp
  have htail : ∀ f, (s.stepEast.edge f).tail = (s.edge f).tail := by
    intro f
    rw [KState.edge_of_E_eq s _ hE f]
    split_ifs with h1 <;> first | rfl | (subst h1; rfl)
  have hmiss : ∀ f, f ≠ e → (s.stepEast.edge f).missing = (s.edge f).missing := by
    intro f hfe
    have hne : ¬ e = f := fun h => hfe h.symm
    rw [KState.edge_of_E_eq s _ hE f]; simp [hne]
  have hint : ∀ f, RInt s.stepEast f ↔ RInt s f := by intro f; unfold RInt; rw [hfa]
  refine ⟨?_, ?_⟩
  · intro rl hrl
    rw [hfa] at hrl
    obtain ⟨l, Lb, h1, h2, h3, h4⟩ := h.hd rl hrl
    refine ⟨l, Lb, h1, by rw [hlen]; exact h2, ?_, h4⟩
    rw [hmiss l (by rintro rfl; rw [hem] at h3; cases h3)]; exact h3
  · intro f hf f' hf' hm ht hne
    rw [hint] at hf ⊢
    rw [hlen] at hf'
    rw [htail, htail] at ht
    by_cases hfe : f' = e
    · exfalso
      subst hfe
      have h1 := active_head_of_ur hs.inv hUR
      exact rint_tail_not_urV hs hf (by rw [← ht, h1]; simp [KState.urV])
    · rw [hmiss f' hfe] at hm
      obtain ⟨a, b⟩ := h.uniq f hf f' hf' hm ht hne
      refine ⟨?_, b⟩
      rw [hUL]
      simp [a, hfe]

theorem OutInv.stepEast_nil {s : KState} (hs : KState.Good s) (h : OutInv s) (hUR : s.UR = []) :
    OutInv s.stepEast := by
  obtain ⟨hE, hUL, -, -, -, -, hfa⟩ := KState.stepEast_nil_fields s hUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
  have hold : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
  have hnew : (s.stepEast.edge s.E.length).tail = (s.edge s.active).head := by
    rw [KState.edge_def, hE]; simp
  have hint : ∀ f, RInt s.stepEast f ↔ RInt s f := by intro f; unfold RInt; rw [hfa]
  refine ⟨?_, ?_⟩
  · intro rl hrl
    rw [hfa] at hrl
    obtain ⟨l, Lb, h1, h2, h3, h4⟩ := h.hd rl hrl
    exact ⟨l, Lb, h1, by rw [hlen]; omega, by rw [hold l h2]; exact h3, h4⟩
  · intro f hf f' hf' hm ht hne
    rw [hint] at hf ⊢
    have hfl := rint_lt hs.inv hf
    rw [hold f hfl] at ht
    rw [hlen] at hf'
    by_cases hfe : f' = s.E.length
    · exfalso
      subst hfe
      rw [hnew] at ht
      exact rint_tail_not_urV hs hf (by rw [← ht]; simp [KState.urV])
    · have hf'' : f' < s.E.length := by omega
      rw [hold f' hf''] at hm ht
      obtain ⟨a, b⟩ := h.uniq f hf f' hf'' hm ht hne
      refine ⟨?_, b⟩
      rw [hUL]
      simp [a, hfe]

theorem head?_ne_of_nodup_split {l X Y : List ℕ} {g f : ℕ} (hnd : l.Nodup) (h : l = X ++ g :: f :: Y) :
    l.head? ≠ some f := by
  subst h
  cases X with
  | nil =>
    simp only [List.nil_append, List.head?_cons, ne_eq, Option.some.injEq]
    rintro rfl
    simp at hnd
  | cons a X =>
    simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
    rintro rfl
    simp at hnd

theorem OutInv.stepFace {s : KState} (hs : KState.Good s) (h : OutInv s) (x y : ℕ) :
    OutInv (s.stepFace x y) := by
  have hw := hs.inv.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => KState.face_old s x y hf
  have hlen := KState.face_len s x y
  have hfaces := KState.stepFace_faces s x y
  have hULn := ul_nodup_of_wf hw
  have hj : KState.fj s x < s.UL.length := KState.faceJ_lt x hk
  -- the consumed part
  obtain ⟨c0, C', hC⟩ : ∃ c0 C', s.UL.drop (KState.fj s x) = c0 :: C' := by
    cases hd : s.UL.drop (KState.fj s x) with
    | nil => have := List.drop_eq_nil_iff.mp hd; omega
    | cons a l => exact ⟨a, l, rfl⟩
  have hCsub : ∀ c ∈ s.UL.drop (KState.fj s x), c ∈ s.UL := fun c hc => List.mem_of_mem_drop hc
  have hc0 : c0 ∈ s.UL := hCsub c0 (by rw [hC]; simp)
  have hCnd : (s.UL.drop (KState.fj s x)).Nodup := hULn.sublist (List.drop_sublist _ _)
  have hlamT : ((s.stepFace x y).edge (s.E.length + KState.fm s x)).tail =
      if 0 < KState.fm s x then s.nv else (s.edge c0).tail := by
    rw [KState.face_lam]
    simp [KState.faceLam, KState.fu, hC]
  have hlamP : ((s.stepFace x y).edge (s.E.length + KState.fm s x)).missing = false := by
    rw [KState.face_lam]; rfl
  -- new right boundary
  have hNnd : ((List.range (KState.fm s x)).map (fun i => s.E.length + i) ++
      s.UL.drop (KState.fj s x)).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range, hCnd, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    have := hw.lt b (by simp [hCsub b hb])
    omega
  -- classification of the interior edges of the new state
  have hcls : ∀ f, RInt (s.stepFace x y) f → RInt s f ∨
      (∃ i, 1 ≤ i ∧ i < KState.fm s x ∧ f = s.E.length + i) ∨
      (f ∈ s.UL.drop (KState.fj s x) ∧ (0 < KState.fm s x ∨ f ≠ c0)) := by
    rintro f ⟨rl, hrl, X, Y, g, hR⟩
    rw [hfaces, List.mem_append, List.mem_singleton] at hrl
    rcases hrl with hrl | rfl
    · exact Or.inl ⟨rl, hrl, X, Y, g, hR⟩
    · right
      simp only at hR
      have hne := head?_ne_of_nodup_split hNnd hR
      have hmem : f ∈ (List.range (KState.fm s x)).map (fun i => s.E.length + i) ++
          s.UL.drop (KState.fj s x) := by rw [hR]; simp
      rcases List.mem_append.mp hmem with hm | hm
      · left
        simp only [List.mem_map, List.mem_range] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        refine ⟨i, ?_, hi, rfl⟩
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        apply hne
        obtain ⟨m, hm⟩ : ∃ m, KState.fm s x = m + 1 := ⟨KState.fm s x - 1, by omega⟩
        rw [hm, List.range_succ_eq_map]
        simp
      · right
        refine ⟨hm, ?_⟩
        by_contra hcon
        push Not at hcon
        obtain ⟨h0, rfl⟩ := hcon
        apply hne
        have : KState.fm s x = 0 := by omega
        rw [this, hC]
        simp
  have htl : ∀ f, RInt s f → ((s.stepFace x y).edge f).tail = (s.edge f).tail := fun f hf => by
    rw [hold f (rint_lt hs.inv hf)]
  refine ⟨?_, ?_⟩
  · intro rl hrl
    rw [hfaces, List.mem_append, List.mem_singleton] at hrl
    rcases hrl with hrl | rfl
    · obtain ⟨l, Lb, h1, h2, h3, h4⟩ := h.hd rl hrl
      exact ⟨l, Lb, h1, by rw [hlen]; omega, by rw [hold l h2]; exact h3, h4⟩
    · refine ⟨s.E.length + KState.fm s x, _, rfl, by rw [hlen]; omega, hlamP, ?_⟩
      intro e he
      rcases List.mem_append.mp he with hm | hm
      · simp only [List.mem_map, List.mem_range] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        omega
      · have := hw.lt e (by simp [hCsub e hm])
        omega
  · intro f hf f' hf' hm ht hne
    -- `f'` is an old present edge or the new active edge
    have hf'cases : (f' < s.E.length ∧ (s.edge f').missing = false) ∨ f' = s.E.length + KState.fm s x := by
      by_cases h1 : f' < s.E.length
      · left; exact ⟨h1, by rw [← hold f' h1]; exact hm⟩
      · right
        by_contra h2
        rcases Nat.lt_or_ge f' (s.E.length + KState.fm s x) with h3 | h3
        · obtain ⟨i, rfl⟩ : ∃ i, f' = s.E.length + i := ⟨f' - s.E.length, by omega⟩
          rw [KState.face_nR s x y (show i < KState.fm s x by omega)] at hm
          cases hm
        · obtain ⟨i, rfl⟩ : ∃ i, f' = s.E.length + KState.fm s x + 1 + i :=
            ⟨f' - (s.E.length + KState.fm s x + 1), by omega⟩
          rw [KState.face_mR s x y (show i < y by omega)] at hm
          cases hm
    rcases hf'cases with ⟨hf'l, hf'p⟩ | rfl
    · -- old present edge
      rw [hold f' hf'l] at ht
      have hUL' : f' ∈ (s.stepFace x y).UL → f' ∈ s.UL := by
        rw [KState.stepFace_UL]
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h1
        · exact List.mem_of_mem_take h1
        · simp at h1; omega
      rcases hcls f hf with hfo | ⟨i, hi1, hi2, rfl⟩ | ⟨hfC, hfx⟩
      · rw [htl f hfo] at ht
        obtain ⟨a, b⟩ := h.uniq f hfo f' hf'l hf'p ht hne
        refine ⟨fun hc => a (hUL' hc), fun hc => ?_⟩
        rcases hcls f' hc with h1 | ⟨i, -, -, rfl⟩ | ⟨h1, -⟩
        · exact b h1
        · omega
        · exact a (hCsub f' h1)
      · exfalso
        rw [KState.face_nR s x y hi2] at ht
        have := (hw.edge_lt hf'l).1
        simp only at ht
        omega
      · have hfU : f ∈ s.UL := hCsub f hfC
        have hfl : f < s.E.length := hw.lt f (by simp [hfU])
        rw [hold f hfl] at ht
        refine ⟨fun hc => hne (ul_tail_inj hs (hUL' hc) hfU ht), fun hc => ?_⟩
        rcases hcls f' hc with h1 | ⟨i, -, -, rfl⟩ | ⟨h1, -⟩
        · exact (h.uniq f' h1 f hfl (hw.ul f hfU) ht.symm (fun h => hne h.symm)).1 hfU
        · omega
        · exact hne (ul_tail_inj hs (hCsub f' h1) hfU ht)
    · -- the new active edge: its tail is never an interior vertex
      exfalso
      rw [hlamT] at ht
      rcases hcls f hf with hfo | ⟨i, hi1, hi2, rfl⟩ | ⟨hfC, hfx⟩
      · rw [htl f hfo] at ht
        have hfl := rint_lt hs.inv hfo
        split_ifs at ht with h0
        · have := (hw.edge_lt hfl).1; omega
        · have hc0l : c0 < s.E.length := hw.lt c0 (by simp [hc0])
          exact (h.uniq f hfo c0 hc0l (hw.ul c0 hc0) ht
            (fun h => rint_not_UL hs hfo (h ▸ hc0))).1 hc0
      · rw [KState.face_nR s x y hi2] at ht
        simp only at ht
        split_ifs at ht with h0
        · omega
        · omega
      · have hfU : f ∈ s.UL := hCsub f hfC
        have hfl : f < s.E.length := hw.lt f (by simp [hfU])
        rw [hold f hfl] at ht
        split_ifs at ht with h0
        · have := (hw.edge_lt hfl).1; omega
        · rcases hfx with h1 | h1
          · exact h0 h1
          · exact h1 (ul_tail_inj hs hc0 hfU ht).symm

theorem OutInv.step {s : KState} (hs : KState.Good s) (h : OutInv s) (t : Step) : OutInv (s.step t) := by
  cases t with
  | east =>
    show OutInv s.stepEast
    cases hUR : s.UR with
    | nil => exact h.stepEast_nil hs hUR
    | cons e UR' => exact h.stepEast_cons hs hUR
  | face x y => exact h.stepFace hs x y

theorem outInv_stageN (ζ : ℕ → Step) (k : ℕ) : OutInv (stageN ζ k) := by
  induction k with
  | zero => exact OutInv.init
  | succ k ih => exact ih.step (KState.good_stageN ζ k) (ζ k)

/-- The corner to the left of a non-first edge `f` of a right boundary is the reversed in-dart of its
predecessor. -/
theorem rint_leftNb {s : KState} (hI : KState.Inv s) {rl : List ℕ × List ℕ} (hrl : rl ∈ s.faces)
    {X Y : List ℕ} {g f : ℕ} (hR : rl.1 = X ++ g :: f :: Y) : s.leftNb (2 * f) = some (2 * g + 1) := by
  have hnd := KState.rl_nodup hI
  have hc : KState.faceCycle rl ∈ s.cycles := by
    simp only [KState.cycles, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, hrl, rfl⟩
  have hcnd : (KState.faceCycle rl).Nodup := (List.nodup_flatten.mp hnd).1 _ hc
  have hcyc : KState.faceCycle rl = (X.map (2 * ·)) ++ 2 * g :: 2 * f ::
      (Y.map (2 * ·) ++ rl.2.reverse.map (2 * · + 1)) := by
    simp [KState.faceCycle, hR]
  have hg : 2 * g ∈ KState.faceCycle rl := by rw [hcyc]; simp
  have hf : 2 * f ∈ KState.faceCycle rl := by rw [hcyc]; simp
  have hnx : CycPart.nxt (KState.faceCycle rl) (2 * g) = 2 * f := CycPart.rl_nxt_pair hcnd hcyc
  have hp : s.phiInv? (2 * f) = some (2 * g) := by
    rw [KState.phiInv?_of_mem hnd hc hf, ← hnx, CycPart.prv_nxt hcnd hg]
  unfold KState.leftNb
  rw [hp]
  simp only [Option.map_some]
  congr 1
  rw [KState.xor1_even]

/-- **The leftmost outgoing edge at an interior vertex.**  If `f` is a present non-first edge of the right
boundary of a recorded face of a reachable state, then `f` is the leftmost outgoing edge at its tail. -/
theorem leftOut_of_rint {s : KState} (hs : KState.Good s) (h : OutInv s) {f : ℕ} (hf : RInt s f)
    (hp : (s.edge f).missing = false) : s.leftOut (s.edge f).tail = some f := by
  have hfl := rint_lt hs.inv hf
  have hnd := KState.rl_nodup hs.inv
  have hmem : ∀ d, d ∈ (s.outDarts (s.edge f).tail).filter s.isLeftOut ↔ d ∈ [2 * f] := by
    intro d
    rw [List.mem_filter, KState.mem_outDarts, List.mem_singleton]
    constructor
    · rintro ⟨⟨hd, hpd, hvt⟩, hlo⟩
      rw [KState.presentFwd_iff hd] at hpd
      obtain ⟨f', rfl⟩ : ∃ f', d = 2 * f' := ⟨d / 2, by omega⟩
      have e2 : 2 * f' / 2 = f' := by omega
      rw [e2] at hpd
      rw [KState.vt_fwd] at hvt
      by_contra hne
      have hne' : f' ≠ f := fun h => hne (by rw [h])
      obtain ⟨hU, hI⟩ := h.uniq f hf f' (by omega) hpd.2 hvt hne'
      obtain ⟨c, hc, hdc⟩ := CycPart.exists_cyc hs.perm hd
      simp only [KState.cycles, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨rl, hrl, rfl⟩
      · simp only [KState.outerCycle, List.mem_append, List.mem_map, List.mem_reverse] at hdc
        rcases hdc with ((⟨a, ha, h2⟩ | ⟨a, ha, h2⟩) | ⟨a, ha, h2⟩) | ⟨a, ha, h2⟩
        · have : a = f' := by omega
          exact hU (this ▸ ha)
        · have : a = f' := by omega
          have hmm := hs.inv.wf.ur a ha
          rw [this, hpd.2] at hmm
          cases hmm
        · omega
        · omega
      · obtain ⟨l, Lb, hLb, hl, hlm, hlt⟩ := h.hd rl hrl
        have hfR : f' ∈ rl.1 := by
          simp only [KState.faceCycle, List.mem_append, List.mem_map, List.mem_reverse] at hdc
          rcases hdc with ⟨a, ha, h2⟩ | ⟨a, ha, h2⟩
          · have : a = f' := by omega
            exact this ▸ ha
          · omega
        obtain ⟨X, Y, hXY⟩ := List.append_of_mem hfR
        rcases List.eq_nil_or_concat X with rfl | ⟨X', g, rfl⟩
        swap
        · exact hI ⟨rl, hrl, X', Y, g, by rw [hXY]; simp⟩
        have hcyc : KState.faceCycle rl =
            2 * f' :: (Y.map (2 * ·) ++ Lb.reverse.map (2 * · + 1)) ++ [2 * l + 1] := by
          simp [KState.faceCycle, hXY, hLb]
        have hcm : KState.faceCycle rl ∈ s.cycles := by
          simp only [KState.cycles, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, hrl, rfl⟩
        have hcnd : (KState.faceCycle rl).Nodup := (List.nodup_flatten.mp hnd).1 _ hcm
        have hlast : 2 * l + 1 ∈ KState.faceCycle rl := by rw [hcyc]; simp
        have hnx : CycPart.nxt (KState.faceCycle rl) (2 * l + 1) = 2 * f' :=
          CycPart.rl_nxt_last hcnd hcyc
        have hpi : s.phiInv? (2 * f') = some (2 * l + 1) := by
          rw [KState.phiInv?_of_mem hnd hcm hdc, ← hnx, CycPart.prv_nxt hcnd hlast]
        have hnb : s.leftNb (2 * f') = some (2 * l) := by
          unfold KState.leftNb
          rw [hpi]
          simp [KState.xor1_odd]
        have hno : 2 * f' ∉ s.outerCycle :=
          KState.face_not_outer hs (List.mem_map.mpr ⟨rl, hrl, rfl⟩) _ hdc
        have hpl : s.presentFwd (2 * l) = true := by
          rw [KState.presentFwd_iff (by omega)]
          exact ⟨by omega, by rw [show 2 * l / 2 = l by omega]; exact hlm⟩
        have hlf := hlt f' hfR
        unfold KState.isLeftOut at hlo
        rw [hnb] at hlo
        simp only [hno, decide_false, Bool.false_or, hpl, Bool.not_true, Bool.or_false,
          Bool.and_eq_true, beq_iff_eq] at hlo
        omega
    · rintro rfl
      obtain ⟨rl, hrl, X, Y, g, hR⟩ := hf
      have hpf : s.presentFwd (2 * f) = true := by
        rw [KState.presentFwd_iff (by omega)]
        exact ⟨by omega, by rw [show 2 * f / 2 = f by omega]; exact hp⟩
      refine ⟨⟨by omega, hpf, KState.vt_fwd s f⟩, ?_⟩
      unfold KState.isLeftOut
      rw [hpf, rint_leftNb hs.inv hrl hR]
      have : s.presentFwd (2 * g + 1) = false := by
        unfold KState.presentFwd; simp
      simp [this]
  have hnodup : ((s.outDarts (s.edge f).tail).filter s.isLeftOut).Nodup :=
    (KState.outDarts_nodup s _).filter _
  have heq : (s.outDarts (s.edge f).tail).filter s.isLeftOut = [2 * f] :=
    List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnodup (List.nodup_singleton _)).mpr hmem)
  unfold KState.leftOut
  rw [heq]
  simp

end BipolarBusemann.Internal.Section4

end
