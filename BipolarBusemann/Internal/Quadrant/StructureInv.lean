module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.QInv
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.KMSW.GeoEast

/-!
# Quadrant map: four further invariants of the KMSW stages (packet G0)

* `miss`: every missing edge lies on the upper-right or the lower-left boundary;
* `vin`: every vertex is either on `ssV` (the lower-left side) or the head of an edge;
* `vout`: every vertex is either on `urV` (the upper-right side) or the tail of an edge;
* `lrchain`: consecutive edges of the lower-right boundary are head-to-tail chained.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- Four further invariants of the KMSW stages. -/
structure QInv2 (s : KState) : Prop where
  miss : ∀ e < s.E.length, (s.edge e).missing = true → e ∈ s.UR ∨ e ∈ s.LL
  vin : ∀ v < s.nv, v ∈ KState.ssV s ∨ ∃ e < s.E.length, (s.edge e).head = v
  vout : ∀ v < s.nv, v ∈ KState.urV s ∨ ∃ e < s.E.length, (s.edge e).tail = v
  lrchain : ∀ i a b, s.LR[i]? = some a → s.LR[i+1]? = some b → (s.edge a).head = (s.edge b).tail

theorem QInv2.init : QInv2 KState.init := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he hm
    simp only [KState.init, List.length_singleton, Nat.lt_one_iff] at he
    subst he
    simp [KState.edge, KState.init] at hm
  · intro v hv
    simp only [KState.init] at hv
    interval_cases v
    · left; simp [KState.ssV, KState.edge, KState.init]
    · right; exact ⟨0, by simp [KState.init], by simp [KState.edge, KState.init]⟩
  · intro v hv
    simp only [KState.init] at hv
    interval_cases v
    · right; exact ⟨0, by simp [KState.init], by simp [KState.edge, KState.init]⟩
    · left; simp [KState.urV, KState.edge, KState.init, KState.active]
  · intro i a b ha hb
    simp [KState.init] at ha hb

theorem QInv2.stepEast_cons {s : KState} (h : KState.Inv s) (q : QInv2 s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : QInv2 s.stepEast := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  have helt : e < s.E.length := hw.lt e (by simp [hUR])
  have hact : s.stepEast.active = e := by
    apply active_eq; rw [hUL]; simp
  have hUL0 : s.UL.headD 0 = s.stepEast.UL.headD 0 := by
    rw [hUL]; cases hh : s.UL with
    | nil => exact absurd hh hw.ne
    | cons a l => simp
  have hss : KState.ssV s.stepEast = KState.ssV s := by
    simp only [KState.ssV, ← hUL0, hLL, (hth _).1, (hth _).2]
  have hf : ∀ f, f < s.E.length ↔ f < s.stepEast.E.length := by intro f; rw [hlen]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf' hm
    rw [hLL, hUR']
    have hfe : f ≠ e := by
      rintro rfl
      rw [hem] at hm; simp at hm
    rw [hmiss f hfe] at hm
    have hf'' : f < s.E.length := by rwa [hlen] at hf'
    rcases q.miss f hf'' hm with h1 | h1
    · left
      rw [hUR] at h1
      simpa [hfe] using h1
    · right; exact h1
  · intro v hv
    rw [hnv] at hv
    rw [hss]
    rcases q.vin v hv with h1 | ⟨f, hf1, hf2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨f, by rw [hlen]; exact hf1, by rw [(hth f).2]; exact hf2⟩
  · intro v hv
    rw [hnv] at hv
    rcases q.vout v hv with h1 | ⟨f, hf1, hf2⟩
    · have hurV : KState.urV s = (s.edge s.active).head :: (s.edge e).head ::
          UR'.map (fun e => (s.edge e).head) := by simp [KState.urV, hUR]
      have hurV' : KState.urV s.stepEast = (s.edge e).head ::
          UR'.map (fun e => (s.edge e).head) := by
        simp only [KState.urV, hact, hUR', (hth _).2]
      rw [hurV] at h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · right
        refine ⟨e, by rw [hlen]; exact helt, ?_⟩
        rw [(hth e).1, Inv.ur_first h hUR, h2]
      · left; rw [hurV']; exact h2
    · exact Or.inr ⟨f, by rw [hlen]; exact hf1, by rw [(hth f).1]; exact hf2⟩
  · intro i a b ha hb
    rw [hLR] at ha hb
    rw [(hth a).2, (hth b).1]
    exact q.lrchain i a b ha hb

theorem QInv2.stepEast_nil {s : KState} (h : KState.Inv s) (hq : QInv s) (q : QInv2 s)
    (hUR : s.UR = []) : QInv2 s.stepEast := by
  have hw := h.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s hUR
  have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
  have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
  have hact : s.stepEast.active = s.E.length := by
    apply active_eq; rw [hUL]; simp
  have hUL0 : s.stepEast.UL.headD 0 = s.UL.headD 0 := by
    rw [hUL]; cases hh : s.UL with
    | nil => exact absurd hh hw.ne
    | cons a l => simp
  have hlt0 : s.UL.headD 0 < s.E.length := by
    cases hh : s.UL with
    | nil => exact absurd hh hw.ne
    | cons a l => exact hw.lt a (by simp [hh])
  have hss : KState.ssV s.stepEast = KState.ssV s := by
    simp only [KState.ssV, hUL0, hLL, old _ hlt0]
    congr 1
    apply List.map_congr_left
    intro f hf
    rw [old f (hw.lt f (by simp [hf]))]
  have hurV : KState.urV s = [(s.edge s.active).head] := by simp [KState.urV, hUR]
  have hurV' : KState.urV s.stepEast = [s.nv] := by
    simp only [KState.urV, hact, hUR', new, List.map_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf hm
    rw [hlen] at hf
    rw [hUR', hLL]
    by_cases hfo : f < s.E.length
    · rw [old f hfo] at hm
      rcases q.miss f hfo hm with h1 | h1
      · rw [hUR] at h1; simp at h1
      · right; exact h1
    · have : f = s.E.length := by omega
      subst this
      rw [new] at hm; simp at hm
  · intro v hv
    rw [hnv] at hv
    rw [hss]
    by_cases hvo : v < s.nv
    · rcases q.vin v hvo with h1 | ⟨f, hf1, hf2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨f, by rw [hlen]; omega, by rw [old f hf1]; exact hf2⟩
    · have : v = s.nv := by omega
      subst this
      exact Or.inr ⟨s.E.length, by rw [hlen]; omega, by rw [new]⟩
  · intro v hv
    rw [hnv] at hv
    by_cases hvo : v < s.nv
    · rcases q.vout v hvo with h1 | ⟨f, hf1, hf2⟩
      · rw [hurV] at h1
        have : v = (s.edge s.active).head := by simpa using h1
        exact Or.inr ⟨s.E.length, by rw [hlen]; omega, by rw [new]; exact this.symm⟩
      · exact Or.inr ⟨f, by rw [hlen]; omega, by rw [old f hf1]; exact hf2⟩
    · have : v = s.nv := by omega
      subst this
      left; rw [hurV']; simp
  · intro i a b ha hb
    rw [hLR] at ha hb
    have := chain_snoc (p := fun a b => (s.stepEast.edge a).head = (s.stepEast.edge b).tail)
      (l := s.LR) (e := s.E.length)
      (fun i a b ha hb => by
        have h1 := hw.lt a (by simp [List.mem_of_getElem? ha])
        have h2 := hw.lt b (by simp [List.mem_of_getElem? hb])
        rw [old a h1, old b h2]; exact q.lrchain i a b ha hb)
      (fun a ha => by
        have h1 := hw.lt a (by simp [List.mem_of_getElem? (by rw [List.getLast?_eq_getElem?] at ha; exact ha)])
        rw [old a h1, new]
        exact hq.lrend a _ ha (by rw [hurV]; rfl)) i a b ha hb
    exact this

theorem QInv2.stepFace {s : KState} (h : KState.Inv s) (q : QInv2 s) (x y : ℕ) :
    QInv2 (s.stepFace x y) := by
  have hw := h.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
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
  have hLR := KState.stepFace_LR s x y
  have hLL := KState.stepFace_LL s x y
  have hnv := KState.stepFace_nv s x y
  have hact : (s.stepFace x y).active = s.E.length + KState.fm s x := by
    apply active_eq; rw [hUL]; simp
  have hlamF : (s.stepFace x y).edge (s.E.length + KState.fm s x) =
      ⟨if 0 < KState.fm s x then s.nv else KState.fu s x,
        if 0 < y then s.nv + KState.fm s x else KState.ft s, false⟩ := hlam
  have hmj : 0 < KState.fm s x → KState.fj s x = 0 := fun hm =>
    KState.faceM_pos (k := s.UL.length) (x := x) hm
  have hfu : KState.fu s x = (s.edge ((s.UL.drop (KState.fj s x)).headD 0)).tail := rfl
  have hlt0 : s.UL.headD 0 < s.E.length := by
    cases hh : s.UL with
    | nil => exact absurd hh hw.ne
    | cons a l => exact hw.lt a (by simp [hh])
  -- the new lower-left vertex list contains the old one
  have hLLsub : ∀ f ∈ s.LL, ((s.stepFace x y).edge f).head = (s.edge f).head ∧ f < s.E.length :=
    fun f hf => ⟨by rw [old f (hw.lt f (by simp [hf]))], hw.lt f (by simp [hf])⟩
  have hssV : ∀ w ∈ KState.ssV s, w ∈ KState.ssV (s.stepFace x y) := by
    intro w hwm
    simp only [KState.ssV, List.mem_cons, List.mem_map] at hwm ⊢
    rcases hwm with rfl | ⟨f, hf, rfl⟩
    · by_cases hj : KState.fj s x = 0
      · -- the new first upper-left edge is the new active edge
        have hULh : (s.stepFace x y).UL.headD 0 = s.E.length + KState.fm s x := by
          rw [hUL, hj]; simp
        by_cases hm : 0 < KState.fm s x
        · right
          refine ⟨s.E.length + (KState.fm s x - 1), ?_, ?_⟩
          · rw [hLL]; simp only [List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl ⟨_, by omega, rfl⟩
          · rw [hnR _ (by omega)]
            simp only [show ¬ (KState.fm s x - 1 + 1 < KState.fm s x) by omega, ite_false]
            simp [hfu, hj]
        · left
          rw [hULh, hlamF]
          simp [hm, hfu, hj]
      · left
        have : (s.stepFace x y).UL.headD 0 = s.UL.headD 0 := by
          rw [hUL]
          have hpos : 0 < KState.fj s x := Nat.pos_of_ne_zero hj
          cases hh : s.UL with
          | nil => exact absurd hh hw.ne
          | cons a l =>
            obtain ⟨j', hj'⟩ : ∃ j', KState.fj s x = j' + 1 := ⟨KState.fj s x - 1, by omega⟩
            rw [hj']; simp
        rw [this, old _ hlt0]
    · right
      refine ⟨f, ?_, (hLLsub f hf).1⟩
      rw [hLL]; exact List.mem_append_right _ hf
  have hurVsub : ∀ w ∈ KState.urV s, w ∈ KState.urV (s.stepFace x y) := by
    intro w hwm
    have hurV' : KState.urV (s.stepFace x y) =
        (if 0 < y then s.nv + KState.fm s x else KState.ft s) ::
          (((List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i)).map
            (fun e => ((s.stepFace x y).edge e).head) ++
            s.UR.map (fun e => ((s.stepFace x y).edge e).head)) := by
      simp only [KState.urV, hact, hlamF, hUR, List.map_append]
    rw [hurV']
    have hB : s.UR.map (fun e => ((s.stepFace x y).edge e).head) =
        s.UR.map (fun e => (s.edge e).head) := by
      apply List.map_congr_left
      intro f hf; rw [old f (hw.lt f (by simp [hf]))]
    rw [hB]
    simp only [KState.urV, List.mem_cons, List.mem_map] at hwm
    rcases hwm with rfl | ⟨f, hf, rfl⟩
    · by_cases hy : 0 < y
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        refine List.mem_map.mpr ⟨s.E.length + KState.fm s x + 1 + (y - 1), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨y - 1, List.mem_range.mpr (by omega), rfl⟩
        · rw [hmR (y - 1) (by omega)]
          simp only [show ¬ (y - 1 + 1 < y) by omega, ite_false]
          rfl
      · simp only [hy, ↓reduceIte]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf hm
    rw [hlen] at hf
    rw [hUR, hLL]
    by_cases hfo : f < s.E.length
    · rw [old f hfo] at hm
      rcases q.miss f hfo hm with h1 | h1
      · left; exact List.mem_append_right _ h1
      · right; exact List.mem_append_right _ h1
    · by_cases hf1 : f < s.E.length + KState.fm s x
      · right
        exact List.mem_append_left _ (List.mem_map.mpr ⟨f - s.E.length,
          List.mem_range.mpr (by omega), by omega⟩)
      · by_cases hf2 : f = s.E.length + KState.fm s x
        · subst hf2; rw [hlamF] at hm; simp at hm
        · left
          exact List.mem_append_left _ (List.mem_map.mpr ⟨f - (s.E.length + KState.fm s x + 1),
            List.mem_range.mpr (by omega), by omega⟩)
  · intro v hv
    rw [hnv] at hv
    by_cases hvo : v < s.nv
    · rcases q.vin v hvo with h1 | ⟨f, hf1, hf2⟩
      · exact Or.inl (hssV v h1)
      · exact Or.inr ⟨f, by rw [hlen]; omega, by rw [old f hf1]; exact hf2⟩
    · by_cases hv1 : v < s.nv + KState.fm s x
      · by_cases hv0 : v = s.nv
        · subst hv0
          left
          have hm : 0 < KState.fm s x := by omega
          have hj := hmj hm
          have : (s.stepFace x y).UL.headD 0 = s.E.length + KState.fm s x := by
            rw [hUL, hj]; simp
          simp only [KState.ssV, this, hlamF, hm, ite_true, List.mem_cons, true_or]
        · right
          refine ⟨s.E.length + (v - s.nv - 1), by rw [hlen]; omega, ?_⟩
          rw [hnR _ (by omega)]
          simp only [show v - s.nv - 1 + 1 < KState.fm s x by omega, ite_true]
          omega
      · right
        by_cases hv2 : v = s.nv + KState.fm s x
        · subst hv2
          refine ⟨s.E.length + KState.fm s x, by rw [hlen]; omega, ?_⟩
          rw [hlamF]
          simp only [show 0 < y by omega, ite_true]
        · refine ⟨s.E.length + KState.fm s x + 1 + (v - s.nv - KState.fm s x - 1),
            by rw [hlen]; omega, ?_⟩
          rw [hmR _ (by omega)]
          simp only [show v - s.nv - KState.fm s x - 1 + 1 < y by omega, ite_true]
          omega
  · intro v hv
    rw [hnv] at hv
    by_cases hvo : v < s.nv
    · rcases q.vout v hvo with h1 | ⟨f, hf1, hf2⟩
      · exact Or.inl (hurVsub v h1)
      · exact Or.inr ⟨f, by rw [hlen]; omega, by rw [old f hf1]; exact hf2⟩
    · right
      by_cases hv1 : v < s.nv + KState.fm s x
      · refine ⟨s.E.length + (v - s.nv), by rw [hlen]; omega, ?_⟩
        rw [hnR _ (by omega)]
        simp only
        omega
      · refine ⟨s.E.length + KState.fm s x + 1 + (v - s.nv - KState.fm s x),
          by rw [hlen]; omega, ?_⟩
        rw [hmR _ (by omega)]
        simp only
        omega
  · intro i a b ha hb
    rw [hLR] at ha hb
    have h1 := hw.lt a (by simp [List.mem_of_getElem? ha])
    have h2 := hw.lt b (by simp [List.mem_of_getElem? hb])
    rw [old a h1, old b h2]
    exact q.lrchain i a b ha hb

theorem QInv2.step {s : KState} (h : KState.Inv s) (hq : QInv s) (q : QInv2 s) (t : Step) :
    QInv2 (s.step t) := by
  cases t with
  | east =>
    show QInv2 s.stepEast
    cases hUR : s.UR with
    | nil => exact QInv2.stepEast_nil h hq q hUR
    | cons e UR' => exact QInv2.stepEast_cons h q hUR
  | face x y => exact QInv2.stepFace h q x y

theorem qinv2_stageN (ζ : ℕ → Step) (k : ℕ) : QInv2 (stageN ζ k) := by
  induction k with
  | zero => exact QInv2.init
  | succ k ih => exact QInv2.step (inv_stageN ζ k) (qinv_stageN ζ k) ih (ζ k)

end BipolarBusemann.Internal.Quadrant

end
