module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# Quadrant map: two auxiliary invariants of the KMSW states

* `ulchain`: consecutive edges of the upper-left boundary are head-to-tail chained;
* `lrend`: the last edge of the lower-right boundary ends at the east end of the upper-right
  boundary (the last vertex of `urV`).
-/

@[expose] public section

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

theorem chain_snoc {p : ℕ → ℕ → Prop} {l : List ℕ} {e : ℕ}
    (hch : ∀ i a b, l[i]? = some a → l[i+1]? = some b → p a b)
    (hl : ∀ a, l.getLast? = some a → p a e) :
    ∀ i a b, (l ++ [e])[i]? = some a → (l ++ [e])[i+1]? = some b → p a b := by
  intro i a b ha hb
  by_cases hi : i + 1 < l.length
  · rw [List.getElem?_append_left (by omega)] at ha
    rw [List.getElem?_append_left hi] at hb
    exact hch i a b ha hb
  · rw [List.getElem?_append_right (by omega)] at hb
    have hb' : i + 1 - l.length = 0 := by
      by_contra hne
      simp [hne] at hb
    have hb'' : e = b := by simpa [hb'] using hb
    subst hb''
    have hi2 : i + 1 = l.length := by omega
    rw [List.getElem?_append_left (by omega)] at ha
    apply hl
    rw [List.getLast?_eq_getElem?]
    rw [show l.length - 1 = i by omega]
    exact ha

theorem Inv.ur_first {s : KState} (h : KState.Inv s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    (s.edge e).tail = (s.edge s.active).head := by
  have := h.ur_chain
  rw [hUR] at this
  simp only [KState.urV, hUR, List.map_cons] at this
  cases UR' with
  | nil => simpa using this
  | cons f UR'' =>
    simp only [List.map_cons, List.dropLast_cons_cons] at this
    exact (List.cons.inj this).1

/-- Chain and end invariants of the stages (not part of `KState.Inv`). -/
structure QInv (s : KState) : Prop where
  ulchain : ∀ i a b, s.UL[i]? = some a → s.UL[i+1]? = some b → (s.edge a).head = (s.edge b).tail
  lrend : ∀ e v, s.LR.getLast? = some e → (KState.urV s).getLast? = some v →
    (s.edge e).head = v

theorem QInv.init : QInv KState.init := by
  constructor
  · intro i a b ha hb
    simp [KState.init] at ha hb
  · intro e v he hv
    simp [KState.init, KState.urV, KState.active, KState.edge] at he hv ⊢
    subst he; subst hv; rfl

theorem active_eq {s : KState} {a : ℕ} (h : s.UL.getLast? = some a) : s.active = a := by
  simp [KState.active, h]

theorem QInv.stepEast_cons {s : KState} (h : KState.Inv s) (hq : QInv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : QInv s.stepEast := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  have ed : ∀ f, (s.stepEast.edge f).head = (s.edge f).head ∧ (s.stepEast.edge f).tail = (s.edge f).tail := by
    intro f
    rw [KState.edge_of_E_eq s s.stepEast hE f]
    by_cases h1 : e = f
    · subst h1; split_ifs <;> simp
    · simp [h1]
  have hact : s.stepEast.active = e := by
    apply active_eq; rw [hUL]; simp
  have hurV : KState.urV s = (s.edge s.active).head :: (s.edge e).head ::
      UR'.map (fun e => (s.edge e).head) := by simp [KState.urV, hUR]
  have hurV' : KState.urV s.stepEast = (s.edge e).head :: UR'.map (fun e => (s.edge e).head) := by
    simp only [KState.urV, hact, hUR', (ed _).1]
  refine ⟨?_, ?_⟩
  · intro i a b ha hb
    rw [hUL] at ha hb
    have := chain_snoc (p := fun a b => (s.edge a).head = (s.edge b).tail) hq.ulchain
      (fun a ha => by
        have := active_eq ha
        rw [← this]; exact (Inv.ur_first h hUR).symm) i a b ha hb
    rw [(ed a).1, (ed b).2]; exact this
  · intro e' v he' hv
    rw [hLR] at he'
    rw [hurV'] at hv
    rw [(ed e').1]
    apply hq.lrend e' v he'
    rw [hurV, List.getLast?_cons_cons]
    simpa [hurV'] using hv

theorem QInv.stepEast_nil {s : KState} (h : KState.Inv s) (hq : QInv s) (hUR : s.UR = []) :
    QInv s.stepEast := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s hUR
  have hw := h.wf
  have old : ∀ f, f < s.E.length → (s.stepEast.edge f).head = (s.edge f).head ∧
      (s.stepEast.edge f).tail = (s.edge f).tail := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
    exact ⟨rfl, rfl⟩
  have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hact : s.stepEast.active = s.E.length := by
    apply active_eq; rw [hUL]; simp
  have hlt : ∀ f ∈ s.UL, f < s.E.length := fun f hf =>
    hw.lt f (by simp [hf])
  refine ⟨?_, ?_⟩
  · intro i a b ha hb
    rw [hUL] at ha hb
    have := chain_snoc (p := fun a b => (s.stepEast.edge a).head = (s.stepEast.edge b).tail)
      (l := s.UL) (e := s.E.length)
      (fun i a b ha hb => by
        have h1 := hlt a (List.mem_of_getElem? ha)
        have h2 := hlt b (List.mem_of_getElem? hb)
        rw [(old a h1).1, (old b h2).2]; exact hq.ulchain i a b ha hb)
      (fun a ha => by
        have := active_eq ha
        have h1 := hlt a (List.mem_of_getElem? (by rw [List.getLast?_eq_getElem?] at ha; exact ha))
        rw [(old a h1).1, new]; subst this; rfl) i a b ha hb
    exact this
  · intro e' v he' hv
    rw [hLR] at he'
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at he'
    have he2 : s.E.length = e' := by simpa using he'
    subst he2
    simp only [KState.urV, hact, hUR', new, List.map_nil, List.getLast?_singleton,
      Option.some.injEq] at hv
    rw [new]; exact hv

theorem getLast?_cons_of_ne_nil {a : ℕ} {l : List ℕ} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => rw [List.getLast?_cons_cons]

theorem QInv.stepFace {s : KState} (h : KState.Inv s) (hq : QInv s) (x y : ℕ) :
    QInv (s.stepFace x y) := by
  have hw := h.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have old : ∀ f, f < s.E.length → ((s.stepFace x y).edge f) = s.edge f :=
    fun f hf => KState.face_old s x y hf
  have hlt : ∀ f ∈ s.UL, f < s.E.length := fun f hf => hw.lt f (by simp [hf])
  have hltR : ∀ f ∈ s.UR, f < s.E.length := fun f hf => hw.lt f (by simp [hf])
  have hUL : (s.stepFace x y).UL = s.UL.take (KState.fj s x) ++ [s.E.length + KState.fm s x] :=
    KState.stepFace_UL s x y
  have hlam := KState.face_lam s x y
  have hact : (s.stepFace x y).active = s.E.length + KState.fm s x := by
    apply active_eq; rw [hUL]; simp
  have hj : KState.fj s x < s.UL.length := KState.faceJ_lt x hk
  refine ⟨?_, ?_⟩
  · intro i a b ha hb
    rw [hUL] at ha hb
    have := chain_snoc (p := fun a b => ((s.stepFace x y).edge a).head = ((s.stepFace x y).edge b).tail)
      (l := s.UL.take (KState.fj s x)) (e := s.E.length + KState.fm s x)
      (fun i a b ha hb => by
        rw [List.getElem?_take] at ha hb
        have ha' : s.UL[i]? = some a := by
          by_cases hi : i < KState.fj s x
          · simpa [hi] using ha
          · simp [hi] at ha
        have hb' : s.UL[i+1]? = some b := by
          by_cases hi : i + 1 < KState.fj s x
          · simpa [hi] using hb
          · simp [hi] at hb
        rw [old a (hlt a (List.mem_of_getElem? ha')), old b (hlt b (List.mem_of_getElem? hb')) ]
        exact hq.ulchain i a b ha' hb')
      (fun a ha => by
        rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hj.le] at ha
        have hj1 : 1 ≤ KState.fj s x := by
          by_contra hc
          have : KState.fj s x = 0 := by omega
          simp [this] at ha
        rw [List.getElem?_take_of_lt (by omega)] at ha
        have hb' : s.UL[KState.fj s x]? = some s.UL[KState.fj s x] := List.getElem?_eq_getElem hj
        have hfu : KState.fu s x = (s.edge s.UL[KState.fj s x]).tail := by
          unfold KState.fu
          rw [List.drop_eq_getElem_cons hj]
          rfl
        have hm : KState.fm s x = 0 := by
          by_contra hc
          have := KState.faceM_pos (k := s.UL.length) (x := x) (by unfold KState.fm at hc; omega)
          have h2 : KState.fj s x = 0 := this
          omega
        have hch := hq.ulchain (KState.fj s x - 1) a _ ha (by rw [Nat.sub_add_cancel hj1]; exact hb')
        rw [old a (hlt a (List.mem_of_getElem? ha)), hlam]
        simp only [KState.faceLam, hm, lt_irrefl, ite_false]
        rw [hfu]
        exact hch) i a b ha hb
    exact this
  · intro e' v he' hv
    rw [KState.stepFace_LR] at he'
    have he1 : e' < s.E.length := hw.lt e' (by
      have := List.mem_of_getElem? (by rw [List.getLast?_eq_getElem?] at he'; exact he')
      simp [this])
    rw [old e' he1]
    apply hq.lrend e' v he'
    have hhead : ((s.stepFace x y).edge (s.stepFace x y).active).head =
        if 0 < y then s.nv + KState.fm s x else KState.ft s := by
      rw [hact, hlam]; rfl
    have hmR : ∀ i, i < y → ((s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i)).head =
        if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s := by
      intro i hi; rw [KState.face_mR s x y hi]
    have hB : s.UR.map (fun e => ((s.stepFace x y).edge e).head) =
        s.UR.map (fun e => (s.edge e).head) := by
      apply List.map_congr_left
      intro f hf; rw [old f (hltR f hf)]
    have hA : ((List.range y).map (fun i => s.E.length + KState.fm s x + 1 + i)).map
        (fun e => ((s.stepFace x y).edge e).head) =
        (List.range y).map (fun i => if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi; exact hmR i (List.mem_range.mp hi)
    have hurV' : KState.urV (s.stepFace x y) =
        (if 0 < y then s.nv + KState.fm s x else KState.ft s) ::
          ((List.range y).map (fun i => if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s) ++
            s.UR.map (fun e => (s.edge e).head)) := by
      simp only [KState.urV, KState.stepFace_UR, List.map_append, hhead, hA, hB]
    rw [hurV'] at hv
    have hft : KState.ft s = (s.edge s.active).head := rfl
    cases hUR : s.UR with
    | nil =>
      rw [hUR] at hv
      have hu : KState.urV s = [KState.ft s] := by simp [KState.urV, hUR, hft]
      rw [hu]
      cases y with
      | zero => simpa using hv
      | succ y' =>
        rw [List.range_succ] at hv
        simpa [List.getLast?_cons] using hv
    | cons e0 UR0 =>
      rw [hUR] at hv
      have hu : KState.urV s = KState.ft s :: (e0 :: UR0).map (fun e => (s.edge e).head) := by
        simp [KState.urV, hUR, hft]
      rw [hu]
      have hne : (e0 :: UR0).map (fun e => (s.edge e).head) ≠ [] := by simp
      rw [getLast?_cons_of_ne_nil hne]
      rw [getLast?_cons_of_ne_nil (by simp)] at hv
      rw [List.getLast?_append_of_ne_nil _ hne] at hv
      exact hv

theorem QInv.step {s : KState} (h : KState.Inv s) (hq : QInv s) (t : Step) : QInv (s.step t) := by
  cases t with
  | east =>
    show QInv s.stepEast
    cases hUR : s.UR with
    | nil => exact QInv.stepEast_nil h hq hUR
    | cons e UR' => exact QInv.stepEast_cons h hq hUR
  | face x y => exact QInv.stepFace h hq x y

theorem qinv_stageN (ζ : ℕ → Step) (k : ℕ) : QInv (stageN ζ k) := by
  induction k with
  | zero => exact QInv.init
  | succ k ih => exact QInv.step (inv_stageN ζ k) ih (ζ k)

end BipolarBusemann.Internal.Quadrant

end
