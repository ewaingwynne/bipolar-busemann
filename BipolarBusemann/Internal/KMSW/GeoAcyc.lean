module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoFace
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.KMSW.NoDefault

/-!
# KMSW procedure: acyclicity of the present-edge graph of every stage (invariant I6)

`PR s` is the relation "there is a present edge from the vertex id `a` to the vertex id `b`".  Along runs of
the procedure `PR s` has no directed cycle: each step adds exactly one present edge `(a, b)` and `b` has no
outgoing present edge, with `b ≠ a`.  Packet K3.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- The directed graph of present edges on the vertex ids of a state. -/
def PR (s : KState) (a b : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = a ∧ (s.edge e).head = b

/-- No directed cycle of present edges. -/
def Acyc (s : KState) : Prop := ∀ v, ¬ Relation.TransGen (PR s) v v

theorem acyc_insert {R R' : ℕ → ℕ → Prop} {a b : ℕ} (hR : ∀ v, ¬ Relation.TransGen R v v)
    (hiff : ∀ x y, R' x y ↔ R x y ∨ (x = a ∧ y = b)) (hba : ¬ Relation.ReflTransGen R b a) :
    ∀ v, ¬ Relation.TransGen R' v v := by
  have key : ∀ x y, Relation.TransGen R' x y →
      Relation.TransGen R x y ∨ (Relation.ReflTransGen R x a ∧ Relation.ReflTransGen R b y) := by
    intro x y h
    induction h with
    | single h =>
      rcases (hiff _ _).mp h with h | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single h)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ h ih =>
      rcases ih with ih | ⟨ih1, ih2⟩
      · rcases (hiff _ _).mp h with h | ⟨rfl, rfl⟩
        · exact Or.inl (ih.tail h)
        · exact Or.inr ⟨ih.to_reflTransGen, Relation.ReflTransGen.refl⟩
      · rcases (hiff _ _).mp h with h | ⟨rfl, rfl⟩
        · exact Or.inr ⟨ih1, ih2.tail h⟩
        · exact absurd ih2 hba
  intro v hv
  rcases key v v hv with h | ⟨h1, h2⟩
  · exact hR v h
  · exact hba (h2.trans h1)

/-- A vertex with no outgoing edge can only reach itself. -/
theorem rtg_of_no_out {R : ℕ → ℕ → Prop} {b a : ℕ} (h : ∀ c, ¬ R b c) (hr : Relation.ReflTransGen R b a) :
    b = a := by
  rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, _⟩
  · exact h'
  · exact absurd hc (h c)

theorem FW.transGen {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) (hne : l ≠ []) :
    Relation.TransGen (PR s) a b := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons e l ih =>
    rw [FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hpr : PR s a (s.edge e).head :=
      ⟨e, (hl e (by simp)).1, (hl e (by simp)).2, h1, rfl⟩
    by_cases hl' : l = []
    · subst hl'; rw [FW_nil_iff] at h2; rw [← h2]; exact Relation.TransGen.single hpr
    · exact Relation.TransGen.head hpr (ih h2 (fun f hf => hl f (by simp [hf])) hl')

theorem Acyc.init : Acyc KState.init := by
  intro v hv
  have key : ∀ x y, Relation.TransGen (PR KState.init) x y → x = 0 ∧ y = 1 := by
    intro x y h
    induction h with
    | single h =>
      obtain ⟨e, he, _, h1, h2⟩ := h
      simp [KState.init, edge_def] at he h1 h2
      subst he; simp [KState.init, edge_def] at h1 h2; exact ⟨h1.symm, h2.symm⟩
    | tail _ h ih =>
      obtain ⟨e, he, _, h1, h2⟩ := h
      simp [KState.init, edge_def] at he h1 h2
      subst he; simp [KState.init, edge_def] at h1 h2
      omega
  have := key v v hv
  omega

theorem face_drop_fw {s : KState} (hi : Inv s) (hg : Geo s) (x : ℕ) :
    s.FW (fu s x) (s.UL.drop (fj s x)) (ft s) ∧ s.UL.drop (fj s x) ≠ [] := by
  have hw := hi.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  have htold : ft s = t1 := FW.head_active hw.ne h1
  obtain ⟨c0, rest, hdrop⟩ : ∃ c0 rest, s.UL.drop (fj s x) = c0 :: rest :=
    ⟨s.UL[fj s x], s.UL.drop (fj s x + 1), List.drop_eq_getElem_cons hjk⟩
  have hfu : fu s x = (s.edge c0).tail := by
    unfold fu; rw [hdrop]; rfl
  have h1' := h1
  rw [← List.take_append_drop (fj s x) s.UL, FW_append_iff, hdrop] at h1'
  obtain ⟨cc, hcc1, hcc2⟩ := h1'
  rw [FW_cons_iff] at hcc2
  refine ⟨?_, by rw [hdrop]; simp⟩
  rw [hdrop, htold, FW_cons_iff, hfu]
  exact ⟨rfl, hcc2.2⟩

theorem Acyc.stepEast_cons {s : KState} (hi : Inv s) (hg : Geo s) (ha : Acyc s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : Acyc s.stepEast := by
  have hw := hi.wf
  obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
  have helt : e < s.E.length := hw.lt e (by simp [hUR])
  have hemiss : (s.edge e).missing = true := hw.ur e (by simp [hUR])
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  rw [hUR, FW_cons_iff] at h2
  have hnd := hi.ur_nodup
  have hurV : urV s = (s.edge s.active).head :: (s.edge e).head ::
      UR'.map (fun e => (s.edge e).head) := by simp [urV, hUR]
  rw [hurV] at hnd
  have htold : (s.edge s.active).head = t1 := FW.head_active hw.ne h1
  have hne : (s.edge s.active).head ≠ (s.edge e).head := by
    intro h; exact (List.nodup_cons.mp hnd).1 (by simp [h])
  have hheadmem : (s.edge e).head ∈ urV s := Inv.head_mem_urV (by simp [hUR])
  refine acyc_insert (R := PR s) (a := (s.edge e).tail) (b := (s.edge e).head) ha ?_ ?_
  · intro x y
    constructor
    · rintro ⟨f, hf, hfm, hft, hfh⟩
      rw [hlen] at hf
      rw [(hth f).1] at hft; rw [(hth f).2] at hfh
      by_cases hfe : f = e
      · subst hfe; exact Or.inr ⟨hft.symm, hfh.symm⟩
      · left; exact ⟨f, hf, by rw [← hmiss f hfe]; exact hfm, hft, hfh⟩
    · rintro (⟨f, hf, hfm, hft, hfh⟩ | ⟨rfl, rfl⟩)
      · by_cases hfe : f = e
        · subst hfe; rw [hemiss] at hfm; simp at hfm
        · exact ⟨f, by rw [hlen]; exact hf, by rw [hmiss f hfe]; exact hfm, by rw [(hth f).1]; exact hft,
            by rw [(hth f).2]; exact hfh⟩
      · exact ⟨e, by rw [hlen]; exact helt, hem, (hth e).1, (hth e).2⟩
  · intro hr
    have hno : ∀ c, ¬ PR s (s.edge e).head c := by
      rintro c ⟨f, hf, hfm, hft, _⟩
      exact hi.snk_pres f hf hfm (hft ▸ hheadmem)
    have := rtg_of_no_out hno hr
    have htail : (s.edge e).tail = (s.edge s.active).head := by rw [htold]; exact h2.1
    exact hne (htail ▸ this.symm)

theorem Acyc.stepEast_nil {s : KState} (hi : Inv s) (ha : Acyc s) (hUR : s.UR = []) :
    Acyc s.stepEast := by
  have hw := hi.wf
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
  have hold : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    simp [edge_def, hE, List.getElem?_append_left hf]
  have hnew : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    simp [edge_def, hE]
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
  have htold : (s.edge s.active).head < s.nv :=
    (hw.edge_lt (hw.lt s.active (by simp [hw.active_mem]))).2
  refine acyc_insert (R := PR s) (a := (s.edge s.active).head) (b := s.nv) ha ?_ ?_
  · intro x y
    constructor
    · rintro ⟨f, hf, hfm, hft, hfh⟩
      rw [hlen] at hf
      by_cases hfl : f < s.E.length
      · rw [hold f hfl] at hfm hft hfh
        exact Or.inl ⟨f, hfl, hfm, hft, hfh⟩
      · have : f = s.E.length := by omega
        subst this; rw [hnew] at hft hfh
        exact Or.inr ⟨hft.symm, hfh.symm⟩
    · rintro (⟨f, hf, hfm, hft, hfh⟩ | ⟨rfl, rfl⟩)
      · exact ⟨f, by omega, by rw [hold f hf]; exact hfm, by rw [hold f hf]; exact hft,
          by rw [hold f hf]; exact hfh⟩
      · exact ⟨s.E.length, by omega, by rw [hnew], by rw [hnew], by rw [hnew]⟩
  · intro hr
    have hno : ∀ c, ¬ PR s s.nv c := by
      rintro c ⟨f, hf, _, hft, _⟩
      have := (hw.edge_lt hf).1
      omega
    have := rtg_of_no_out hno hr
    omega

theorem Acyc.stepFace {s : KState} (hi : Inv s) (hg : Geo s) (ha : Acyc s) (x y : ℕ) :
    Acyc (s.stepFace x y) := by
  have hw := hi.wf
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f :=
    fun f hf => face_old s x y hf
  have hnR := fun i (hi : i < fm s x) => face_nR s x y hi
  have hlam := face_lam s x y
  have hmR := fun i (hi : i < y) => face_mR s x y hi
  have hlen := face_len s x y
  have hlamE : (s.stepFace x y).edge (s.E.length + fm s x) =
      ⟨if 0 < fm s x then s.nv else fu s x, if 0 < y then s.nv + fm s x else ft s, false⟩ := by
    rw [hlam]; rfl
  have htold : ft s < s.nv := (hw.edge_lt (hw.lt s.active (by simp [hw.active_mem]))).2
  have hu_lt : fu s x < s.nv := by
    obtain ⟨c, hc, hclt, hcu⟩ := Inv.stepFace_uOld hi x
    rw [hcu]; exact (hw.vlt _ (List.getElem_mem _)).1
  have htoldmem : ft s ∈ urV s := by simp [urV, ft]
  have hno_nv : ∀ v, s.nv ≤ v → ∀ c, ¬ PR s v c := by
    rintro v hv c ⟨f, hf, _, hft, _⟩
    have := (hw.edge_lt hf).1
    omega
  have hno_told : ∀ c, ¬ PR s (ft s) c := by
    rintro c ⟨f, hf, hfm, hft, _⟩
    exact hi.snk_pres f hf hfm (hft ▸ htoldmem)
  obtain ⟨hdfw, hdne⟩ := face_drop_fw hi hg x
  refine acyc_insert (R := PR s) (a := if 0 < fm s x then s.nv else fu s x)
    (b := if 0 < y then s.nv + fm s x else ft s) ha ?_ ?_
  · intro p q
    constructor
    · rintro ⟨f, hf, hfm, hft, hfh⟩
      rw [hlen] at hf
      by_cases hfo : f < s.E.length
      · rw [hold f hfo] at hfm hft hfh
        exact Or.inl ⟨f, hfo, hfm, hft, hfh⟩
      · by_cases hf2 : f < s.E.length + fm s x
        · have := hnR (f - s.E.length) (by omega)
          rw [show s.E.length + (f - s.E.length) = f by omega] at this
          rw [this] at hfm; simp at hfm
        · by_cases hf3 : f = s.E.length + fm s x
          · subst hf3; rw [hlamE] at hft hfh
            exact Or.inr ⟨hft.symm, hfh.symm⟩
          · have := hmR (f - (s.E.length + fm s x + 1)) (by omega)
            rw [show s.E.length + fm s x + 1 + (f - (s.E.length + fm s x + 1)) = f by omega] at this
            rw [this] at hfm; simp at hfm
    · rintro (⟨f, hf, hfm, hft, hfh⟩ | ⟨rfl, rfl⟩)
      · exact ⟨f, by omega, by rw [hold f hf]; exact hfm, by rw [hold f hf]; exact hft,
          by rw [hold f hf]; exact hfh⟩
      · exact ⟨s.E.length + fm s x, by omega, by rw [hlamE], by rw [hlamE], by rw [hlamE]⟩
  · intro hr
    by_cases hy : 0 < y
    · simp only [hy, ite_true] at hr
      have := rtg_of_no_out (hno_nv _ (by omega)) hr
      by_cases hm : 0 < fm s x <;> simp [hm] at this <;> omega
    · simp only [hy, ite_false] at hr
      have := rtg_of_no_out hno_told hr
      by_cases hm : 0 < fm s x
      · simp [hm] at this; omega
      · simp only [hm, ite_false] at this
        have hpath := FW.transGen hdfw
          (fun e he => ⟨hw.ul_lt e (List.mem_of_mem_drop he), hw.ul e (List.mem_of_mem_drop he)⟩) hdne
        rw [← this] at hpath
        exact ha _ hpath

theorem Acyc.step {s : KState} (hi : Inv s) (hg : Geo s) (ha : Acyc s) (t : Step) : Acyc (s.step t) := by
  cases t with
  | east =>
    show Acyc s.stepEast
    cases hUR : s.UR with
    | nil => exact Acyc.stepEast_nil hi ha hUR
    | cons e UR' => exact Acyc.stepEast_cons hi hg ha hUR
  | face x y => exact Acyc.stepFace hi hg ha x y

theorem acyc_runSteps (w : List Step) : Acyc (runSteps w) := by
  induction w using List.reverseRecOn with
  | nil => exact Acyc.init
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    exact Acyc.step (inv_runSteps w) (geo_runSteps w) ih t

end KState

end BipolarBusemann

end
