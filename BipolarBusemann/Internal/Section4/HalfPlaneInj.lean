module

public import Mathlib
public import BipolarBusemann.Internal.Section4.HalfPlaneEmbEast
public import BipolarBusemann.Internal.Section4.HalfPlaneEmbFace

/-!
# Half-plane dictionary: injectivity of the vertex map of the stage embedding (packet BH1)

For the stage `s` of a start `n` and the stage `S` of an earlier start `a < n` run for the same steps
(`KState.Emb s S π ψ`), the vertex map `ψ` is injective on the vertices of `s`.  This is proved by
induction along the run with the invariant `EmbV`: besides injectivity, no vertex of `s` is sent
to the tail of an edge of the part of `UL` of `S` that lies west of the image of `UL s`, nor to the
head of an edge of the part of `UR` of `S` that lies beyond the image of `UR s`.
-/

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- In a forward path of present edges, every edge is reached from the start. -/
theorem fw_reach {s : KState} {a b : ℕ} {l : List ℕ} (h : s.FW a l b)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) :
    ∀ e ∈ l, Relation.ReflTransGen (PR s) a (s.edge e).tail := by
  induction l generalizing a with
  | nil => intro e he; simp at he
  | cons e0 l ih =>
    rw [FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hpr : PR s a (s.edge e0).head := ⟨e0, (hl e0 (by simp)).1, (hl e0 (by simp)).2, h1, rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [h1]
    · exact Relation.ReflTransGen.head hpr
        (ih h2 (fun f hf => hl f (by simp [hf])) e he)

/-- The tails of a forward path of present edges in an acyclic state are pairwise distinct. -/
theorem fw_tails_nodup {s : KState} (hac : Acyc s) {a b : ℕ} {l : List ℕ} (h : s.FW a l b)
    (hl : ∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) :
    (l.map fun e => (s.edge e).tail).Nodup := by
  induction l generalizing a with
  | nil => simp
  | cons e0 l ih =>
    rw [FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hl' : ∀ f ∈ l, f < s.E.length ∧ (s.edge f).missing = false :=
      fun f hf => hl f (by simp [hf])
    have hpr : PR s a (s.edge e0).head := ⟨e0, (hl e0 (by simp)).1, (hl e0 (by simp)).2, h1, rfl⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h2 hl'⟩
    intro hmem
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hmem
    have hr := fw_reach h2 hl' f hf
    rw [hfe, h1] at hr
    exact hac a (Relation.TransGen.head' hpr hr)

/-- The tails of the edges of `UL` of a reachable state are pairwise distinct. -/
theorem Good.UL_tails_nodup {S : KState} (hS : Good S) :
    (S.UL.map fun e => (S.edge e).tail).Nodup := by
  obtain ⟨a0, t1, t2, b, h1, -, -, -⟩ := hS.geo.ex
  refine fw_tails_nodup hS.acyc h1 fun e he => ⟨hS.inv.wf.ul_lt e he, ?_⟩
  simpa using hS.inv.wf.ul e he

theorem Good.tail_ne_head {S : KState} (hS : Good S) {e : ℕ} (he : e < S.E.length)
    (hm : (S.edge e).missing = false) : (S.edge e).tail ≠ (S.edge e).head := fun h =>
  hS.acyc _ (Relation.TransGen.single ⟨e, he, hm, rfl, h.symm⟩)

theorem urV_mem_head {S : KState} {e : ℕ} (he : e ∈ S.UR) : (S.edge e).head ∈ urV S := by
  simp only [urV, List.mem_cons, List.mem_map]
  exact Or.inr ⟨e, he, rfl⟩

theorem Good.UR_heads_nodup {S : KState} (hS : Good S) :
    (S.UR.map fun e => (S.edge e).head).Nodup := by
  have := hS.inv.ur_nodup
  simp only [urV, List.nodup_cons] at this
  exact this.2

theorem Good.head_active_notMem {S : KState} (hS : Good S) {e : ℕ} (he : e ∈ S.UR) :
    (S.edge e).head ≠ (S.edge S.active).head := by
  intro h
  have := hS.inv.ur_nodup
  simp only [urV, List.nodup_cons] at this
  exact this.1 (by rw [← h]; exact List.mem_map.mpr ⟨e, he, rfl⟩)

theorem Good.tail_notMem_urV {S : KState} (hS : Good S) {e : ℕ} (he : e < S.E.length)
    (hm : (S.edge e).missing = false) : (S.edge e).tail ∉ urV S :=
  hS.inv.snk_pres e he hm

/-- The invariant of the embedding of a stage `s` into a stage `S` of an earlier start. -/
structure EmbV (s S : KState) (π ψ : ℕ → ℕ) : Prop where
  emb : Emb s S π ψ
  inj : ∀ u v, u < s.nv → v < s.nv → ψ u = ψ v → u = v
  ltv : ∀ v < s.nv, ψ v < S.nv
  q : ∀ Q, S.UR = s.UR.map π ++ Q → ∀ e ∈ Q, ∀ v < s.nv, ψ v ≠ (S.edge e).head
  p : ∀ P, S.UL = P ++ s.UL.map π → ∀ e ∈ P, ∀ v < s.nv, ψ v ≠ (S.edge e).tail
  einj : ∀ e e', e < s.E.length → e' < s.E.length → π e = π e' → e = e'

theorem EmbV.init {T : KState} (hT : Good T) :
    EmbV KState.init T (fun _ => T.active)
      (fun v => if v = 0 then (T.edge T.active).tail else (T.edge T.active).head) := by
  have hw := hT.inv.wf
  have hact : T.active ∈ T.UL := hw.active_mem
  have hlt : T.active < T.E.length := hw.lt _ (by simp [hact])
  have hpres : (T.edge T.active).missing = false := hw.ul _ hact
  have hne := hT.tail_ne_head hlt hpres
  have hvl := hw.edge_lt hlt
  have hnv : KState.init.nv = 2 := rfl
  refine ⟨Emb.init hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv huv
    rw [hnv] at hu hv
    interval_cases u <;> interval_cases v <;> simp_all
  · intro v hv
    rw [hnv] at hv
    interval_cases v <;> simp [hvl.1, hvl.2]
  · intro Q hQ e he v hv
    have hQ' : T.UR = Q := by simpa [KState.init] using hQ
    subst hQ'
    rw [hnv] at hv
    interval_cases v
    · simp only [ite_true]
      intro h
      exact hT.tail_notMem_urV hlt hpres (h ▸ urV_mem_head he)
    · simp only [one_ne_zero, ite_false]
      exact fun h => hT.head_active_notMem he h.symm
  · intro P hP e he v hv
    have hP' : T.UL = P ++ [T.active] := by simpa [KState.init] using hP
    have hnd := hT.UL_tails_nodup
    rw [hP', List.map_append, List.nodup_append] at hnd
    rw [hnv] at hv
    interval_cases v
    · simp only [ite_true]
      intro h
      exact hnd.2.2 _ (List.mem_map.mpr ⟨e, he, rfl⟩) _ (by simp) h.symm
    · simp only [one_ne_zero, ite_false]
      intro h
      have heP : e ∈ T.UL := by rw [hP']; simp [he]
      have hel := hw.ul_lt e heP
      have hmiss := hw.ul e heP
      exact hT.tail_notMem_urV hel hmiss (h ▸ (by simp [urV]))
  · intro e e' he he' _
    simp [KState.init] at he he'
    omega

/-- The lists of the east step of the smaller stage, in case (a). -/
theorem EmbV.stepEast {s S : KState} {π ψ : ℕ → ℕ} (hs : Good s) (hS : Good S)
    (h : EmbV s S π ψ) :
    ∃ π' ψ', EmbV s.stepEast S.stepEast π' ψ' ∧ ∀ e < s.E.length, π' e = π e := by
  have hw := hs.inv.wf
  have hW := hS.inv.wf
  obtain ⟨π', ψ', hE', hold, hψold, hb, hc, hπb, hπc⟩ := Emb.stepEastV hs hS h.emb
  obtain ⟨P, hP⟩ := h.emb.ul
  obtain ⟨Q, hQ⟩ := h.emb.ur
  have hQ0 := hQ
  have hP0 := hP
  have hlt_s : ∀ e ∈ s.UL, e < s.E.length := hw.ul_lt
  have hmapUL : s.UL.map π' = s.UL.map π := map_congr_lt hold hlt_s
  refine ⟨π', ψ', ?_, hold⟩
  cases hUR : s.UR with
  | cons e UR' =>
    rw [hUR] at hQ
    have hSUR : S.UR = π e :: (UR'.map π ++ Q) := by rw [hQ]; simp
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_cons_fields s e UR' hUR
    obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_cons_fields S (π e) _ hSUR
    obtain ⟨hth2, hmiss2, hlen2, hem2⟩ := stepEast_cons_edge hW hSUR
    obtain ⟨hth, hmiss, hlen, hem⟩ := stepEast_cons_edge hw hUR
    have helt : e < s.E.length := hw.lt e (by simp [hUR])
    have hUR_lt : ∀ f ∈ UR', f < s.E.length := fun f hf => hw.lt f (by simp [hUR, hf])
    refine ⟨hE', ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv huv
      rw [hnv] at hu hv
      rw [hψold u hu, hψold v hv] at huv
      exact h.inj u v hu hv huv
    · intro v hv
      rw [hnv] at hv
      rw [hψold v hv, hnv2]
      exact h.ltv v hv
    · intro Q' hQ' e' he' v hv
      rw [hnv] at hv
      rw [hUR2, hUR', map_congr_lt hold hUR_lt] at hQ'
      have hQQ : Q' = Q := List.append_cancel_left hQ'.symm
      subst hQQ
      rw [(hth2 e').2, hψold v hv]
      exact h.q Q' hQ0 e' he' v hv
    · intro P' hP' e' he' v hv
      rw [hnv] at hv
      rw [hUL2, hUL, List.map_append, map_congr_lt hold hlt_s, List.map_singleton, hold e helt] at hP'
      have hPP : P' = P := by
        have h1 : (P ++ s.UL.map π) ++ [π e] = (P' ++ s.UL.map π) ++ [π e] := by
          rw [← hP, hP', List.append_assoc]
        exact (List.append_cancel_right (List.append_cancel_right h1)).symm
      subst hPP
      rw [(hth2 e').1, hψold v hv]
      exact h.p P' hP0 e' he' v hv
    · intro e e' he he' hee
      rw [hlen] at he he'
      rw [hold e he, hold e' he'] at hee
      exact h.einj e e' he he' hee
  | nil =>
    rw [hUR] at hQ
    simp only [List.map_nil, List.nil_append] at hQ
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := stepEast_nil_fields s hUR
    have hnewact : s.stepEast.active = s.E.length := by
      rw [KState.active, hUL]; simp
    have hs' : WfP s.stepEast := (hs.step Step.east).inv.wf
    have hs's : s.stepEast.E = s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩] := hE
    have hold_s : ∀ f < s.E.length, s.stepEast.edge f = s.edge f :=
      fun f hf => edge_of_E_append s s.stepEast _ hs's hf
    have hπn : π' s.E.length = S.stepEast.active := by
      have := hE'.active_eq hs'
      rw [hnewact] at this
      exact this.symm
    have hmapUL' : s.stepEast.UL.map π' = s.UL.map π ++ [S.stepEast.active] := by
      rw [hUL, List.map_append, map_congr_lt hold hlt_s, List.map_singleton, hπn]
    cases hQ' : Q with
    | cons f Q' =>
      rw [hQ'] at hQ
      obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_cons_fields S f Q' hQ
      obtain ⟨hth2, hmiss2, hlen2, hem2⟩ := stepEast_cons_edge hW hQ
      have hfS : f < S.E.length := hW.lt f (by simp [hQ])
      have hψn : ψ' s.nv = (S.edge f).head := hb f Q' hQ hUR
      have hfQ : f ∈ Q := by rw [hQ']; simp
      have hactf : S.stepEast.active = f := by rw [KState.active, hUL2]; simp
      refine ⟨hE', ?_, ?_, ?_, ?_, ?_⟩
      · intro u v hu hv huv
        rw [hnv] at hu hv
        have hu' : u < s.nv + 1 := hu
        by_cases hu0 : u = s.nv
        · by_cases hv0 : v = s.nv
          · rw [hu0, hv0]
          · have hv1 : v < s.nv := by omega
            rw [hu0, hψn, hψold v hv1] at huv
            exact (h.q Q hQ0 f hfQ v hv1 huv.symm).elim
        · have hu1 : u < s.nv := by omega
          by_cases hv0 : v = s.nv
          · rw [hv0, hψn, hψold u hu1] at huv
            exact (h.q Q hQ0 f hfQ u hu1 huv).elim
          · have hv1 : v < s.nv := by omega
            rw [hψold u hu1, hψold v hv1] at huv
            exact h.inj u v hu1 hv1 huv
      · intro v hv
        rw [hnv] at hv
        rw [hnv2]
        by_cases hv0 : v = s.nv
        · rw [hv0, hψn]; exact (hW.edge_lt hfS).2
        · rw [hψold v (by omega)]; exact h.ltv v (by omega)
      · intro Q'' hQ'' e' he' v hv
        rw [hnv] at hv
        rw [hUR2, hUR'] at hQ''
        simp only [List.map_nil, List.nil_append] at hQ''
        subst hQ''
        have he'Q : e' ∈ Q := by rw [hQ']; simp [he']
        rw [(hth2 e').2]
        by_cases hv0 : v = s.nv
        · rw [hv0, hψn]
          have hnd := hS.UR_heads_nodup
          rw [hQ, List.map_cons, List.nodup_cons] at hnd
          exact fun h' => hnd.1 (List.mem_map.mpr ⟨e', he', h'.symm⟩)
        · rw [hψold v (by omega)]
          exact h.q Q hQ0 e' he'Q v (by omega)
      · intro P' hP' e' he' v hv
        rw [hnv] at hv
        rw [hUL2, hmapUL', hactf] at hP'
        have hPP : P' = P := by
          have h1 : (P ++ s.UL.map π) ++ [f] = (P' ++ s.UL.map π) ++ [f] := by
            rw [← hP0, hP', List.append_assoc]
          exact (List.append_cancel_right (List.append_cancel_right h1)).symm
        subst hPP
        rw [(hth2 e').1]
        by_cases hv0 : v = s.nv
        · rw [hv0, hψn]
          have heU : e' ∈ S.UL := by rw [hP0]; simp [he']
          intro h'
          exact hS.tail_notMem_urV (hW.ul_lt e' heU) (by simpa using hW.ul e' heU)
            (h' ▸ urV_mem_head (e := f) (by rw [hQ]; simp))
        · rw [hψold v (by omega)]
          exact h.p P' hP0 e' he' v (by omega)
      · have hlenn : s.stepEast.E.length = s.E.length + 1 := by rw [hs's]; simp
        have hne : ∀ e < s.E.length, π' e ≠ π' s.E.length := by
          intro e he hee
          rw [hold e he, hπb f Q' hQ hUR] at hee
          have := h.emb.head e he
          rw [hee] at this
          exact h.q Q hQ0 f hfQ _ (hw.edge_lt he).2 this.symm
        intro e e' he he' hee
        rw [hlenn] at he he'
        by_cases h1 : e = s.E.length <;> by_cases h2 : e' = s.E.length
        · rw [h1, h2]
        · subst h1; exact absurd hee.symm (hne e' (by omega))
        · subst h2; exact absurd hee (hne e (by omega))
        · rw [hold e (by omega), hold e' (by omega)] at hee
          exact h.einj e e' (by omega) (by omega) hee
    | nil =>
      rw [hQ'] at hQ
      obtain ⟨hE2, hUL2, hUR2, hLR2, hLL2, hnv2, hfa2⟩ := stepEast_nil_fields S hQ
      have hs2 : S.stepEast.E = S.E ++ [⟨(S.edge S.active).head, S.nv, false⟩] := hE2
      have hold2 : ∀ f < S.E.length, S.stepEast.edge f = S.edge f :=
        fun f hf => edge_of_E_append S S.stepEast _ hs2 hf
      have hψn : ψ' s.nv = S.nv := hc hQ
      have hactN : S.stepEast.active = S.E.length := by rw [KState.active, hUL2]; simp
      refine ⟨hE', ?_, ?_, ?_, ?_, ?_⟩
      · intro u v hu hv huv
        rw [hnv] at hu hv
        by_cases hu0 : u = s.nv
        · by_cases hv0 : v = s.nv
          · rw [hu0, hv0]
          · have hv1 : v < s.nv := by omega
            rw [hu0, hψn, hψold v hv1] at huv
            exact absurd huv.symm (Nat.ne_of_lt (h.ltv v hv1))
        · have hu1 : u < s.nv := by omega
          by_cases hv0 : v = s.nv
          · rw [hv0, hψn, hψold u hu1] at huv
            exact absurd huv (Nat.ne_of_lt (h.ltv u hu1))
          · have hv1 : v < s.nv := by omega
            rw [hψold u hu1, hψold v hv1] at huv
            exact h.inj u v hu1 hv1 huv
      · intro v hv
        rw [hnv] at hv
        rw [hnv2]
        by_cases hv0 : v = s.nv
        · rw [hv0, hψn]; omega
        · rw [hψold v (by omega)]; have := h.ltv v (by omega); omega
      · intro Q'' hQ'' e' he'
        rw [hUR2, hUR'] at hQ''
        simp only [List.map_nil, List.nil_append] at hQ''
        subst hQ''
        simp at he'
      · intro P' hP' e' he' v hv
        rw [hnv] at hv
        rw [hUL2, hmapUL', hactN] at hP'
        have hPP : P' = P := by
          have h1 : (P ++ s.UL.map π) ++ [S.E.length] = (P' ++ s.UL.map π) ++ [S.E.length] := by
            rw [← hP0, hP', List.append_assoc]
          exact (List.append_cancel_right (List.append_cancel_right h1)).symm
        subst hPP
        have heU : e' ∈ S.UL := by rw [hP0]; simp [he']
        have hel := hW.ul_lt e' heU
        rw [hold2 e' hel]
        by_cases hv0 : v = s.nv
        · rw [hv0, hψn]
          have := (hW.edge_lt hel).1
          omega
        · rw [hψold v (by omega)]
          exact h.p P' hP0 e' he' v (by omega)
      · have hlenn : s.stepEast.E.length = s.E.length + 1 := by rw [hs's]; simp
        have hne : ∀ e < s.E.length, π' e ≠ π' s.E.length := by
          intro e he hee
          rw [hold e he, hπc hQ] at hee
          have := h.emb.lt e he
          omega
        intro e e' he he' hee
        rw [hlenn] at he he'
        by_cases h1 : e = s.E.length <;> by_cases h2 : e' = s.E.length
        · rw [h1, h2]
        · subst h1; exact absurd hee.symm (hne e' (by omega))
        · subst h2; exact absurd hee (hne e (by omega))
        · rw [hold e (by omega), hold e' (by omega)] at hee
          exact h.einj e e' (by omega) (by omega) hee

end KState

end BipolarBusemann

end
