module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm17Stage
public import BipolarBusemann.Internal.Quadrant.StructureBeadReach
public import BipolarBusemann.Internal.Quadrant.StructureBead
public import BipolarBusemann.Internal.Quadrant.StructureCutProp
public import BipolarBusemann.Internal.Quadrant.StructureMap
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# `thm_1_7_iv`: distances in the single-face bead of the quadrant map (packet B10b, S17.5)

For a quadrant walk `ζ` in the cylinder of `u_{a,b}` with `B_{a+b}` (the single-face bead `(a, b)`, `a, b ≥ 1`), in the
quiver `HalfPlane ζ` of the quadrant map, with the cut vertex `z = λ̂_{a+b}^- = b`:

* `T17St.dist_one`: every directed path `1 → z` has length `b - 1` (the interior right-boundary vertices have a single
  out-edge, `t17Ends_out`, and no path leaves `z` and returns, by acyclicity), so `XDP(1, z) = b - 1`;
* `T17St.ldp_zero`, `T17St.sdp_zero`: the left boundary path `0 → b+1 → ⋯ → z` of length `a` gives
  `LDP(0, z) ≥ a` and `SDP(0, z) ≤ a`.

Every distance statement names the carrier `V := HalfPlane ζ` (ERRATA R6).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

theorem t17_old_edge {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {m : ℕ}
    (hUR : (stageN ζ m).UR = []) (hz : ζ m = Step.east) (hB : ζ ∈ quadB (m + 1)) {e u : ℕ}
    (he : IsActiveEdge ζ e) (hu : edgeEnd ζ e false = some u) (huN : u < (stageN ζ m).nv)
    (huc : u ≠ endId ζ (m + 1) false) :
    e < (stageN ζ m).E.length ∧ ((stageN ζ m).edge e).tail = u ∧
      edgeEnd ζ e true = some ((stageN ζ m).edge e).head := by
  obtain ⟨k0, hk0, -⟩ := (isActiveEdge_iff ζ e).mp he
  obtain ⟨k, hk1, hk2⟩ : ∃ k, k0 ≤ k ∧ m + 1 ≤ k := ⟨max k0 (m + 1), le_max_left _ _, le_max_right _ _⟩
  have hek : e < (stageN ζ k).E.length := lt_of_lt_of_le hk0 (KState.stageN_E_mono ζ hk1)
  by_cases hem : e < (stageN ζ m).E.length
  · obtain ⟨-, h2, h3, -⟩ := stageN_edge_old ζ (show m ≤ k by omega) hem
    refine ⟨hem, ?_, ?_⟩
    · have := edgeEnd_tail_eq ζ hek
      rw [hu, h2] at this
      exact (Option.some.inj this).symm
    · rw [edgeEnd_head_eq ζ hek, h3]
  · exfalso
    have := (cutInv_all hL hUR hz hB hk2).e1 e (by omega) hek
    rw [edgeEnd_tail_eq ζ hek, Option.some.injEq] at hu
    rw [endId_succ_east_nil hUR hz] at huc
    rcases this with h1 | h1
    · exact huc (by rw [← hu]; exact h1)
    · omega

theorem t17Ends_path {a b e : ℕ} (he : e < b) : (t17Ends a b)[e]? = some (e, e + 1) := by
  simp [t17Ends, List.getElem?_append, he]

def t17lch (a b k : ℕ) : ℕ := if k = 0 then 0 else if k = a then b else b + k

theorem t17Ends_left {a b k : ℕ} (hk : k < a) :
    (t17Ends a b)[b + k]? = some (t17lch a b k, t17lch a b (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · by_cases h1 : a = 1
    · simp [t17Ends, t17lch, h1]
    · have : ¬ (1 = a) := fun h => h1 h.symm
      simp [t17Ends, t17lch, h1, this]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp [t17Ends, List.getElem?_append, t17lch]
    refine ⟨i, List.getElem?_range (by omega), ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- the stage edge `e`, read off from the `t17Ends` list. -/
theorem t17_edge_ends {a b m : ℕ} {ζ : ℕ → Step}
    (hends : (stageN ζ m).E.map (fun r => (r.tail, r.head)) = t17Ends a b) {e : ℕ} {p : ℕ × ℕ}
    (h : (t17Ends a b)[e]? = some p) :
    e < (stageN ζ m).E.length ∧ ((stageN ζ m).edge e).tail = p.1 ∧ ((stageN ζ m).edge e).head = p.2 := by
  rw [← hends] at h
  rw [List.getElem?_map] at h
  have hlt : e < (stageN ζ m).E.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  rw [List.getElem?_eq_getElem hlt] at h
  simp only [Option.map_some, Option.some.injEq] at h
  refine ⟨hlt, ?_, ?_⟩
  · simp [KState.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ← h]
  · simp [KState.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ← h]

/-- Out-edges of the interior right-boundary vertices. -/
theorem t17Ends_out {a b e v : ℕ} {p : ℕ × ℕ} (ha : 1 ≤ a) (hv1 : 1 ≤ v) (hv2 : v + 1 ≤ b)
    (h : (t17Ends a b)[e]? = some p) (hp : p.1 = v) : p.2 = v + 1 := by
  have hlen : e < (t17Ends a b).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  by_cases heb : e < b
  · rw [t17Ends_path heb] at h
    have := Option.some.inj h
    subst this
    simp only at hp ⊢
    omega
  · exfalso
    have hl : (t17Ends a b).length = a + b := by
      simp [t17Ends]
      omega
    obtain ⟨k, rfl⟩ : ∃ k, e = b + k := ⟨e - b, by omega⟩
    have hk : k < a := by omega
    rw [t17Ends_left hk] at h
    have := Option.some.inj h
    subst this
    simp only [t17lch] at hp
    split_ifs at hp <;> omega

section Struct

variable {a b m : ℕ} {ζ : ℕ → Step}

/-- Standing hypotheses on the stage of the single-face bead. -/
structure T17St (a b m : ℕ) (ζ : ℕ → Step) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  hm : m + 1 = a + b
  hL : ∀ j, 0 ≤ (ZwalkN ζ j).1
  hA : ζ ∈ quadA (m + 1)
  hB : ζ ∈ quadB (m + 1)
  hnv : (stageN ζ m).nv = a + b
  hends : (stageN ζ m).E.map (fun r => (r.tail, r.head)) = t17Ends a b
  hUL : (stageN ζ m).UL = (List.range a).map (b + ·)

theorem T17St.hz (h : T17St a b m ζ) : ζ m = Step.east := (lemma_3_8_second h.hL h.hA).1
theorem T17St.hUR (h : T17St a b m ζ) : (stageN ζ m).UR = [] := (lemma_3_8_second h.hL h.hA).2.1

theorem T17St.active (h : T17St a b m ζ) : (stageN ζ m).active = b + (a - 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := h.ha; omega⟩
  simp [KState.active, h.hUL, List.range_succ, List.getLast?_append]

theorem T17St.zid (h : T17St a b m ζ) : endId ζ (m + 1) false = b := by
  rw [endId_succ_east_nil h.hUR h.hz, h.active]
  have := t17_edge_ends h.hends (e := b + (a - 1)) (p := (t17lch a b (a - 1), t17lch a b (a - 1 + 1)))
    (t17Ends_left (by have := h.ha; omega))
  rw [this.2.2]
  simp only [t17lch]
  have := h.ha
  have h2 : a - 1 + 1 = a := by omega
  simp [h2]
  omega


theorem T17St.hom (h : T17St a b m ζ) {e : ℕ} {p : ℕ × ℕ} (hp : (t17Ends a b)[e]? = some p) :
    Nonempty (hpOf ζ p.1 ⟶ hpOf ζ p.2) := by
  obtain ⟨he, h1, h2⟩ := t17_edge_ends h.hends hp
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second h.hL h.hA
  refine ⟨⟨e, (hpres e he).2, ?_, ?_⟩⟩
  · rw [edgeEnd_tail_eq ζ he, h1]; rfl
  · rw [edgeEnd_head_eq ζ he, h2]; rfl

theorem T17St.path_right (h : T17St a b m ζ) : ∀ k, k + 1 ≤ b →
    ∃ r : Quiver.Path (hpOf ζ 1) (hpOf ζ (1 + k)), r.length = k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Quiver.Path.nil, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨e⟩ := h.hom (e := 1 + k) (p := (1 + k, 1 + k + 1)) (t17Ends_path (a := a) (by omega))
    exact ⟨r.cons e, by simp [hr]⟩

theorem T17St.path_left (h : T17St a b m ζ) : ∀ k, k ≤ a →
    ∃ r : Quiver.Path (hpOf ζ 0) (hpOf ζ (t17lch a b k)), r.length = k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Quiver.Path.nil, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨e⟩ := h.hom (e := b + k) (p := (t17lch a b k, t17lch a b (k + 1))) (t17Ends_left (by omega))
    exact ⟨r.cons e, by simp [hr]⟩

theorem t17_no_cycle {ζ : ℕ → Step} {x y c' c : HalfPlane ζ} (hxy : x = y) (p2 : Quiver.Path x c')
    (e : c' ⟶ c) (r : Quiver.Path c y) : False := by
  subst hxy
  have := path_length_zero_of_closed ((p2.cons e).comp r)
  simp [Quiver.Path.length_comp] at this

theorem T17St.hreach (h : T17St a b m ζ) {v : ℕ} (hv : v < a + b) :
    Quiver.Reachable (hpOf ζ v) (hpOf ζ b) := by
  have := ((bead_vertex_iff h.hL h.hA h.hB v).2 ·) 
  have h2 := (bead_vertex_iff h.hL h.hA h.hB v).1 (by rw [h.hnv]; exact hv)
  rw [h.zid] at h2
  exact h2.2

theorem T17St.ends_get (h : T17St a b m ζ) {e : ℕ} (he : e < (stageN ζ m).E.length) :
    (t17Ends a b)[e]? = some (((stageN ζ m).edge e).tail, ((stageN ζ m).edge e).head) := by
  rw [← h.hends, List.getElem?_map, List.getElem?_eq_getElem he]
  simp [KState.edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]

theorem T17St.pathP (h : T17St a b m ζ) : ∀ (c : HalfPlane ζ) (p : Quiver.Path (hpOf ζ 1) c),
    (1 ≤ hpNat c ∧ hpNat c ≤ b ∧ p.length + 1 = hpNat c) ∨ (b < hpNat c ∧ hpOf ζ b ∈ p.vertices) := by
  intro c p
  induction p with
  | nil => exact Or.inl ⟨le_rfl, h.hb, rfl⟩
  | @cons c' c p' e ih =>
    obtain ⟨hact, hu, hw⟩ := e.2
    have hc0 : hpNat c ≠ 0 := by
      intro h0
      exact source_no_in ζ hact ((hw : edgeEnd ζ e.1 true = some (hpNat c)).trans (congrArg some h0))
    have hmem : ∀ x : HalfPlane ζ, x ∈ p'.vertices → x ∈ (p'.cons e).vertices := by
      intro x hx
      rw [Quiver.Path.mem_vertices_cons]
      exact Or.inl hx
    rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, hz⟩
    · by_cases hlt : hpNat c' < b
      · left
        obtain ⟨hem, htl, hhd⟩ := t17_old_edge (u := hpNat c') h.hL h.hUR h.hz h.hB hact hu
          (by rw [h.hnv]; omega) (by rw [h.zid]; omega)
        have hget := h.ends_get hem
        have hout := t17Ends_out h.ha h1 (by omega) hget (by simpa using htl)
        have hcc : hpNat c = hpNat c' + 1 := by
          have h4 : some (hpNat c) = some ((stageN ζ m).edge e.1).head :=
            (hw : edgeEnd ζ e.1 true = some (hpNat c)).symm.trans hhd
          have h5 := Option.some.inj h4
          simp only at hout
          omega
        refine ⟨by omega, by omega, ?_⟩
        simp only [Quiver.Path.length_cons]
        omega
      · have hcb : hpNat c' = b := by omega
        right
        by_cases hc : b < hpNat c
        · refine ⟨hc, hmem _ ?_⟩
          have : hpOf ζ b = c' := hcb.symm
          rw [this]
          exact Quiver.Path.end_mem_vertices p'
        · exfalso
          have hcv : hpNat c < a + b := by have := h.hb; have := h.ha; omega
          obtain ⟨r⟩ := h.hreach hcv
          exact t17_no_cycle (x := c') (y := hpOf ζ b) hcb Quiver.Path.nil e r
    · right
      by_cases hc : b < hpNat c
      · exact ⟨hc, hmem _ hz⟩
      · exfalso
        have hcv : hpNat c < a + b := by have := h.hb; have := h.ha; omega
        obtain ⟨r⟩ := h.hreach hcv
        obtain ⟨p1, p2, -⟩ := p'.exists_eq_comp_of_mem_vertices hz
        exact t17_no_cycle (x := hpOf ζ b) (y := hpOf ζ b) rfl p2 e r

theorem T17St.path_len (h : T17St a b m ζ) (p : Quiver.Path (hpOf ζ 1) (hpOf ζ b)) :
    p.length + 1 = b := by
  rcases h.pathP _ p with ⟨-, -, h3⟩ | ⟨h1, -⟩
  · exact h3
  · exact absurd h1 (lt_irrefl _)

theorem t17_dist_of_all_len {V : Type*} [Quiver V] (X : XDPKind) {x y : V} {k : ℕ}
    (p0 : Quiver.Path x y) (hp0 : p0.length = k) (hall : ∀ p : Quiver.Path x y, p.length = k) :
    XDPKind.dist (V := V) X x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  cases X with
  | ldp =>
    show DirectedDistances.ldp x y = _
    apply le_antisymm
    · unfold DirectedDistances.ldp
      refine iSup_le fun p => ?_
      rw [hall p]
    · have := DirectedDistances.length_le_ldp p0
      rwa [hp0] at this
  | sdp =>
    show ((DirectedDistances.sdp x y : ℕ∞) : WithBot ℕ∞) = _
    have h1 : DirectedDistances.sdp x y ≤ (k : ℕ∞) := by
      have := DirectedDistances.sdp_le_length p0
      rwa [hp0] at this
    have h2 : (k : ℕ∞) ≤ DirectedDistances.sdp x y := by
      unfold DirectedDistances.sdp
      refine le_iInf fun p => ?_
      rw [hall p]
    rw [le_antisymm h1 h2]

theorem T17St.dist_one (h : T17St a b m ζ) (X : XDPKind) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ 1) (hpOf ζ b) = (((b - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have key := h.path_right (b - 1) (by have := h.hb; omega)
  have e : 1 + (b - 1) = b := by have := h.hb; omega
  rw [e] at key
  obtain ⟨r, hr⟩ := key
  refine t17_dist_of_all_len X r hr fun p => ?_
  have := h.path_len p
  omega

theorem T17St.path_left_end (h : T17St a b m ζ) :
    ∃ r : Quiver.Path (hpOf ζ 0) (hpOf ζ b), r.length = a := by
  have key := h.path_left a le_rfl
  have e : t17lch a b a = b := by
    have := h.ha
    simp [t17lch]
    omega
  rw [e] at key
  exact key

theorem T17St.ldp_zero (h : T17St a b m ζ) :
    (((a : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist (V := HalfPlane ζ) XDPKind.ldp (hpOf ζ 0) (hpOf ζ b) := by
  obtain ⟨r, hr⟩ := h.path_left_end
  have := DirectedDistances.length_le_ldp r
  rw [hr] at this
  exact this

theorem T17St.sdp_zero (h : T17St a b m ζ) :
    XDPKind.dist (V := HalfPlane ζ) XDPKind.sdp (hpOf ζ 0) (hpOf ζ b) ≤ (((a : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨r, hr⟩ := h.path_left_end
  have := DirectedDistances.sdp_le_length r
  rw [hr] at this
  show ((DirectedDistances.sdp (hpOf ζ 0) (hpOf ζ b) : ℕ∞) : WithBot ℕ∞) ≤ _
  exact_mod_cast this

end Struct

theorem t17_st {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ζ : ℕ → Step} (hζ : ζ ∈ t17Cyl a b)
    (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hB : ζ ∈ quadB (a + b)) : T17St a b (a + b - 1) ζ := by
  have hm : a + b - 1 + 1 = a + b := by omega
  obtain ⟨h1, h2, h3, -⟩ := t17_stage a b ha hb
  rw [← t17_stageN ha hb hζ] at h1 h2 h3
  refine ⟨ha, hb, hm, hL, ?_, ?_, h2, h1, h3⟩
  · rw [hm]; exact t17_quadA ha hb hζ
  · rw [hm]; exact hB

end BipolarBusemann.Internal.Section4

end
