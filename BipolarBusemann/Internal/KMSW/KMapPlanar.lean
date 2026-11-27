module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound
public import BipolarBusemann.Internal.KMSW.KMap

/-!
# KMSW procedure: planarity and acyclicity of the map of every stage (packet K3, invariant I11)

For a reachable state `s`, `kmap s` is connected with Euler characteristic `2` (the upper bound is the DLQG1
bound `eulerChar_le_two_of_isConnected`; the lower bound is `V ≥ nv` from the rotation invariance of vertex ids,
`F = 1 + |faces|`, `E = |E|` and the count invariant `Geo.count`), and its present edges are acyclic.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

theorem vt_xor1 (s : KState) (d : ℕ) : s.vt (d ^^^ 1) = s.en d := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [xor1_even, vt_bwd, en_fwd]
  · rw [xor1_odd, vt_fwd, en_bwd]

/-- Every `phi`-cycle of a reachable state is a closed walk of darts. -/
theorem Good.closed {s : KState} (h : Good s) : ∀ l ∈ s.cycles, ∃ a, Walk s a l a := by
  intro l hl
  rw [cycles, List.mem_cons] at hl
  rcases hl with rfl | hl
  · obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := h.geo.ex
    refine ⟨a0, ?_⟩
    have e1 : Walk s a0 (s.UL.map (2 * ·) ++ s.UR.map (2 * ·)) t2 := by
      have := FW_append_iff.mpr ⟨t1, h1, h2⟩
      simpa [FW, List.map_append] using this
    exact Walk.append (Walk.append e1 (Walk.fwd_to_bwd h4)) (Walk.fwd_to_bwd h3)
  · obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, t, ha, hb⟩ := h.geo.faces rl hrl
    refine ⟨a, ?_⟩
    exact Walk.append ha (Walk.fwd_to_bwd hb)

/-- Rotation invariance of vertex ids: `vt (phi d) = en d` (the start of the next dart is the end of this one). -/
theorem Good.vt_phi {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.vt (phiOf h d).1 = s.en d.1 := by
  obtain ⟨l, hl, hd⟩ := CycPart.exists_cyc h.perm d.2
  obtain ⟨a, ha⟩ := h.closed l hl
  have hcn : l.Nodup := (List.nodup_flatten.mp (h.perm.nodup_iff.mpr List.nodup_range)).1 l hl
  obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hd
  rw [phiOf, CycPart.phiPerm_val h.perm hl d hd, ← hid, CycPart.nxt_getElem hcn hi]
  exact ha.succ_closed hi

theorem Good.vt_rot {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.vt ((kmapCM s h).rot d).1 = s.vt d.1 := by
  have hd : phiOf h ((phiOf h)⁻¹ d) = d := by simp
  have e1 := Good.vt_phi h ((phiOf h)⁻¹ d)
  rw [hd] at e1
  show s.vt ((alphaPerm s.E.length ((phiOf h)⁻¹ d)).1) = _
  rw [alphaPerm_val, vt_xor1, e1]

theorem Good.vt_sameCycle {s : KState} (h : Good s) {x y : Fin (2 * s.E.length)}
    (hxy : (kmapCM s h).rot.SameCycle x y) : s.vt x.1 = s.vt y.1 := by
  obtain ⟨k, hk⟩ := hxy.exists_pow_eq'
  rw [← hk.2]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Good.vt_rot h, ih]

section Connected

variable {s : KState}

/-- The one-step relation of `CombinatorialMap.IsConnected`. -/
abbrev stepRel (M : CombinatorialMap (Fin (2 * s.E.length))) (x y : Fin (2 * s.E.length)) : Prop :=
  y = M.rot x ∨ y = M.rot.symm x ∨ y = M.edgeInv x ∨ y = M.edgeInv.symm x

theorem Good.rtg_of_phi_sameCycle (h : Good s) {x y : Fin (2 * s.E.length)}
    (hxy : (phiOf h).SameCycle x y) :
    Relation.ReflTransGen (stepRel (kmapCM s h)) x y := by
  obtain ⟨k, hk⟩ := hxy.exists_pow_eq'
  rw [← hk.2]
  clear hk
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set z := (phiOf h ^ k) x
    have hφ : phiOf h z = (kmapCM s h).rot.symm ((kmapCM s h).edgeInv z) := by
      rw [← kmapCM_faceSucc s h]; rfl
    refine ih.trans ?_
    rw [hφ]
    exact Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl rfl)))
      (Relation.ReflTransGen.single (Or.inr (Or.inl rfl)))

theorem CR.lt_left {x y : ℕ} (hs : CR s x y) (hp : s.cycles.flatten.Perm (List.range (2 * s.E.length))) :
    x < 2 * s.E.length := by
  rcases hs with ⟨l, hl, hx, _⟩ | ⟨hx, _, _⟩
  · exact CycPart.lt_of_cyc hp hl hx
  · exact hx

theorem Good.rtg_of_CR (h : Good s) {x y : ℕ} (hxy : Relation.ReflTransGen (CR s) x y)
    (hx : x < 2 * s.E.length) (hy : y < 2 * s.E.length) :
    Relation.ReflTransGen (stepRel (kmapCM s h)) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z y' _ hr ih =>
    have hz : z < 2 * s.E.length := CR.lt_left hr h.perm
    refine (ih hz).trans ?_
    rcases hr with ⟨l, hl, hzl, hyl⟩ | ⟨_, _, hxor⟩
    · exact Good.rtg_of_phi_sameCycle h (CycPart.sameCycle_of_mem h.perm hl hzl hyl)
    · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ?_)))
      apply Fin.ext
      show y' = (alphaPerm s.E.length ⟨z, hz⟩).1
      rw [alphaPerm_val]; exact hxor

theorem Good.isConnected (h : Good s) : (kmapCM s h).IsConnected := by
  intro d e
  have h0 : 0 < 2 * s.E.length := by have := h.E_pos; omega
  have hd := Good.rtg_of_CR h (h.conn d.1 d.2) d.2 h0
  have he := Good.rtg_of_CR h (rtgCR_symm (h.conn e.1 e.2)) h0 e.2
  exact hd.trans he

end Connected

section Euler

variable {s : KState}

theorem Good.numEdges (h : Good s) : (kmapCM s h).numEdges = s.E.length := by
  have := CombinatorialMap.two_mul_numEdges (kmapCM s h)
  simp only [Fintype.card_fin] at this
  omega

theorem Good.cycles_ne (h : Good s) : ∀ l ∈ s.cycles, l ≠ [] := by
  intro l hl
  rw [cycles, List.mem_cons] at hl
  rcases hl with rfl | hl
  · have hne := h.inv.wf.ne
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil hne
    simp [outerCycle, hl']
  · obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp hl
    have := h.geo.faceNe rl hrl
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil this
    simp [faceCycle, hl']

theorem Good.numFaces (h : Good s) : (kmapCM s h).numFaces = s.faces.length + 1 := by
  classical
  have := CycPart.card_faceQuot h.perm h.cycles_ne (kmapCM s h).faceSucc (kmapCM_faceSucc s h)
  rw [show s.faces.length + 1 = s.cycles.length by simp [cycles]]
  exact this

theorem Good.nv_le_numVertices (h : Good s) : s.nv ≤ (kmapCM s h).numVertices := by
  classical
  have hex : ∀ v : Fin s.nv, ∃ d : Fin (2 * s.E.length), s.vt d.1 = v.1 := by
    intro v
    obtain ⟨e, he, hev⟩ := h.geo.surj v.1 v.2
    rcases hev with hev | hev
    · exact ⟨⟨2 * e, by omega⟩, by simp [vt_fwd, hev]⟩
    · exact ⟨⟨2 * e + 1, by omega⟩, by simp [vt_bwd, hev]⟩
  choose dOf hdOf using hex
  let g : Fin s.nv → CombinatorialMap.VertexQuotient (kmapCM s h) := fun v =>
    Quotient.mk (Equiv.Perm.SameCycle.setoid (kmapCM s h).rot) (dOf v)
  have hinj : Function.Injective g := by
    intro v w hvw
    have hsc : (kmapCM s h).rot.SameCycle (dOf v) (dOf w) := Quotient.exact hvw
    have := Good.vt_sameCycle h hsc
    rw [hdOf v, hdOf w] at this
    exact Fin.ext this
  have := Fintype.card_le_of_injective g hinj
  simpa [CombinatorialMap.numVertices, CombinatorialMap.VertexQuotient] using this

theorem Good.eulerChar_eq_two (h : Good s) : (kmapCM s h).eulerChar = 2 := by
  have hne : Nonempty (Fin (2 * s.E.length)) := ⟨⟨0, by have := h.E_pos; omega⟩⟩
  have hup := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected (kmapCM s h) (Good.isConnected h)
  have hV := Good.nv_le_numVertices h
  have hE := Good.numEdges h
  have hF := Good.numFaces h
  have hc := h.geo.count
  unfold CombinatorialMap.eulerChar at hup ⊢
  omega

end Euler

section Main

variable {s : KState}

/-- **Planarity** of the map of a reachable state: connected, Euler characteristic `2`. -/
theorem kmap_isPlanar (h : Good s) : (kmap s h).toCombinatorialMap.IsPlanar :=
  ⟨Good.isConnected h, Good.eulerChar_eq_two h⟩

/-- **Acyclicity** of the oriented (present) edges of the map of a reachable state. -/
theorem kmap_isAcyclic (h : Good s) : (kmap s h).IsAcyclic := by
  classical
  let ι : CombinatorialMap.VertexQuotient (kmap s h).toCombinatorialMap → ℕ :=
    Quotient.lift (fun d : Fin (2 * s.E.length) => s.vt d.1)
      (fun a b hab => Good.vt_sameCycle h hab)
  have hstep : ∀ v w, (kmap s h).directedStep v w → PR s (ι v) (ι w) := by
    rintro v w ⟨d, _, htail, rfl, rfl⟩
    have ht : s.presentFwd d.1 = true := htail
    rw [presentFwd_iff d.2] at ht
    obtain ⟨hev, hpres⟩ := ht
    obtain ⟨e, he⟩ : ∃ e, d.1 = 2 * e := ⟨d.1 / 2, by omega⟩
    have he2 : d.1 / 2 = e := by omega
    have hlt : d.1 / 2 < s.E.length := by have := d.2; omega
    refine ⟨d.1 / 2, hlt, hpres, ?_, ?_⟩
    · show (s.edge (d.1 / 2)).tail = s.vt d.1
      rw [he, vt_fwd]; simp
    · show (s.edge (d.1 / 2)).head = s.vt ((alphaPerm s.E.length d).1)
      rw [alphaPerm_val, vt_xor1, he, en_fwd]; simp
  intro v hv
  exact h.acyc (ι v) (Relation.TransGen.lift ι (fun a b hab => hstep a b hab) v v hv)

theorem kmap_isOuter_iff (h : Good s) (d : Fin (2 * s.E.length)) :
    (kmap s h).IsOuter d ↔ d.1 ∈ s.outerCycle := by
  show (kmapCM s h).IsOuter ⟨2 * s.active, _⟩ d ↔ _
  rw [kmapCM_isOuter]
  constructor
  · intro hs
    exact CycPart.mem_of_sameCycle h.perm (outerCycle_mem_cycles s) (x := ⟨2 * s.active, _⟩)
      (active_dart_mem h) hs
  · intro hd
    exact CycPart.sameCycle_of_mem h.perm (outerCycle_mem_cycles s) (active_dart_mem h) hd

/-- The missing edges are exactly the edges of `UR ∪ LL`. -/
theorem kmap_missing_iff (h : Good s) (d : Fin (2 * s.E.length)) :
    (kmap s h).missing d ↔ d.1 / 2 ∈ s.UR ∨ d.1 / 2 ∈ s.LL := by
  show (s.E[d.1 / 2]?).map ERec.missing = some true ↔ _
  rw [missing_iff d.2]
  have hlt : d.1 / 2 < s.E.length := by have := d.2; omega
  constructor
  · intro hm; exact h.geo.miss _ hlt hm
  · rintro (hu | hl)
    · exact h.inv.wf.ur _ hu
    · exact h.inv.wf.ll _ hl

/-- One of the two darts of a missing edge lies on the outer cycle (the other is `d xor 1`); the forward
dart of a `UR` edge and the backward dart of an `LL` edge do. -/
theorem kmap_missing_mem_outer (h : Good s) (d : Fin (2 * s.E.length)) (hm : (kmap s h).missing d) :
    d.1 ∈ s.outerCycle ∨ (d.1 ^^^ 1) ∈ s.outerCycle := by
  have hm' : (s.E[d.1 / 2]?).map ERec.missing = some true := hm
  rw [missing_iff d.2] at hm'
  exact miss_mem_outer h d.2 hm'

theorem kmap_numInnerFaces (h : Good s) : (kmap s h).numInnerFaces = s.faces.length := by
  show (kmapCM s h).numFaces - 1 = _
  rw [Good.numFaces h]; rfl

/-- The face permutation of `kmap s` is `KState.phi?`. -/
theorem kmap_faceSucc (h : Good s) (d : Fin (2 * s.E.length)) :
    s.phi? d.1 = some ((kmap s h).toCombinatorialMap.faceSucc d).1 := by
  show s.phi? d.1 = some ((kmapCM s h).faceSucc d).1
  rw [kmapCM_faceSucc]; exact phi?_eq h d

end Main

/-- **K3** for runs of the procedure: the map of every stage `runSteps w` is planar. -/
theorem kmap_runSteps_isPlanar (w : List Step) :
    (kmap (runSteps w) (good_runSteps w)).toCombinatorialMap.IsPlanar :=
  kmap_isPlanar _

/-- **K3** for runs of the procedure: the oriented edges of the map of every stage are acyclic. -/
theorem kmap_runSteps_isAcyclic (w : List Step) : (kmap (runSteps w) (good_runSteps w)).IsAcyclic :=
  kmap_isAcyclic _

end KState

end BipolarBusemann

end
