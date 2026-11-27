module

public import Mathlib
public import DirectedDistances.PlanarMap.CombinatorialMap
public import BipolarBusemann.Frozen.KMSW.KIso
public import BipolarBusemann.Frozen.KMSW.KState_dartVtx
public import BipolarBusemann.Internal.KMSW.Cycles
public import BipolarBusemann.Internal.KMSW.GeoConnFace

/-!
# KMSW procedure: the abstract map `kmap s` of a reachable state, and `KIso s (kmap s)` (packet K1)

For a reachable state `s` (`KState.Good s`: the K0 invariant `Inv` together with the geometric invariants
`Geo`, `Acyc`, `Conn` of this packet), the dart set is `Fin (2 * |E|)`, the edge involution is `d ↦ d xor 1`,
the face permutation is the cyclic successor in the lists of `s.cycles` (`CycPart.phiPerm`), the rotation is
`rot = edgeInv * phi⁻¹`, missing edges and the orientation are read from the edge records, and the marked
dart is the forward dart of the active edge.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing)

@[expose] public section

namespace BipolarBusemann

namespace KState

/-- Reachable states: the K0 invariant and the geometric invariants of this packet. -/
structure Good (s : KState) : Prop where
  inv : Inv s
  geo : Geo s
  acyc : Acyc s
  conn : Conn s

theorem good_runSteps (w : List Step) : Good (runSteps w) :=
  ⟨inv_runSteps w, geo_runSteps w, acyc_runSteps w, conn_runSteps w⟩

theorem Good.init : Good KState.init := ⟨Inv.init, Geo.init, Acyc.init, Conn.init⟩

theorem Good.step {s : KState} (h : Good s) (t : Step) : Good (s.step t) :=
  ⟨h.inv.step t, Geo.step h.inv h.geo t, Acyc.step h.inv h.geo h.acyc t, Conn.step h.inv h.conn t⟩

theorem Good.perm {s : KState} (h : Good s) :
    s.cycles.flatten.Perm (List.range (2 * s.E.length)) := h.inv.wf.perm

theorem Good.E_pos {s : KState} (h : Good s) : 0 < s.E.length := by
  have := h.inv.wf.lt s.active (by simp [h.inv.wf.active_mem]); omega

theorem xor1_div (x : ℕ) : (x ^^^ 1) / 2 = x / 2 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [xor1_even]; omega
  · rw [xor1_odd]; omega

/-- The edge involution `d ↦ d xor 1` on `Fin (2n)`, as a permutation. -/
def alphaPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  Function.Involutive.toPerm (fun d => ⟨d.1 ^^^ 1, xor1_lt d.2⟩) (fun d => by
    apply Fin.ext; simp only [xor1_xor1])

@[simp] theorem alphaPerm_val (n : ℕ) (d : Fin (2 * n)) : (alphaPerm n d).1 = d.1 ^^^ 1 := rfl

theorem alphaPerm_mul_self (n : ℕ) : alphaPerm n * alphaPerm n = 1 := by
  ext d; simp [Equiv.Perm.mul_apply, xor1_xor1]

theorem alphaPerm_inv (n : ℕ) : (alphaPerm n)⁻¹ = alphaPerm n :=
  inv_eq_of_mul_eq_one_right (alphaPerm_mul_self n)

/-- The face permutation of a good state. -/
noncomputable def phiOf {s : KState} (h : Good s) : Equiv.Perm (Fin (2 * s.E.length)) :=
  CycPart.phiPerm h.perm

theorem phi?_eq {s : KState} (h : Good s) (d : Fin (2 * s.E.length)) :
    s.phi? d.1 = some (phiOf h d).1 := by
  obtain ⟨l, hl, hd⟩ := CycPart.exists_cyc h.perm d.2
  have hnd : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  unfold phi?
  show CycPart.succIn s.cycles d.1 = _
  rw [CycPart.succIn_of_mem hnd hl hd, phiOf, CycPart.phiPerm_val h.perm hl d hd]

theorem E_getElem?_missing {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) :
    (s.E[d / 2]?).map ERec.missing = some (s.edge (d / 2)).missing := by
  have : d / 2 < s.E.length := by omega
  simp [List.getElem?_eq_getElem this, edge_of_lt s this]

theorem presentFwd_iff {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) :
    s.presentFwd d = true ↔ d % 2 = 0 ∧ (s.edge (d / 2)).missing = false := by
  simp only [presentFwd, E_getElem?_missing hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]

theorem missing_iff {s : KState} {d : ℕ} (hd : d < 2 * s.E.length) :
    (s.E[d / 2]?).map ERec.missing = some true ↔ (s.edge (d / 2)).missing = true := by
  rw [E_getElem?_missing hd]; simp

theorem active_dart_mem {s : KState} (h : Good s) : 2 * s.active ∈ s.outerCycle :=
  mem_outerCycle_iff.mpr (Or.inl ⟨s.active, h.inv.wf.active_mem, rfl⟩)

theorem outerCycle_mem_cycles (s : KState) : s.outerCycle ∈ s.cycles := by simp [cycles]

theorem miss_mem_outer {s : KState} (h : Good s) {d : ℕ} (hd : d < 2 * s.E.length)
    (hm : (s.edge (d / 2)).missing = true) : d ∈ s.outerCycle ∨ (d ^^^ 1) ∈ s.outerCycle := by
  have hlt : d / 2 < s.E.length := by omega
  rcases h.geo.miss (d / 2) hlt hm with hu | hl
  · rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · left; exact mem_outerCycle_iff.mpr (Or.inr (Or.inl ⟨k, by simpa using hu, rfl⟩))
    · right; rw [xor1_odd]
      have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk] at hu
      exact mem_outerCycle_iff.mpr (Or.inr (Or.inl ⟨k, hu, rfl⟩))
  · rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · right; rw [xor1_even]
      exact mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inr ⟨k, by simpa using hl, rfl⟩)))
    · left
      have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk] at hl
      exact mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inr ⟨k, hl, rfl⟩)))

/-- The combinatorial map underlying `kmap`. -/
noncomputable def kmapCM (s : KState) (h : Good s) : CombinatorialMap (Fin (2 * s.E.length)) where
  edgeInv := alphaPerm s.E.length
  edgeInv_invol := fun d => by
    apply Fin.ext; simp only [alphaPerm_val, xor1_xor1]
  edgeInv_ne := fun d hd => by
    have := congrArg Fin.val hd
    simp only [alphaPerm_val] at this
    rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
    · rw [hk, xor1_even] at this; omega
    · rw [hk, xor1_odd] at this; omega
  rot := alphaPerm s.E.length * (phiOf h)⁻¹

theorem kmapCM_faceSucc (s : KState) (h : Good s) : (kmapCM s h).faceSucc = phiOf h := by
  unfold CombinatorialMap.faceSucc kmapCM
  simp only [mul_inv_rev, inv_inv, alphaPerm_inv, mul_assoc, alphaPerm_mul_self, mul_one]

theorem kmapCM_isOuter (s : KState) (h : Good s) (o d : Fin (2 * s.E.length)) :
    (kmapCM s h).IsOuter o d ↔ (phiOf h).SameCycle o d := by
  unfold CombinatorialMap.IsOuter; rw [kmapCM_faceSucc]

theorem phiOf_sameCycle_of_mem_outer {s : KState} (h : Good s) {x y : Fin (2 * s.E.length)}
    (hx : x.1 ∈ s.outerCycle) (hy : y.1 ∈ s.outerCycle) : (phiOf h).SameCycle x y :=
  CycPart.sameCycle_of_mem h.perm (outerCycle_mem_cycles s) hx hy

/-- The abstract planar map of a reachable state (see the module docstring). -/
noncomputable def kmap (s : KState) (h : Good s) : DirectedMapWithMissing (Fin (2 * s.E.length)) where
  toCombinatorialMap := kmapCM s h
  missing := fun d => (s.E[d.1 / 2]?).map ERec.missing = some true
  missing_edgeInv := fun d => by
    show _ ↔ (s.E[(d.1 ^^^ 1) / 2]?).map ERec.missing = some true
    simp only [xor1_div]
  tail := fun d => s.presentFwd d.1 = true
  tail_iff := fun d hd => by
    have hd' : (s.edge (d.1 / 2)).missing = false := by
      rw [missing_iff d.2] at hd; simpa using hd
    have h2 : (d.1 ^^^ 1) < 2 * s.E.length := xor1_lt d.2
    show _ ↔ ¬ (s.presentFwd (d.1 ^^^ 1) = true)
    rw [presentFwd_iff d.2, presentFwd_iff h2, xor1_div]
    have : (d.1 ^^^ 1) % 2 ≠ d.1 % 2 := by
      rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
      · rw [hk, xor1_even]; omega
      · rw [hk, xor1_odd]; omega
    constructor
    · rintro ⟨h1, _⟩ ⟨h3, _⟩; omega
    · intro hn
      refine ⟨?_, hd'⟩
      by_contra hne
      exact hn ⟨by omega, hd'⟩
  tail_missing := fun d hd => by
    rw [missing_iff d.2] at hd
    show ¬ (s.presentFwd d.1 = true)
    rw [presentFwd_iff d.2]
    rintro ⟨_, h⟩; rw [hd] at h; simp at h
  outer := ⟨2 * s.active, by have := h.inv.wf.lt s.active (by simp [h.inv.wf.active_mem]); omega⟩
  missing_outer := fun d hd => by
    rw [missing_iff d.2] at hd
    rw [kmapCM_isOuter, kmapCM_isOuter]
    rcases miss_mem_outer h d.2 hd with h1 | h1
    · exact Or.inl (phiOf_sameCycle_of_mem_outer h (active_dart_mem h) h1)
    · exact Or.inr (phiOf_sameCycle_of_mem_outer h (active_dart_mem h) h1)

/-- `kmap s` represents the state `s`: the identity on darts. -/
noncomputable def kiso (s : KState) (h : Good s) : KIso s (kmap s h) where
  e := (Fin.equivSubtype : Fin (2 * s.E.length) ≃ {i // i < 2 * s.E.length})
  edgeInv := fun d => rfl
  phi := fun d => by
    have := kmapCM_faceSucc s h
    show s.phi? d.1 = some ((kmapCM s h).faceSucc d).1
    rw [this]
    exact phi?_eq h d
  missing := fun d => Iff.rfl
  tail := fun d => Iff.rfl
  outer := active_dart_mem h

end KState

/-- Existence half of `KReps` at the level of abstract maps: every stage state is represented by a map. -/
theorem exists_kiso_runSteps (w : List Step) :
    ∃ M : DirectedMapWithMissing (Fin (2 * (runSteps w).E.length)), Nonempty (KIso (runSteps w) M) :=
  ⟨_, ⟨KState.kiso _ (KState.good_runSteps w)⟩⟩

end BipolarBusemann

end
