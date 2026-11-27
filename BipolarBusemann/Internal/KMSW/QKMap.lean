module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Internal.KMSW.QAcyc

/-!
# The marked map `kmapQ s` of a KMSW state (packet K4a)

For a reachable state `s` (`KState.Good s`) the marked map `kmapQ s h : QMap (Fin (2 * |E|))` has the same edge
involution and face permutation as `kmapCM s h`; it is the completed map: no missing edges, `tail d := d even`
(the reference orientation of every edge); `miss` is the missing set of `kmap s h`, and the four lists
are the boundary lists of `s` as forward darts `2 e`.

This file: the definitions, the relation to `kmap`, and the translation of sources, sinks and acyclicity of
the completed map to the vertex ids.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarBusemann

namespace KState

variable {s : KState}

/-- The dart `d` as an element of `Fin (2 * |E|)` (total, default `0`). -/
noncomputable def dartOf (h : Good s) (d : ℕ) : Fin (2 * s.E.length) :=
  if hd : d < 2 * s.E.length then ⟨d, hd⟩ else ⟨0, by have := h.E_pos; omega⟩

theorem dartOf_val (h : Good s) {d : ℕ} (hd : d < 2 * s.E.length) : (dartOf h d).1 = d := by
  simp [dartOf, hd]

/-- The completed map of a good state: no missing edges, orientation `d even`. -/
noncomputable def kmapB (s : KState) (h : Good s) : DirectedMapWithMissing (Fin (2 * s.E.length)) where
  toCombinatorialMap := kmapCM s h
  missing := fun _ => False
  missing_edgeInv := fun _ => Iff.rfl
  tail := fun d => d.1 % 2 = 0
  tail_iff := fun d _ => by
    show d.1 % 2 = 0 ↔ ¬ ((d.1 ^^^ 1) % 2 = 0)
    rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
    · rw [hk, xor1_even]; omega
    · rw [hk, xor1_odd]; omega
  tail_missing := fun _ hd => hd.elim
  outer := ⟨2 * s.active, by have := h.inv.wf.lt s.active (by simp [h.inv.wf.active_mem]); omega⟩
  missing_outer := fun _ hd => hd.elim

/-- The boundary list `l` of edge ids as the list of forward darts. -/
noncomputable def fwdList (h : Good s) (l : List ℕ) : List (Fin (2 * s.E.length)) :=
  l.map (fun e => dartOf h (2 * e))

/-- The marked map of a good state. -/
noncomputable def kmapQ (s : KState) (h : Good s) : QMap (Fin (2 * s.E.length)) where
  B := kmapB s h
  miss := (kmap s h).missing
  UL := fwdList h s.UL
  UR := fwdList h s.UR
  LR := fwdList h s.LR
  LL := fwdList h s.LL

@[simp] theorem kmapQ_UL (h : Good s) : (kmapQ s h).UL = fwdList h s.UL := rfl
@[simp] theorem kmapQ_UR (h : Good s) : (kmapQ s h).UR = fwdList h s.UR := rfl
@[simp] theorem kmapQ_LR (h : Good s) : (kmapQ s h).LR = fwdList h s.LR := rfl
@[simp] theorem kmapQ_LL (h : Good s) : (kmapQ s h).LL = fwdList h s.LL := rfl

theorem kmapQ_toCM (h : Good s) : (kmapQ s h).B.toCombinatorialMap = kmapCM s h := rfl

/-- The completed map has the same underlying combinatorial map as `kmap`. -/
theorem kmapQ_toCM_kmap (h : Good s) :
    (kmapQ s h).B.toCombinatorialMap = (kmap s h).toCombinatorialMap := rfl

theorem kmapQ_miss (h : Good s) (d : Fin (2 * s.E.length)) :
    (kmapQ s h).miss d ↔ (kmap s h).missing d := Iff.rfl

theorem kmapQ_tail (h : Good s) (d : Fin (2 * s.E.length)) :
    (kmap s h).tail d ↔ (kmapQ s h).B.tail d ∧ ¬ (kmapQ s h).miss d := by
  show s.presentFwd d.1 = true ↔ d.1 % 2 = 0 ∧ ¬ ((s.E[d.1 / 2]?).map ERec.missing = some true)
  rw [presentFwd_iff d.2, missing_iff d.2]
  simp

theorem kmapQ_outer (h : Good s) : (kmapQ s h).B.outer = (kmap s h).outer := rfl

theorem kmapQ_edgeInv (h : Good s) (d : Fin (2 * s.E.length)) :
    ((kmapQ s h).B.toCombinatorialMap.edgeInv d).1 = d.1 ^^^ 1 := rfl

theorem mem_fwdList (h : Good s) {l : List ℕ} (hl : ∀ e ∈ l, e < s.E.length)
    (d : Fin (2 * s.E.length)) : d ∈ fwdList h l ↔ d.1 % 2 = 0 ∧ d.1 / 2 ∈ l := by
  unfold fwdList
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    have := hl e he
    rw [dartOf_val h (by omega)]
    exact ⟨by omega, by simpa using he⟩
  · rintro ⟨h1, h2⟩
    refine ⟨d.1 / 2, h2, Fin.ext ?_⟩
    have := hl _ h2
    rw [dartOf_val h (by omega)]
    omega

theorem mem_fwdList_edgeInv (h : Good s) {l : List ℕ} (hl : ∀ e ∈ l, e < s.E.length)
    (d : Fin (2 * s.E.length)) :
    (kmapQ s h).B.toCombinatorialMap.edgeInv d ∈ fwdList h l ↔ d.1 % 2 = 1 ∧ d.1 / 2 ∈ l := by
  rw [mem_fwdList h hl, kmapQ_edgeInv, xor1_div]
  rcases Nat.even_or_odd' d.1 with ⟨k, hk | hk⟩
  · rw [hk, xor1_even]
    constructor <;> rintro ⟨h1, h2⟩ <;> first | (exfalso; omega) | exact ⟨by omega, h2⟩
  · rw [hk, xor1_odd]
    constructor <;> rintro ⟨h1, h2⟩ <;> first | (exfalso; omega) | exact ⟨by omega, h2⟩

/-! ### Sources, sinks and acyclicity of the completed map, read on the vertex ids -/

theorem vt_fwd_dart (h : Good s) {d : Fin (2 * s.E.length)} (hd : d.1 % 2 = 0) :
    s.vt d.1 = (s.edge (d.1 / 2)).tail := by
  unfold vt; simp [hd]

theorem vt_bwd_dart (h : Good s) {d : Fin (2 * s.E.length)} (hd : d.1 % 2 = 1) :
    s.vt d.1 = (s.edge (d.1 / 2)).head := by
  unfold vt; simp [hd]

theorem vt_edgeInv_dart (h : Good s) (d : Fin (2 * s.E.length)) :
    s.vt ((kmapQ s h).B.toCombinatorialMap.edgeInv d).1 = s.en d.1 := by
  rw [kmapQ_edgeInv, vt_xor1]

theorem mk_eq_iff (h : Good s) {x y : Fin (2 * s.E.length)} :
    dartTailVertex (kmapB s h) x = dartTailVertex (kmapB s h) y ↔ s.vt x.1 = s.vt y.1 := by
  rw [Good.vt_eq_iff h]
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem vt_alpha_even (h : Good s) {d : Fin (2 * s.E.length)} (hd : d.1 % 2 = 0) :
    s.vt (((kmapB s h).toCombinatorialMap.edgeInv d).1) = (s.edge (d.1 / 2)).head := by
  show s.vt (d.1 ^^^ 1) = _
  obtain ⟨k, hk⟩ : ∃ k, d.1 = 2 * k := ⟨d.1 / 2, by omega⟩
  rw [hk, xor1_even, vt_bwd]
  congr 2; omega

theorem isSrc_iff (h : Good s) (z : Fin (2 * s.E.length)) :
    FaceShape.IsSrc (kmapB s h) (dartTailVertex (kmapB s h) z) ↔
      ∀ e < s.E.length, (s.edge e).head ≠ s.vt z.1 := by
  constructor
  · intro hS e he heq
    apply hS
    refine ⟨dartTailVertex (kmapB s h) ⟨2 * e, by omega⟩, ⟨⟨2 * e, by omega⟩, not_false, ?_, rfl, ?_⟩⟩
    · show (2 * e) % 2 = 0
      omega
    · refine (mk_eq_iff h).mpr ?_
      rw [vt_alpha_even h (by show (2 * e) % 2 = 0; omega)]
      simp only [Nat.mul_div_cancel_left e (by omega : 0 < 2)]
      exact heq
  · rintro hall ⟨u, d, -, ht, -, hv⟩
    have ht' : d.1 % 2 = 0 := ht
    have := (mk_eq_iff h).mp hv
    rw [vt_alpha_even h ht'] at this
    exact hall (d.1 / 2) (by have := d.2; omega) this

theorem isSnk_iff (h : Good s) (z : Fin (2 * s.E.length)) :
    FaceShape.IsSnk (kmapB s h) (dartTailVertex (kmapB s h) z) ↔
      ∀ e < s.E.length, (s.edge e).tail ≠ s.vt z.1 := by
  constructor
  · intro hS e he heq
    apply hS
    refine ⟨dartTailVertex (kmapB s h) ((kmapB s h).toCombinatorialMap.edgeInv ⟨2 * e, by omega⟩),
      ⟨⟨2 * e, by omega⟩, not_false, ?_, ?_, rfl⟩⟩
    · show (2 * e) % 2 = 0
      omega
    · refine (mk_eq_iff h).mpr ?_
      rw [vt_fwd_dart h (by show (2 * e) % 2 = 0; omega)]
      simp only [Nat.mul_div_cancel_left e (by omega : 0 < 2)]
      exact heq
  · rintro hall ⟨u, d, -, ht, hv, -⟩
    have ht' : d.1 % 2 = 0 := ht
    have := (mk_eq_iff h).mp hv
    rw [vt_fwd_dart h ht'] at this
    exact hall (d.1 / 2) (by have := d.2; omega) this

/-- The completed map of a good state is acyclic (missing edges included). -/
theorem kmapB_isAcyclic (h : Good s) (hq : QExtra s) : (kmapB s h).IsAcyclic := by
  classical
  let ι : CombinatorialMap.VertexQuotient (kmapB s h).toCombinatorialMap → ℕ :=
    Quotient.lift (fun d : Fin (2 * s.E.length) => s.vt d.1)
      (fun a b hab => Good.vt_sameCycle h hab)
  have hstep : ∀ v w, (kmapB s h).directedStep v w → PRall s (ι v) (ι w) := by
    rintro v w ⟨d, -, htail, rfl, rfl⟩
    have ht' : d.1 % 2 = 0 := htail
    have hlt : d.1 / 2 < s.E.length := by have := d.2; omega
    refine ⟨d.1 / 2, hlt, ?_, ?_⟩
    · exact vt_fwd_dart h ht' |>.symm
    · exact (vt_alpha_even h ht').symm
  intro v hv
  exact acycAll h hq (ι v) (Relation.TransGen.lift ι (fun a b hab => hstep a b hab) v v hv)

end KState

end BipolarBusemann

end
