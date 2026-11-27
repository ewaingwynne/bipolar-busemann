module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Internal.KMSW.QMap
public import BipolarBusemann.Internal.KMSW.QIso

/-!
# `peel` on marked maps (packet K5a, deliverables 1-2)

`QMap.peel M` is the inverse step of the KMSW procedure (the oracle `peel` of `tools/ref/kmsw_inverse.py`, with
`LL` carried along unchanged, i.e. the oracle restricted to `LL = []` on `Q1`-maps).  It is a *total* function of
the rotation data `φ = faceSucc`, `α = edgeInv`, `B.tail`, `miss` and the four lists, in three layers:

* `peelCaseAt` / `planAt M l` (`l := UL.getLast`): the case (pendant / face / missingize) decided by the dart
  tests `φ l = α l` and `tail (φ (α l))`, and the *plan* (step, list `remE` of deleted edges, new `miss`, new
  lists), with the face case reading the runs of the face cycle of `α l` (`faceTail`, `faceRuns`);
* `Plan.psi`: the new face permutation, `formPerm` of the new external list on that list and `φ` elsewhere;
* `PeelOK M P`: the plan is well formed (some dart survives, `psi` maps surviving darts to surviving darts
  injectively, `B` has no missing edge).  Under `PeelOK` the output is `mkMap M P` on the subtype of surviving
  darts; otherwise `peel M` returns `M` itself with step `east` (a junk value, never used: `PeelOK` is proved for
  glued maps in `PeelGlue*` and, in packet K5b, for all `Q1`-maps with `present ≥ 2`).

The output dart type is the subtype of surviving darts (no re-indexing); `QIso` absorbs the re-indexing.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

universe u

namespace BipolarBusemann

namespace QMap

variable {D : Type u} [Fintype D] [DecidableEq D]

/-- The data of one peeling step, as lists and predicates on the old darts. -/
structure Plan (D : Type u) where
  /-- the step that was undone -/
  step : Step
  /-- the deleted edges, each listed by its forward dart -/
  remE : List D
  /-- the new set of missing darts -/
  miss' : D → Prop
  UL' : List D
  UR' : List D
  LR' : List D
  LL' : List D

/-- The darts after `x` in its `φ`-cycle, up to (excluding) the return to `x`. -/
def faceTail (φ : Equiv.Perm D) (x : D) : List D :=
  ((List.range (Fintype.card D)).map fun i => (φ ^ (i + 1)) x).takeWhile fun d => decide (d ≠ x)

open scoped Classical in
/-- The forward run `μ_1, …, μ_q` and the backward run of the face cycle of `α l`, after `α l`. -/
noncomputable def faceRuns (M : QMap D) (l : D) : List D × List D :=
  let tl := faceTail M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l)
  (tl.takeWhile fun d => decide (M.B.tail d), tl.dropWhile fun d => decide (M.B.tail d))

/-- The three cases of the peeling step. -/
inductive PeelCase
  | pendant
  | missingize
  | face
  deriving DecidableEq

open scoped Classical in
/-- The case at the active dart `l`: (a) `φ l = α l` (the head of `l` has degree one); (c) `φ (α l)` is
forward (the face right of `l` has source `tail l`); (b) otherwise. -/
noncomputable def peelCaseAt (M : QMap D) (l : D) : PeelCase :=
  if M.B.toCombinatorialMap.faceSucc l = M.B.toCombinatorialMap.edgeInv l then .pendant
  else if M.B.tail (M.B.toCombinatorialMap.faceSucc (M.B.toCombinatorialMap.edgeInv l)) then .face
  else .missingize

open scoped Classical in
/-- The plan of the peeling step at the active dart `l`. -/
noncomputable def planAt (M : QMap D) (l : D) : Plan D :=
  match peelCaseAt M l with
  | .pendant => ⟨.east, [l], M.miss, M.UL.dropLast, M.UR, M.LR.dropLast, M.LL⟩
  | .face =>
    ⟨.face ((faceRuns M l).1.length - 1) (faceRuns M l).2.length,
      l :: M.UR.take (faceRuns M l).2.length, M.miss, M.UL.dropLast ++ (faceRuns M l).1,
      M.UR.drop (faceRuns M l).2.length, M.LR, M.LL⟩
  | .missingize =>
    ⟨.east, [], fun d => M.miss d ∨ d = l ∨ d = M.B.toCombinatorialMap.edgeInv l, M.UL.dropLast,
      l :: M.UR, M.LR, M.LL⟩

/-- The plan of `M` (junk if `UL = []`). -/
noncomputable def plan (M : QMap D) : Plan D :=
  match M.UL.getLast? with
  | some l => planAt M l
  | none => ⟨.east, [], M.miss, M.UL, M.UR, M.LR, M.LL⟩

namespace Plan

variable (M : QMap D) (P : Plan D)

/-- The darts deleted by the plan. -/
def rem (d : D) : Prop := d ∈ P.remE ∨ M.B.toCombinatorialMap.edgeInv d ∈ P.remE

/-- The new external list. -/
def newOuter : List D :=
  P.UL' ++ P.UR' ++ P.LR'.reverse.map M.B.toCombinatorialMap.edgeInv ++
    P.LL'.reverse.map M.B.toCombinatorialMap.edgeInv

/-- The new face permutation (on the old dart type): the new external cycle replaces the old cycles. -/
noncomputable def psi (d : D) : D :=
  if d ∈ P.newOuter M then (P.newOuter M).formPerm d else M.B.toCombinatorialMap.faceSucc d

/-- The plan is well formed: `B` has no missing edge, some dart survives, and `psi` maps surviving darts
injectively to surviving darts. -/
def OK : Prop :=
  (∀ d, ¬ M.B.missing d) ∧ (∃ d, ¬ P.rem M d) ∧ (∀ d, ¬ P.rem M d → ¬ P.rem M (P.psi M d)) ∧
    Set.InjOn (P.psi M) {d | ¬ P.rem M d}

theorem rem_edgeInv (d : D) : P.rem M (M.B.toCombinatorialMap.edgeInv d) ↔ P.rem M d := by
  unfold rem
  rw [M.B.toCombinatorialMap.edgeInv_invol]
  exact or_comm

/-- The surviving darts. -/
abbrev Kept := {d : D // ¬ P.rem M d}

noncomputable instance : Fintype (P.Kept M) := by classical exact Subtype.fintype _

variable {M P}

/-- The new face permutation on the surviving darts. -/
noncomputable def keptPsi (h : P.OK M) : Equiv.Perm (P.Kept M) :=
  Equiv.ofBijective (fun d => ⟨P.psi M d.1, h.2.2.1 d.1 d.2⟩)
    (Finite.injective_iff_bijective.mp
      (fun a b hab => Subtype.ext (h.2.2.2 a.2 b.2 (congrArg Subtype.val hab))))

@[simp] theorem keptPsi_val (h : P.OK M) (d : P.Kept M) : ((keptPsi h d : P.Kept M) : D) = P.psi M d.1 :=
  rfl

variable (M P)

/-- The edge involution on the surviving darts. -/
def keptAlpha : Equiv.Perm (P.Kept M) :=
  M.B.toCombinatorialMap.edgeInv.subtypePerm (fun d => by simpa using P.rem_edgeInv M d |>.not)

@[simp] theorem keptAlpha_val (d : P.Kept M) :
    ((keptAlpha M P d : P.Kept M) : D) = M.B.toCombinatorialMap.edgeInv d.1 := rfl

variable {M P}

/-- The combinatorial map on the surviving darts. -/
noncomputable def keptCM (h : P.OK M) : CombinatorialMap (P.Kept M) where
  edgeInv := keptAlpha M P
  edgeInv_invol := fun d => Subtype.ext (M.B.toCombinatorialMap.edgeInv_invol d.1)
  edgeInv_ne := fun d hd => M.B.toCombinatorialMap.edgeInv_ne d.1 (congrArg Subtype.val hd)
  rot := keptAlpha M P * (keptPsi h)⁻¹

theorem keptCM_faceSucc (h : P.OK M) : (keptCM h).faceSucc = keptPsi h := by
  unfold CombinatorialMap.faceSucc
  show (keptAlpha M P * (keptPsi h)⁻¹)⁻¹ * keptAlpha M P = _
  have h1 : keptAlpha M P * keptAlpha M P = 1 := by
    ext d
    simp [M.B.toCombinatorialMap.edgeInv_invol]
  have h2 : (keptAlpha M P)⁻¹ = keptAlpha M P := inv_eq_of_mul_eq_one_right h1
  simp [mul_inv_rev, h2, mul_assoc, h1]

/-- Lift a list of old darts to the surviving darts (deleted darts are dropped). -/
noncomputable def liftKept (M : QMap D) (P : Plan D) (l : List D) : List (P.Kept M) := by
  classical
  exact l.filterMap fun d => if hd : ¬ P.rem M d then some ⟨d, hd⟩ else none

open scoped Classical in
theorem map_val_liftKept (l : List D) :
    (liftKept M P l).map Subtype.val = l.filter fun d => decide (¬ P.rem M d) := by
  classical
  unfold liftKept
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : P.rem M a
    · simpa [ha, List.filter_cons] using ih
    · simp [ha, List.filter_cons]
      simpa using ih

open scoped Classical in
theorem map_val_liftKept_of {l : List D} (hl : ∀ d ∈ l, ¬ P.rem M d) :
    (liftKept M P l).map Subtype.val = l := by
  rw [map_val_liftKept, List.filter_eq_self]
  intro d hd; simpa using hl d hd

/-- The completed map on the surviving darts. -/
noncomputable def keptB (h : P.OK M) : DirectedMapWithMissing (P.Kept M) where
  toCombinatorialMap := keptCM h
  missing := fun _ => False
  missing_edgeInv := fun _ => Iff.rfl
  tail := fun d => M.B.tail d.1
  tail_iff := fun d _ => M.B.tail_iff d.1 (h.1 d.1)
  tail_missing := fun _ hd => hd.elim
  outer := (liftKept M P P.UL').headD ⟨Classical.choose h.2.1, Classical.choose_spec h.2.1⟩
  missing_outer := fun _ hd => hd.elim

/-- The marked map produced by a well-formed plan. -/
noncomputable def mkMap (h : P.OK M) : QMap (P.Kept M) where
  B := keptB h
  miss := fun d => P.miss' d.1
  UL := liftKept M P P.UL'
  UR := liftKept M P P.UR'
  LR := liftKept M P P.LR'
  LL := liftKept M P P.LL'

/-- An isomorphism from `mkMap h` to `N`, from the commutation of an equivalence with the data. -/
noncomputable def mkMapIso {E : Type u} [Fintype E] [DecidableEq E] (h : P.OK M) (N : QMap E)
    (e : P.Kept M ≃ E)
    (hα : ∀ d : P.Kept M, e (keptAlpha M P d) = N.B.toCombinatorialMap.edgeInv (e d))
    (hφ : ∀ d : P.Kept M, e (keptPsi h d) = N.B.toCombinatorialMap.faceSucc (e d))
    (ht : ∀ d : P.Kept M, N.B.tail (e d) ↔ M.B.tail d.1)
    (hm : ∀ d : P.Kept M, N.miss (e d) ↔ P.miss' d.1)
    (hUL : N.UL = (liftKept M P P.UL').map e) (hUR : N.UR = (liftKept M P P.UR').map e)
    (hLR : N.LR = (liftKept M P P.LR').map e) (hLL : N.LL = (liftKept M P P.LL').map e) :
    QIso (mkMap h) N where
  e := e
  edgeInv_comm := hα
  phi_comm := fun d => by
    have := keptCM_faceSucc h
    exact (congrArg e (congrFun (congrArg DFunLike.coe this) d)).trans (hφ d)
  tail_iff := ht
  miss_iff := hm
  UL_eq := hUL
  UR_eq := hUR
  LR_eq := hLR
  LL_eq := hLL

end Plan

/-- The result of peeling: the dart type, the step and the previous marked map. -/
structure PeelResult (D : Type u) where
  /-- dart type of the previous map -/
  D' : Type u
  [fin : Fintype D']
  [dec : DecidableEq D']
  /-- the undone step -/
  step : Step
  /-- the previous marked map -/
  map : QMap D'

attribute [instance] PeelResult.fin PeelResult.dec

open scoped Classical in
/-- **The peeling step** (inverse of `glue`): see the module docstring. -/
noncomputable def peel (M : QMap D) : PeelResult D :=
  if h : (plan M).OK M then
    { D' := (plan M).Kept M, step := (plan M).step, map := Plan.mkMap h }
  else { D' := D, step := .east, map := M }

theorem peel_of_ok {M : QMap D} (h : (plan M).OK M) :
    peel M = { D' := (plan M).Kept M, step := (plan M).step, map := Plan.mkMap h } := by
  unfold peel; rw [dif_pos h]

theorem peel_of_not_ok {M : QMap D} (h : ¬ (plan M).OK M) :
    peel M = { D' := D, step := .east, map := M } := by
  unfold peel; rw [dif_neg h]

end QMap

end BipolarBusemann

end
