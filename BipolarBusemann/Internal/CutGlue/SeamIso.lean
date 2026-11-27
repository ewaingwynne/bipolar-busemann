/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.IsBipolar
public import BipolarBusemann.Frozen.Maps.leftLen
public import BipolarBusemann.Frozen.Maps.rightLen
public import BipolarBusemann.Frozen.Maps.DIso
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Internal.Maps.FaceShape

/-!
# Relabelling a directed map on an arbitrary finite dart type to `Fin N` (packet CG7, part 17)

For a bijection `e : D ≃ Fin N` and a directed map `M` on `D`, `relabelG e M` is the directed map on
`Fin N` obtained by transport.  All structural properties used for `IsBipolar` (planarity,
acyclicity, source, sink, external face, boundary lengths) transfer (`isBipolar_relabelG`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

section Relabel

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] (e : D ≃ E)

/-- The combinatorial map transported along a bijection. -/
def relabelCMG (C : CombinatorialMap D) : CombinatorialMap E where
  edgeInv := e.permCongr C.edgeInv
  edgeInv_invol d := by simp [C.edgeInv_invol]
  edgeInv_ne d h := by
    apply C.edgeInv_ne (e.symm d)
    have := congrArg e.symm h
    simpa using this
  rot := e.permCongr C.rot

theorem faceSucc_relabelCMG (C : CombinatorialMap D) (x : D) :
    (relabelCMG e C).faceSucc (e x) = e (C.faceSucc x) := by
  change (relabelCMG e C).rot.symm ((relabelCMG e C).edgeInv (e x)) =
    e (C.rot.symm (C.edgeInv x))
  have h1 : (relabelCMG e C).edgeInv (e x) = e (C.edgeInv x) := by simp [relabelCMG]
  rw [h1, Equiv.symm_apply_eq]
  simp [relabelCMG]

theorem isOuter_relabelCMG (C : CombinatorialMap D) (o d : D) :
    CombinatorialMap.IsOuter (relabelCMG e C) (e o) (e d) ↔ CombinatorialMap.IsOuter C o d := by
  unfold CombinatorialMap.IsOuter
  exact (sameCycle_iff_of_semiconj e C.faceSucc (relabelCMG e C).faceSucc
    (fun x => (faceSucc_relabelCMG e C x).symm) o d).symm

variable (M : DirectedMapWithMissing D)

/-- The directed map transported along a bijection. -/
def relabelG : DirectedMapWithMissing E where
  toCombinatorialMap := relabelCMG e M.toCombinatorialMap
  missing d := M.missing (e.symm d)
  missing_edgeInv d := by
    have := M.missing_edgeInv (e.symm d)
    simpa [relabelCMG] using this
  tail d := M.tail (e.symm d)
  tail_iff d hd := by
    have := M.tail_iff (e.symm d) hd
    simpa [relabelCMG] using this
  tail_missing d hd := M.tail_missing (e.symm d) hd
  outer := e M.outer
  missing_outer d hd := by
    rcases M.missing_outer (e.symm d) hd with h | h
    · left
      have := (isOuter_relabelCMG e M.toCombinatorialMap M.outer (e.symm d)).mpr h
      simpa using this
    · right
      have := (isOuter_relabelCMG e M.toCombinatorialMap M.outer (M.edgeInv (e.symm d))).mpr h
      simpa [relabelCMG] using this

theorem relabelG_edgeInv (d : D) :
    (relabelG e M).toCombinatorialMap.edgeInv (e d) = e (M.toCombinatorialMap.edgeInv d) := by
  simp [relabelG, relabelCMG]

theorem relabelG_rot (d : D) :
    (relabelG e M).toCombinatorialMap.rot (e d) = e (M.toCombinatorialMap.rot d) := by
  simp [relabelG, relabelCMG]

theorem relabelG_faceSucc (d : D) :
    (relabelG e M).toCombinatorialMap.faceSucc (e d) = e (M.toCombinatorialMap.faceSucc d) :=
  faceSucc_relabelCMG e M.toCombinatorialMap d

theorem relabelG_isOuter (d : D) : (relabelG e M).IsOuter (e d) ↔ M.IsOuter d :=
  isOuter_relabelCMG e M.toCombinatorialMap M.outer d

theorem relabelG_vtx_rel (a b : D) :
    M.toCombinatorialMap.rot.SameCycle a b ↔
      (relabelG e M).toCombinatorialMap.rot.SameCycle (e a) (e b) :=
  sameCycle_iff_of_semiconj e _ _ (fun x => (relabelG_rot e M x).symm) a b

/-- The vertex bijection. -/
def vtxG : MapVertex M ≃ MapVertex (relabelG e M) :=
  Quotient.congr e (fun a b => relabelG_vtx_rel e M a b)

theorem vtxG_tail (d : D) : vtxG e M (dartTailVertex M d) = dartTailVertex (relabelG e M) (e d) :=
  rfl

theorem vtxG_head (d : D) : vtxG e M (dartHeadVertex M d) = dartHeadVertex (relabelG e M) (e d) := by
  change Quotient.mk _ (e (M.toCombinatorialMap.edgeInv d)) = _
  rw [← relabelG_edgeInv e M d]
  rfl

theorem directedStepG_iff (u v : MapVertex M) :
    (relabelG e M).directedStep (vtxG e M u) (vtxG e M v) ↔ M.directedStep u v := by
  induction u using Quotient.inductionOn with
  | _ a =>
  induction v using Quotient.inductionOn with
  | _ b =>
  constructor
  · rintro ⟨d', hm, ht, hu, hv⟩
    refine ⟨e.symm d', hm, ht, ?_, ?_⟩
    · apply Quotient.sound
      change M.toCombinatorialMap.rot.SameCycle _ _
      rw [relabelG_vtx_rel e M, Equiv.apply_symm_apply]
      exact Quotient.exact hu
    · apply Quotient.sound
      change M.toCombinatorialMap.rot.SameCycle _ _
      rw [relabelG_vtx_rel e M, ← relabelG_edgeInv, Equiv.apply_symm_apply]
      exact Quotient.exact hv
  · rintro ⟨d, hm, ht, hu, hv⟩
    refine ⟨e d, by simpa [relabelG] using hm, by simpa [relabelG] using ht, ?_, ?_⟩
    · exact (vtxG_tail e M d).symm.trans (congrArg _ hu)
    · exact (vtxG_head e M d).symm.trans (congrArg _ hv)

theorem numVertices_relabelG :
    (relabelG e M).toCombinatorialMap.numVertices = M.toCombinatorialMap.numVertices := by
  unfold CombinatorialMap.numVertices
  convert (Fintype.card_congr (vtxG e M)).symm

theorem numEdges_relabelG :
    (relabelG e M).toCombinatorialMap.numEdges = M.toCombinatorialMap.numEdges := by
  unfold CombinatorialMap.numEdges
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Quotient.congr e (fun a b => sameCycle_iff_of_semiconj e _ _
    (fun x => (relabelG_edgeInv e M x).symm) a b))).symm

theorem numFaces_relabelG :
    (relabelG e M).toCombinatorialMap.numFaces = M.toCombinatorialMap.numFaces := by
  unfold CombinatorialMap.numFaces
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Quotient.congr e (fun a b => sameCycle_iff_of_semiconj e _ _
    (fun x => (relabelG_faceSucc e M x).symm) a b))).symm

theorem isConnected_relabelG (hc : M.toCombinatorialMap.IsConnected) :
    (relabelG e M).toCombinatorialMap.IsConnected := by
  intro a b
  have key : ∀ x y : D, ReflTransGen (fun u v : E => v = (relabelG e M).toCombinatorialMap.rot u ∨
      v = (relabelG e M).toCombinatorialMap.rot.symm u ∨
      v = (relabelG e M).toCombinatorialMap.edgeInv u ∨
      v = (relabelG e M).toCombinatorialMap.edgeInv.symm u) (e x) (e y) := by
    intro x y
    refine ReflTransGen.lift e (fun u v huv => ?_) x y (hc x y)
    rcases huv with rfl | rfl | rfl | rfl
    · exact Or.inl (relabelG_rot e M u).symm
    · refine Or.inr (Or.inl ?_)
      rw [Equiv.eq_symm_apply, relabelG_rot, Equiv.apply_symm_apply]
    · exact Or.inr (Or.inr (Or.inl (relabelG_edgeInv e M u).symm))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Equiv.eq_symm_apply, relabelG_edgeInv, Equiv.apply_symm_apply]
  have := key (e.symm a) (e.symm b)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem isPlanar_relabelG (hp : M.toCombinatorialMap.IsPlanar) :
    (relabelG e M).toCombinatorialMap.IsPlanar := by
  refine ⟨isConnected_relabelG e M hp.1, ?_⟩
  have := hp.2
  unfold CombinatorialMap.eulerChar at this ⊢
  rw [numVertices_relabelG, numEdges_relabelG, numFaces_relabelG]
  exact this

theorem isAcyclic_relabelG (ha : M.IsAcyclic) : (relabelG e M).IsAcyclic := by
  intro v hv
  have := TransGen.lift (vtxG e M).symm (fun a b hab =>
    (directedStepG_iff e M _ _).mp (by simpa using hab)) _ _ hv
  exact ha _ (by simpa using this)

end Relabel

section Fin

variable {D : Type*} [Fintype D] [DecidableEq D] {N : ℕ} (e : D ≃ Fin N)
  (M : DirectedMapWithMissing D)

theorem isSrc_relabelG_iff (v : MapVertex M) :
    IsSourceV (relabelG e M) (vtxG e M v) ↔ FaceShape.IsSrc M v := by
  unfold IsSourceV FaceShape.IsSrc
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨vtxG e M u, (directedStepG_iff e M u v).mpr hu⟩
  · rintro hn ⟨u', hu'⟩
    apply hn
    refine ⟨(vtxG e M).symm u', ?_⟩
    rw [← directedStepG_iff e M, Equiv.apply_symm_apply]
    exact hu'

theorem isSnk_relabelG_iff (v : MapVertex M) :
    IsSinkV (relabelG e M) (vtxG e M v) ↔ FaceShape.IsSnk M v := by
  unfold IsSinkV FaceShape.IsSnk
  constructor
  · rintro hn ⟨u, hu⟩
    exact hn ⟨vtxG e M u, (directedStepG_iff e M v u).mpr hu⟩
  · rintro hn ⟨u', hu'⟩
    apply hn
    refine ⟨(vtxG e M).symm u', ?_⟩
    rw [← directedStepG_iff e M, Equiv.apply_symm_apply]
    exact hu'

theorem leftLen_relabelG :
    leftLen (relabelG e M) = Nat.card {x : D // M.IsOuter x ∧ ¬ M.missing x ∧ M.tail x} := by
  unfold leftLen
  refine Nat.card_congr (e.symm.subtypeEquiv fun d => ?_)
  rw [← relabelG_isOuter e M (e.symm d)]
  simp [relabelG]

theorem rightLen_relabelG :
    rightLen (relabelG e M) = Nat.card {x : D // M.IsOuter x ∧ ¬ M.missing x ∧ ¬ M.tail x} := by
  unfold rightLen
  refine Nat.card_congr (e.symm.subtypeEquiv fun d => ?_)
  rw [← relabelG_isOuter e M (e.symm d)]
  simp [relabelG]

theorem isBipolar_relabelG (hnm : ∀ d, ¬ M.missing d) (hp : M.toCombinatorialMap.IsPlanar)
    (ha : M.IsAcyclic) (hsrc : ∃ v, FaceShape.IsSrc M v ∧ ∀ w, FaceShape.IsSrc M w → w = v)
    (hsnk : ∃ v, FaceShape.IsSnk M v ∧ ∀ w, FaceShape.IsSnk M w → w = v)
    (hso : ∀ v, FaceShape.IsSrc M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v)
    (hko : ∀ v, FaceShape.IsSnk M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v) :
    IsBipolar (relabelG e M) := by
  refine ⟨fun d => by simpa [relabelG] using hnm (e.symm d), isPlanar_relabelG e M hp,
    isAcyclic_relabelG e M ha, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, hu⟩ := hsrc
    refine ⟨vtxG e M v, (isSrc_relabelG_iff e M v).mpr hv, fun w hw => ?_⟩
    have := hu ((vtxG e M).symm w) ((isSrc_relabelG_iff e M _).mp (by simpa using hw))
    rw [← this]; simp
  · obtain ⟨v, hv, hu⟩ := hsnk
    refine ⟨vtxG e M v, (isSnk_relabelG_iff e M v).mpr hv, fun w hw => ?_⟩
    have := hu ((vtxG e M).symm w) ((isSnk_relabelG_iff e M _).mp (by simpa using hw))
    rw [← this]; simp
  · intro v hv
    have hv' : FaceShape.IsSrc M ((vtxG e M).symm v) :=
      (isSrc_relabelG_iff e M _).mp (by simpa using hv)
    obtain ⟨d, hd, hdv⟩ := hso _ hv'
    refine ⟨e d, (relabelG_isOuter e M d).mpr hd, ?_⟩
    rw [← vtxG_tail, hdv]; simp
  · intro v hv
    have hv' : FaceShape.IsSnk M ((vtxG e M).symm v) :=
      (isSnk_relabelG_iff e M _).mp (by simpa using hv)
    obtain ⟨d, hd, hdv⟩ := hko _ hv'
    refine ⟨e d, (relabelG_isOuter e M d).mpr hd, ?_⟩
    rw [← vtxG_tail, hdv]; simp

end Fin


end CutGlue

end BipolarBusemann

end
