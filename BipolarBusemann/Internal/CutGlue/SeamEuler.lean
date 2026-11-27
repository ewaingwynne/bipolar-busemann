/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamCount

/-!
# The glue of two maps along a seam (packet CG7, part 16): the Euler characteristic

`V ≥ V_A + V_B - (h + 1)`, `E = E_A + E_B - h`, `F ≥ F_A + F_B - 1`; hence, with the upper bound
`eulerChar_le_two_of_isConnected`, the glue of two planar maps is planar.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Relation

theorem numFaces_eq_ncard' {D : Type*} [Fintype D] [DecidableEq D] (M : CombinatorialMap D) :
    M.numFaces = (Set.univ : Set (CombinatorialMap.FaceQuotient M)).ncard := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  unfold CombinatorialMap.numFaces
  convert rfl

theorem numVertices_eq_ncard' {D : Type*} [Fintype D] [DecidableEq D] (M : CombinatorialMap D) :
    M.numVertices = (Set.univ : Set (CombinatorialMap.VertexQuotient M)).ncard := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  unfold CombinatorialMap.numVertices
  convert rfl

theorem numFaces_le_inner {N : ℕ} (M : DirectedMapWithMissing (Fin N)) :
    M.toCombinatorialMap.numFaces ≤
      (cycMeet M.toCombinatorialMap.faceSucc {d | ¬ M.IsOuter d}).ncard + 1 := by
  rw [numFaces_eq_ncard' M.toCombinatorialMap]
  have hsub : (Set.univ : Set (CombinatorialMap.FaceQuotient M.toCombinatorialMap)) ⊆
      cycMeet M.toCombinatorialMap.faceSucc {d | ¬ M.IsOuter d} ∪
        {Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.faceSucc) M.outer} := by
    intro q _
    induction q using Quotient.inductionOn with
    | _ d =>
      by_cases hd : M.IsOuter d
      · right
        exact (Quotient.sound hd).symm
      · left
        exact ⟨d, hd, rfl⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_singleton]

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B)

/-! ### Vertices -/

theorem numVertices_glue_ge :
    A.toCombinatorialMap.numVertices + B.toCombinatorialMap.numVertices ≤
      C.glueMap.toCombinatorialMap.numVertices + (C.h + 1) := by
  have hA : A.toCombinatorialMap.numVertices = (Set.range C.fV).ncard := by
    rw [Set.ncard_range_of_injective C.fV_injective, Nat.card_eq_fintype_card]
    unfold CombinatorialMap.numVertices; convert rfl
  have hB : B.toCombinatorialMap.numVertices = (Set.range C.gV).ncard := by
    rw [Set.ncard_range_of_injective C.gV_injective, Nat.card_eq_fintype_card]
    unfold CombinatorialMap.numVertices; convert rfl
  have hU : Set.range C.fV ∪ Set.range C.gV = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases C.vertex_cover v with ⟨u, hu⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨w, hw⟩
  have hI : (Set.range C.fV ∩ Set.range C.gV).ncard ≤ C.h + 1 := by
    have hsub : Set.range C.fV ∩ Set.range C.gV ⊆
        (fun i : Fin (C.h + 1) => C.fV (C.vA i)) '' Set.univ := by
      rintro v ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
      obtain ⟨i, hi, rfl, -⟩ := C.vertex_cross hw.symm
      exact ⟨⟨i, by omega⟩, trivial, rfl⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    simp
  have h1 := Set.ncard_union_add_ncard_inter (Set.range C.fV) (Set.range C.gV)
    (Set.toFinite _) (Set.toFinite _)
  rw [hU, ← numVertices_eq_ncard' C.glueMap.toCombinatorialMap] at h1
  rw [hA, hB]
  omega

/-! ### Faces -/

theorem outer_of_hasA {a : Fin NA} (h : C.hasA a) : A.IsOuter a := by
  obtain ⟨k, hk, rfl⟩ := h
  exact C.oA.trans (shape_sameCycle _ _ _)

theorem outer_aU (i : ℕ) : A.IsOuter (C.aU i) := C.oA.trans (shape_sameCycle _ _ _)

theorem outer_of_hasB {b : Fin NB} (h : C.hasB b) : B.IsOuter b := by
  obtain ⟨k, hk, rfl⟩ := h
  exact C.oB.trans (shape_sameCycle _ _ _)

theorem outer_bL (i : ℕ) : B.IsOuter (C.bL i) := C.oB.trans (shape_sameCycle _ _ _)

theorem isOuter_fA {a : Fin NA} : A.IsOuter (C.fA a) ↔ A.IsOuter a :=
  Equiv.Perm.sameCycle_apply_right

theorem isOuter_fB {b : Fin NB} : B.IsOuter (C.fB b) ↔ B.IsOuter b :=
  Equiv.Perm.sameCycle_apply_right

theorem phiP_iA_inner {a : Fin NA} (ha : ¬ A.IsOuter a) : C.phiP (C.iA a) = C.iA (C.fA a) := by
  have h1 : ¬ C.hasA a := fun h => ha (C.outer_of_hasA h)
  have h2 : a ≠ C.aU (C.ℓ - 1) := fun h => ha (h ▸ C.outer_aU _)
  have h3 : ¬ C.hasA (C.fA a) := fun h => ha (C.isOuter_fA.mp (C.outer_of_hasA h))
  rw [C.iA_of_not h1, C.iA_of_not h3]
  apply Subtype.ext
  change C.phiT (Sum.inl a) = Sum.inl (C.fA a)
  exact C.phiT_inl_of_ne h1 h2

theorem phiP_iB_inner {b : Fin NB} (hb : ¬ B.IsOuter b) : C.phiP (C.iB b) = C.iB (C.fB b) := by
  have h1 : ¬ C.hasB b := fun h => hb (C.outer_of_hasB h)
  have h2 : b ≠ C.bL (C.r - 1) := fun h => hb (h ▸ C.outer_bL _)
  have h3 : ¬ C.hasB (C.fB b) := fun h => hb (C.isOuter_fB.mp (C.outer_of_hasB h))
  rw [C.iB_of_not h1, C.iB_of_not h3]
  apply Subtype.ext
  change C.phiT (Sum.inr b) = Sum.inr (C.fB b)
  exact C.phiT_inr_of_ne h1 h2

theorem iA_ne_iB_inner {a : Fin NA} {b : Fin NB} (ha : ¬ A.IsOuter a) (hb : ¬ B.IsOuter b) :
    C.iA a ≠ C.iB b := by
  intro h
  have h1 : ¬ C.hasA a := fun h => ha (C.outer_of_hasA h)
  have h2 : ¬ C.hasB b := fun h => hb (C.outer_of_hasB h)
  rw [C.iA_of_not h1, C.iB_of_not h2] at h
  have := congrArg Subtype.val h
  cases this

theorem iA_outer_ne_inner {a : Fin NA} (ha : ¬ A.IsOuter a) :
    C.iA a ≠ C.ocyc 0 := by
  intro h
  rw [← C.outerD_eq] at h
  unfold outerD at h
  have h1 : ¬ C.hasA a := fun h => ha (C.outer_of_hasA h)
  rw [C.iA_of_not h1] at h
  have := congrArg Subtype.val h
  simp only [Sum.inl.injEq] at this
  exact ha (this ▸ C.oA)

theorem iB_outer_ne_inner {b : Fin NB} (hb : ¬ B.IsOuter b) :
    C.iB b ≠ C.ocyc 0 := by
  intro h
  rw [← C.outerD_eq] at h
  unfold outerD at h
  have h1 : ¬ C.hasB b := fun h => hb (C.outer_of_hasB h)
  rw [C.iB_of_not h1] at h
  have := congrArg Subtype.val h
  cases this

theorem numFaces_glue_eq : C.glueMap.toCombinatorialMap.numFaces =
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid C.phiP)) := by
  unfold CombinatorialMap.numFaces
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid C.glueMap.toCombinatorialMap.faceSucc)) = _
  rw [C.glueMap_faceSucc]

theorem numFaces_glue_ge :
    A.toCombinatorialMap.numFaces + B.toCombinatorialMap.numFaces ≤
      C.glueMap.toCombinatorialMap.numFaces + 1 := by
  set IA : Set (Fin NA) := {a | ¬ A.IsOuter a} with hIA
  set IB : Set (Fin NB) := {b | ¬ B.IsOuter b} with hIB
  set TA : Set C.Dart := C.iA '' IA with hTA
  set TB : Set C.Dart := C.iB '' IB with hTB
  have hinvA : ∀ x ∈ IA, A.toCombinatorialMap.faceSucc x ∈ IA := fun x hx =>
    fun h => hx (C.isOuter_fA.mp h)
  have hinvB : ∀ x ∈ IB, B.toCombinatorialMap.faceSucc x ∈ IB := fun x hx =>
    fun h => hx (C.isOuter_fB.mp h)
  have hmA : ∀ x ∈ IA, C.iA (A.toCombinatorialMap.faceSucc x) = C.phiP (C.iA x) := fun x hx =>
    (C.phiP_iA_inner hx).symm
  have hmB : ∀ x ∈ IB, C.iB (B.toCombinatorialMap.faceSucc x) = C.phiP (C.iB x) := fun x hx =>
    (C.phiP_iB_inner hx).symm
  have eA := ncard_cycMeet_eq A.toCombinatorialMap.faceSucc C.phiP C.iA C.iA_injective IA TA
    hinvA hmA rfl
  have eB := ncard_cycMeet_eq B.toCombinatorialMap.faceSucc C.phiP C.iB C.iB_injective IB TB
    hinvB hmB rfl
  have hTAinv : ∀ y ∈ TA, C.phiP y ∈ TA := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hinvA x hx, hmA x hx⟩
  have hTBinv : ∀ y ∈ TB, C.phiP y ∈ TB := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hinvB x hx, hmB x hx⟩
  set SA := cycMeet C.phiP TA with hSA
  set SB := cycMeet C.phiP TB with hSB
  set q0 : Quotient (Equiv.Perm.SameCycle.setoid C.phiP) :=
    Quotient.mk _ (C.ocyc 0) with hq0
  have dAB : Disjoint SA SB := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hc : C.phiP.SameCycle x y := (cyc_mk_eq_iff _ _ _).mp hxy.symm
    have hyA := mem_of_sameCycle_inv C.phiP TA hTAinv hx hc
    obtain ⟨a, ha, rfl⟩ := hyA
    obtain ⟨b, hb, hab⟩ := hy
    exact C.iA_ne_iB_inner ha hb hab.symm
  have dO : Disjoint (SA ∪ SB) {q0} := by
    refine Set.disjoint_left.mpr ?_
    rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hq
    · have hc : C.phiP.SameCycle x (C.ocyc 0) := (cyc_mk_eq_iff _ _ _).mp hq
      obtain ⟨a, ha, hao⟩ := mem_of_sameCycle_inv C.phiP TA hTAinv hx hc
      exact C.iA_outer_ne_inner ha hao
    · have hc : C.phiP.SameCycle x (C.ocyc 0) := (cyc_mk_eq_iff _ _ _).mp hq
      obtain ⟨b, hb, hbo⟩ := mem_of_sameCycle_inv C.phiP TB hTBinv hx hc
      exact C.iB_outer_ne_inner hb hbo
  have hfin : (SA ∪ SB ∪ {q0}).ncard = SA.ncard + SB.ncard + 1 := by
    rw [Set.ncard_union_eq dO (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq dAB (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
  have hle : (SA ∪ SB ∪ {q0}).ncard ≤
      (Set.univ : Set (Quotient (Equiv.Perm.SameCycle.setoid C.phiP))).ncard := by
    exact Set.ncard_le_ncard (Set.subset_univ _)
      (Set.toFinite (Set.univ : Set (Quotient (Equiv.Perm.SameCycle.setoid C.phiP))))
  have hF : (Set.univ : Set (Quotient (Equiv.Perm.SameCycle.setoid C.phiP))).ncard =
      C.glueMap.toCombinatorialMap.numFaces := by
    rw [C.numFaces_glue_eq, Set.ncard_univ]
  have h1 : A.toCombinatorialMap.numFaces ≤ (cycMeet A.toCombinatorialMap.faceSucc IA).ncard + 1 :=
    numFaces_le_inner A
  have h2 : B.toCombinatorialMap.numFaces ≤ (cycMeet B.toCombinatorialMap.faceSucc IB).ncard + 1 :=
    numFaces_le_inner B
  rw [hF] at hle
  omega

/-! ### Planarity -/

theorem planar_glue : C.glueMap.toCombinatorialMap.IsPlanar := by
  refine ⟨C.isConnected_glue, ?_⟩
  have hne : Nonempty C.Dart := ⟨C.iA C.yA⟩
  have hup := DirectedDistances.PlanarMap.eulerChar_le_two_of_isConnected
    C.glueMap.toCombinatorialMap C.isConnected_glue
  have hV := C.numVertices_glue_ge
  have hF := C.numFaces_glue_ge
  have hE := C.numEdges_glue
  have hcard := C.card_dart
  have hEA := A.toCombinatorialMap.two_mul_numEdges
  have hEB := B.toCombinatorialMap.two_mul_numEdges
  simp only [Fintype.card_fin] at hEA hEB
  have hχA := C.plA.2
  have hχB := C.plB.2
  unfold CombinatorialMap.eulerChar at hup hχA hχB ⊢
  omega

end SeamCfg

end CutGlue

end BipolarBusemann

end
