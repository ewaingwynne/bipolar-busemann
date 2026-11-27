/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.SeamGeodSeam
public import BipolarBusemann.Internal.CutGlue.SeamGlue
public import BipolarBusemann.Internal.CutGlue.SeamRestrict

/-!
# The distance of the glue (packet CG8, part 3)

Let `A` be of class `ML` and `B` of class `MR` for an extremal problem `X`, glued along a seam
`C : SeamCfg A B` of length `h`, and `e : C.Dart ≃ Fin N` a labelling of the glue darts.  Then

* `SeamCfg.glueAbs`: the glue is an instance of the abstract comparison `AbsGlue`;
* `SeamCfg.seamG`: the seam as a dart list of the relabelled glue; it is a dart path between the
  source and the sink (`seamG_path`);
* `SeamCfg.isXDPGeodesic_seamG`: the seam is an XDP geodesic of the glue, of length `h`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

namespace BipolarBusemann

namespace CutGlue

open CycleChanges Equiv Function Quiver

theorem nonempty_hom_iff {D : Type*} [Fintype D] [DecidableEq D] (M : DirectedMapWithMissing D)
    (u v : MapVertex M) : Nonempty (u ⟶ v) ↔ M.directedStep u v := by
  constructor
  · rintro ⟨⟨⟨d, hm, ht⟩, h1, h2⟩⟩
    exact ⟨d, hm, ht, h1, h2⟩
  · rintro ⟨d, hm, ht, h1, h2⟩
    exact ⟨⟨⟨d, hm, ht⟩, h1, h2⟩⟩

namespace SeamCfg

variable {NA NB : ℕ} {A : DirectedMapWithMissing (Fin NA)} {B : DirectedMapWithMissing (Fin NB)}
  (C : SeamCfg A B) {N : ℕ} (e : C.Dart ≃ Fin N)

theorem head_iA (a : Fin NA) :
    dartHeadVertex C.glueMap (C.iA a) = C.fV (dartHeadVertex A a) := by
  change Quotient.mk _ (C.glueMap.edgeInv (C.iA a)) = dartTailVertex C.glueMap (C.iA (C.gA a))
  rw [← C.alphaP_iA]
  rfl

theorem head_iB (b : Fin NB) :
    dartHeadVertex C.glueMap (C.iB b) = C.gV (dartHeadVertex B b) := by
  change Quotient.mk _ (C.glueMap.edgeInv (C.iB b)) = dartTailVertex C.glueMap (C.iB (C.gB b))
  rw [← C.alphaP_iB]
  rfl

/-- The vertex map of `A` into the vertices of the relabelled glue. -/
def fVe : MapVertex A → MapVertex (relabelG e C.glueMap) := fun x => vtxG e C.glueMap (C.fV x)

/-- The vertex map of `B` into the vertices of the relabelled glue. -/
def gVe : MapVertex B → MapVertex (relabelG e C.glueMap) := fun x => vtxG e C.glueMap (C.gV x)

theorem tail_eiA (a : Fin NA) :
    dartTailVertex (relabelG e C.glueMap) (e (C.iA a)) = C.fVe e (dartTailVertex A a) :=
  (vtxG_tail e C.glueMap _).symm.trans (congrArg _ (C.fV_tail a).symm)

theorem head_eiA (a : Fin NA) :
    dartHeadVertex (relabelG e C.glueMap) (e (C.iA a)) = C.fVe e (dartHeadVertex A a) :=
  (vtxG_head e C.glueMap _).symm.trans (congrArg _ ((C.head_iA a).symm ▸ rfl))

theorem tail_eiB (b : Fin NB) :
    dartTailVertex (relabelG e C.glueMap) (e (C.iB b)) = C.gVe e (dartTailVertex B b) :=
  (vtxG_tail e C.glueMap _).symm.trans (congrArg _ (C.gV_tail b).symm)

theorem head_eiB (b : Fin NB) :
    dartHeadVertex (relabelG e C.glueMap) (e (C.iB b)) = C.gVe e (dartHeadVertex B b) :=
  (vtxG_head e C.glueMap _).symm.trans (congrArg _ ((C.head_iB b).symm ▸ rfl))

theorem fVe_injective : Function.Injective (C.fVe e) :=
  fun _ _ h => C.fV_injective ((vtxG e C.glueMap).injective h)

theorem gVe_injective : Function.Injective (C.gVe e) :=
  fun _ _ h => C.gV_injective ((vtxG e C.glueMap).injective h)

/-- Lifting a dart path of `A` to the relabelled glue. -/
theorem isDartPathFromTo_eiA {x y : MapVertex A} {L : List (Fin NA)}
    (h : IsDartPathFromTo A x y L) :
    IsDartPathFromTo (relabelG e C.glueMap) (C.fVe e x) (C.fVe e y) (L.map fun a => e (C.iA a)) := by
  obtain ⟨⟨hp, hch⟩, hh, hl, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    refine ⟨?_, ?_⟩
    · exact fun hm => hm
    · show C.glueMap.tail (e.symm (e (C.iA a)))
      rw [Equiv.symm_apply_apply]
      exact (C.tailD_iA a).mpr (hp a ha).2
  · rw [List.isChain_map]
    refine hch.imp fun a b hab => ?_
    rw [relabelG_edgeInv, ← relabelG_vtx_rel e C.glueMap]
    change C.rotP.SameCycle (C.alphaP (C.iA a)) (C.iA b)
    rw [C.alphaP_iA]
    exact (C.sameCycle_iA_iff _ _).mpr hab
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hd)
    have : a ∈ L.head? := by
      cases L with
      | nil => simp at hd
      | cons a0 L' =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd ⊢
        exact C.iA_injective (e.injective (by simpa using hd))
    rw [C.tail_eiA, hh a this]
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_getLast? hd)
    have : a ∈ L.getLast? := by
      rw [List.getLast?_map] at hd
      cases hL : L.getLast? with
      | none => simp [hL] at hd
      | some a0 =>
        rw [hL] at hd
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hd
        have := C.iA_injective (e.injective (by simpa using hd))
        simp [this]
    rw [C.head_eiA, hl a this]
  · intro hL
    have : L = [] := by simpa using hL
    rw [hn this]

theorem isDartPathFromTo_eiB {x y : MapVertex B} {L : List (Fin NB)}
    (h : IsDartPathFromTo B x y L) :
    IsDartPathFromTo (relabelG e C.glueMap) (C.gVe e x) (C.gVe e y) (L.map fun a => e (C.iB a)) := by
  obtain ⟨⟨hp, hch⟩, hh, hl, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    refine ⟨?_, ?_⟩
    · exact fun hm => hm
    · show C.glueMap.tail (e.symm (e (C.iB a)))
      rw [Equiv.symm_apply_apply]
      exact (C.tailD_iB a).mpr (hp a ha).2
  · rw [List.isChain_map]
    refine hch.imp fun a b hab => ?_
    rw [relabelG_edgeInv, ← relabelG_vtx_rel e C.glueMap]
    change C.rotP.SameCycle (C.alphaP (C.iB a)) (C.iB b)
    rw [C.alphaP_iB]
    exact (C.sameCycle_iB_iff _ _).mpr hab
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hd)
    have : a ∈ L.head? := by
      cases L with
      | nil => simp at hd
      | cons a0 L' =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd ⊢
        exact C.iB_injective (e.injective (by simpa using hd))
    rw [C.tail_eiB, hh a this]
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_getLast? hd)
    have : a ∈ L.getLast? := by
      rw [List.getLast?_map] at hd
      cases hL : L.getLast? with
      | none => simp [hL] at hd
      | some a0 =>
        rw [hL] at hd
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hd
        have := C.iB_injective (e.injective (by simpa using hd))
        simp [this]
    rw [C.head_eiB, hl a this]
  · intro hL
    have : L = [] := by simpa using hL
    rw [hn this]

/-- The seam as a dart list of the relabelled glue. -/
def seamG : List (Fin N) := C.seamA.map fun a => e (C.iA a)

theorem length_seamG : (C.seamG e).length = C.h := by simp [seamG, seamA]

/-- The seam is a dart path from the source to the sink of the relabelled glue. -/
theorem seamG_path :
    IsDartPathFromTo (relabelG e C.glueMap) (C.fVe e (C.vA 0)) (C.fVe e (C.vA C.h)) (C.seamG e) :=
  C.isDartPathFromTo_eiA e C.seamA_path

theorem isSourceV_seam : IsSourceV (relabelG e C.glueMap) (C.fVe e (C.vA 0)) := by
  refine (isSrc_relabelG_iff e C.glueMap _).mpr ?_
  rw [C.vA_zero]
  exact C.isSrc_glue

theorem isSinkV_seam : IsSinkV (relabelG e C.glueMap) (C.fVe e (C.vA C.h)) := by
  refine (isSnk_relabelG_iff e C.glueMap _).mpr ?_
  rw [C.vA_h]
  exact C.isSnk_glue

variable (X : XDPKind)

/-- The glue as an instance of the abstract comparison, for `A` of class `ML` and `B` of class
`MR`. -/
def glueAbs (hA : IsBipolar A) (hB : IsBipolar B) (hML : IsMLRep X A) (hMR : IsMRRep X B) :
    AbsGlue X (MapVertex A) (MapVertex B) (MapVertex (relabelG e C.glueMap)) where
  f := C.fVe e
  g := C.gVe e
  f_inj := C.fVe_injective e
  g_inj := C.gVe_injective e
  f_edge x y hxy := by
    rw [nonempty_hom_iff] at hxy ⊢
    exact (directedStepG_iff e C.glueMap _ _).mpr (C.step_fV hxy)
  g_edge x y hxy := by
    rw [nonempty_hom_iff] at hxy ⊢
    exact (directedStepG_iff e C.glueMap _ _).mpr (C.step_gV hxy)
  step u v huv := by
    rw [nonempty_hom_iff] at huv
    obtain ⟨u0, rfl⟩ := (vtxG e C.glueMap).surjective u
    obtain ⟨v0, rfl⟩ := (vtxG e C.glueMap).surjective v
    rcases C.step_cases ((directedStepG_iff e C.glueMap _ _).mp huv) with
      ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
    · left
      exact ⟨x, y, (nonempty_hom_iff A x y).mpr hxy, congrArg _ hx, congrArg _ hy⟩
    · right
      exact ⟨x, y, (nonempty_hom_iff B x y).mpr hxy, congrArg _ hx, congrArg _ hy⟩
  cover w := by
    obtain ⟨w0, rfl⟩ := (vtxG e C.glueMap).surjective w
    rcases C.vertex_cover w0 with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  h := C.h
  pA := C.vA
  pB := C.vB
  cross x y hxy := C.vertex_cross ((vtxG e C.glueMap).injective hxy)
  seam i hi := congrArg _ (C.fV_seam hi)
  reachA_s x := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic A hA.acyclic)
    (reachable_from_source hA C.vA_zero_isSource x)
  reachA_t x := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic A hA.acyclic)
    (reachable_to_sink hA C.vA_h_isSink x)
  seamA_s i hi := by
    obtain ⟨P, hP, -, hmem⟩ := hML
    have hg : IsXDPGeodesic A X ((List.range C.h).map fun t => C.gA (C.aL (C.h - 1 - t))) := by
      have := C.seamA_eq hA hP hmem
      unfold seamA at this
      rw [this]; exact hP
    exact (seq_prefix hA _ C.vA C.h (fun _ ht => ⟨C.nmA _, C.tail_gA_aL (by omega)⟩)
      (fun _ ht => C.tail_seamA ht) (fun _ ht => C.head_seamA ht) hg C.vA_zero_isSource
      C.vA_h_isSink hi).1
  seamA_t i hi := by
    obtain ⟨P, hP, -, hmem⟩ := hML
    have hg : IsXDPGeodesic A X ((List.range C.h).map fun t => C.gA (C.aL (C.h - 1 - t))) := by
      have := C.seamA_eq hA hP hmem
      unfold seamA at this
      rw [this]; exact hP
    exact (seq_prefix hA _ C.vA C.h (fun _ ht => ⟨C.nmA _, C.tail_gA_aL (by omega)⟩)
      (fun _ ht => C.tail_seamA ht) (fun _ ht => C.head_seamA ht) hg C.vA_zero_isSource
      C.vA_h_isSink hi).2
  reachB_s x := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic B hB.acyclic)
    (reachable_from_source hB C.vB_zero_isSource x)
  reachB_t x := exists_extremalPath X (DirectedDistances.PlanarMap.mapQuiver_acyclic B hB.acyclic)
    (reachable_to_sink hB C.vB_h_isSink x)
  seamB_s i hi := by
    obtain ⟨P, hP, hmem⟩ := hMR
    have hg : IsXDPGeodesic B X ((List.range C.h).map C.bU) := by
      have := C.seamB_eq hB hP hmem
      unfold seamB at this
      rw [this]; exact hP
    exact (seq_prefix hB _ C.vB C.h (fun _ ht => ⟨C.nmB _, C.tail_bU ht⟩)
      (fun _ ht => C.tail_seamB ht) (fun _ ht => C.head_seamB ht) hg C.vB_zero_isSource
      C.vB_h_isSink hi).1
  seamB_t i hi := by
    obtain ⟨P, hP, hmem⟩ := hMR
    have hg : IsXDPGeodesic B X ((List.range C.h).map C.bU) := by
      have := C.seamB_eq hB hP hmem
      unfold seamB at this
      rw [this]; exact hP
    exact (seq_prefix hB _ C.vB C.h (fun _ ht => ⟨C.nmB _, C.tail_bU ht⟩)
      (fun _ ht => C.tail_seamB ht) (fun _ ht => C.head_seamB ht) hg C.vB_zero_isSource
      C.vB_h_isSink hi).2

/-- **CG8, distance.** The seam is an XDP geodesic of the glue, of length `h`. -/
theorem isXDPGeodesic_seamG (hA : IsBipolar A) (hB : IsBipolar B) (hML : IsMLRep X A)
    (hMR : IsMRRep X B) : IsXDPGeodesic (relabelG e C.glueMap) X (C.seamG e) := by
  obtain ⟨q, hq, hl⟩ := (C.glueAbs e X hA hB hML hMR).ext_seam
  refine ⟨C.fVe e (C.vA 0), C.fVe e (C.vA C.h), C.isSourceV_seam e, C.isSinkV_seam e,
    C.seamG_path e, ?_⟩
  rw [C.length_seamG]
  have := (dist_eq_iff_extremal X q).mpr hq
  have hl' : q.length = C.h := hl
  rw [hl'] at this
  exact this

end SeamCfg

end CutGlue

end BipolarBusemann

end
