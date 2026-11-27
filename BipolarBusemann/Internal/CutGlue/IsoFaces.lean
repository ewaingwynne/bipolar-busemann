/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Frozen.Geodesic.LeftFaces
public import BipolarBusemann.Frozen.Geodesic.RightFaces

/-!
# `DIso` transport of faces and of the two sides of a path (packet CG0, part 2)

`faceEquiv h : MapFace M ≃ MapFace M'` and the iff-statements for `IsOuterFace`, `FaceAdj`,
`LeftFaces`, `RightFaces`, `SideDarts`, `IsDartPath`, `IsDartPathFromTo` and `IsSimplePath`,
the path being mapped by `List.map h.e`.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace BipolarBusemann

namespace CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

/-- The face bijection induced by an isomorphism. -/
def faceEquiv (h : DIso M M') : MapFace M ≃ MapFace M' :=
  Quotient.congr h.e (fun a b => face_rel h a b)

@[simp] theorem faceEquiv_faceOf (h : DIso M M') (d : Fin N) :
    faceEquiv h (faceOf M d) = faceOf M' (h.e d) := rfl

theorem faceOf_eq_iff (d d' : Fin N) :
    faceOf M d = faceOf M d' ↔ M.toCombinatorialMap.faceSucc.SameCycle d d' :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid _)

theorem isOuterFace_faceOf_iff (d : Fin N) : IsOuterFace M (faceOf M d) ↔ M.IsOuter d := by
  constructor
  · rintro ⟨d0, h0, ho⟩
    exact ho.trans ((faceOf_eq_iff d0 d).mp h0)
  · intro ho
    exact ⟨d, rfl, ho⟩

theorem isOuterFace_iff (h : DIso M M') (q : MapFace M) :
    IsOuterFace M' (faceEquiv h q) ↔ IsOuterFace M q := by
  induction q using Quotient.inductionOn with
  | _ d =>
    change IsOuterFace M' (faceOf M' (h.e d)) ↔ IsOuterFace M (faceOf M d)
    rw [isOuterFace_faceOf_iff, isOuterFace_faceOf_iff]
    exact (h.outer d).symm

theorem reflTransGen_equiv_iff {α β : Type*} (f : α ≃ β) {r : α → α → Prop} {r' : β → β → Prop}
    (hr : ∀ a b, r a b ↔ r' (f a) (f b)) {a b : α} :
    Relation.ReflTransGen r a b ↔ Relation.ReflTransGen r' (f a) (f b) := by
  refine ⟨fun hab => hab.lift f (fun x y hxy => (hr x y).mp hxy), fun hab => ?_⟩
  have h2 : Relation.ReflTransGen r (f.symm (f a)) (f.symm (f b)) :=
    hab.lift f.symm (fun x y hxy => (hr (f.symm x) (f.symm y)).mpr (by simpa using hxy))
  simpa using h2

theorem faceAdj_iff (h : DIso M M') (P : List (Fin N)) (q q' : MapFace M) :
    FaceAdj M' (P.map h.e) (faceEquiv h q) (faceEquiv h q') ↔ FaceAdj M P q q' := by
  induction q using Quotient.inductionOn with
  | _ a =>
  induction q' using Quotient.inductionOn with
  | _ b =>
  constructor
  · rintro ⟨d', h1, h2, h3, h4, h5, h6⟩
    refine ⟨h.e.symm d', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply (faceEquiv h).injective
      rw [faceEquiv_faceOf]; simpa using h1
    · apply (faceEquiv h).injective
      rw [faceEquiv_faceOf, h.edgeInv]; simpa using h2
    · exact fun ho => h3 ((isOuterFace_iff h _).mpr ho)
    · exact fun ho => h4 ((isOuterFace_iff h _).mpr ho)
    · intro hm; apply h5
      exact List.mem_map.mpr ⟨_, hm, by simp⟩
    · intro hm; apply h6
      refine List.mem_map.mpr ⟨_, hm, ?_⟩
      rw [h.edgeInv]; simp
  · rintro ⟨d, h1, h2, h3, h4, h5, h6⟩
    refine ⟨h.e d, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1]; rfl
    · rw [← h2, ← h.edgeInv]; rfl
    · rw [← h1] at h3 ⊢
      exact fun ho => h3 ((isOuterFace_iff h _).mp ho)
    · rw [← h2] at h4 ⊢
      exact fun ho => h4 ((isOuterFace_iff h _).mp ho)
    · intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      exact h5 (h.e.injective hxe ▸ hx)
    · intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      rw [← h.edgeInv] at hxe
      exact h6 (h.e.injective hxe ▸ hx)

theorem reflTransGen_faceAdj_iff (h : DIso M M') (P : List (Fin N)) (q q' : MapFace M) :
    Relation.ReflTransGen (FaceAdj M' (P.map h.e)) (faceEquiv h q) (faceEquiv h q') ↔
      Relation.ReflTransGen (FaceAdj M P) q q' :=
  (reflTransGen_equiv_iff (faceEquiv h) (fun a b => (faceAdj_iff h P a b).symm)).symm

theorem mem_leftFaces_iff (h : DIso M M') (P : List (Fin N)) (q : MapFace M) :
    faceEquiv h q ∈ LeftFaces M' (P.map h.e) ↔ q ∈ LeftFaces M P := by
  unfold LeftFaces
  simp only [Set.mem_ofPred_eq, isOuterFace_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨d', hd', hr⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    refine ⟨d, hd, ?_⟩
    exact (reflTransGen_faceAdj_iff h P _ _).mp hr
  · rintro ⟨d, hd, hr⟩
    exact ⟨h.e d, List.mem_map.mpr ⟨d, hd, rfl⟩, (reflTransGen_faceAdj_iff h P _ _).mpr hr⟩

theorem mem_rightFaces_iff (h : DIso M M') (P : List (Fin N)) (q : MapFace M) :
    faceEquiv h q ∈ RightFaces M' (P.map h.e) ↔ q ∈ RightFaces M P := by
  unfold RightFaces
  simp only [Set.mem_ofPred_eq, isOuterFace_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨d', hd', hr⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    refine ⟨d, hd, ?_⟩
    have h3 : faceOf M' (M'.edgeInv (h.e d)) = faceEquiv h (faceOf M (M.edgeInv d)) := by
      rw [faceEquiv_faceOf, h.edgeInv]
    rw [h3] at hr
    exact (reflTransGen_faceAdj_iff h P (faceOf M (M.edgeInv d)) q).mp hr
  · rintro ⟨d, hd, hr⟩
    refine ⟨h.e d, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
    have := (reflTransGen_faceAdj_iff h P (faceOf M (M.edgeInv d)) q).mpr hr
    rw [faceEquiv_faceOf, h.edgeInv] at this
    exact this

theorem mem_sideDarts_iff (h : DIso M M') (P : List (Fin N)) (left : Bool) (d : Fin N) :
    h.e d ∈ SideDarts M' (P.map h.e) left ↔ d ∈ SideDarts M P left := by
  have hq : ∀ q : MapFace M, faceEquiv h q ∈ (if left then LeftFaces M' (P.map h.e)
      else RightFaces M' (P.map h.e)) ↔ q ∈ (if left then LeftFaces M P else RightFaces M P) := by
    intro q
    cases left
    · exact mem_rightFaces_iff h P q
    · exact mem_leftFaces_iff h P q
  unfold SideDarts
  simp only [Set.mem_ofPred_eq]
  have hP : ∀ x, h.e x ∈ P.map h.e ↔ x ∈ P := fun x => List.mem_map_of_injective h.e.injective
  rw [hP, ← h.edgeInv, hP]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨q', hq', d', hd', hd⟩
    obtain ⟨q, rfl⟩ := (faceEquiv h).surjective q'
    obtain ⟨x, rfl⟩ := h.e.surjective d'
    refine ⟨q, (hq q).mp hq', x, ?_, ?_⟩
    · apply (faceEquiv h).injective
      exact hd'
    · rcases hd with hd | hd
      · exact Or.inl (h.e.injective hd)
      · right; apply h.e.injective; rw [h.edgeInv]; exact hd
  · rintro ⟨q, hq', d', hd', hd⟩
    refine ⟨faceEquiv h q, (hq q).mpr hq', h.e d', by rw [← hd']; rfl, ?_⟩
    rcases hd with hd | hd
    · exact Or.inl (by rw [hd])
    · right; rw [hd, h.edgeInv]

theorem isDartPath_iff (h : DIso M M') (P : List (Fin N)) :
    IsDartPath M' (P.map h.e) ↔ IsDartPath M P := by
  unfold IsDartPath
  refine and_congr ?_ ?_
  · constructor
    · intro hp d hd
      have := hp (h.e d) (List.mem_map_of_injective h.e.injective |>.mpr hd)
      exact ⟨fun hm => this.1 ((h.missing d).mp hm), (h.tail d).mpr this.2⟩
    · intro hp d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
      exact ⟨fun hm => (hp d hd).1 ((h.missing d).mpr hm), (h.tail d).mp (hp d hd).2⟩
  · rw [List.isChain_map]
    have hR : ∀ a b, M'.rot.SameCycle (M'.edgeInv (h.e a)) (h.e b) ↔
        M.rot.SameCycle (M.edgeInv a) b := fun a b => by
      rw [← h.edgeInv, ← vtx_rel h]
    exact ⟨fun hc => hc.imp (fun a b => (hR a b).mp), fun hc => hc.imp (fun a b => (hR a b).mpr)⟩

theorem isDartPathFromTo_iff (h : DIso M M') (s t : MapVertex M) (P : List (Fin N)) :
    IsDartPathFromTo M' (vtxEquiv h s) (vtxEquiv h t) (P.map h.e) ↔ IsDartPathFromTo M s t P := by
  unfold IsDartPathFromTo
  rw [isDartPath_iff]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · cases P with
    | nil => simp
    | cons a l =>
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq']
      rw [← vtxEquiv_tail]
      exact (vtxEquiv h).apply_eq_iff_eq
  · cases hP : P.getLast? with
    | none =>
      have : P = [] := List.getLast?_eq_none_iff.mp hP
      subst this; simp
    | some a =>
      have : (P.map h.e).getLast? = some (h.e a) := by
        rw [List.getLast?_map, hP]; rfl
      rw [this]
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      rw [← vtxEquiv_head]
      exact (vtxEquiv h).apply_eq_iff_eq
  · simp only [List.map_eq_nil_iff]
    exact imp_congr_right fun _ => (vtxEquiv h).apply_eq_iff_eq

theorem isSimplePath_iff (h : DIso M M') (P : List (Fin N)) :
    IsSimplePath M' (P.map h.e) ↔ IsSimplePath M P := by
  unfold IsSimplePath
  rw [isDartPath_iff]
  refine and_congr Iff.rfl ?_
  have : (P.map h.e).map (dartTailVertex M') ++ ((P.map h.e).getLast?.map (dartHeadVertex M')).toList
      = (P.map (dartTailVertex M) ++ (P.getLast?.map (dartHeadVertex M)).toList).map
        (vtxEquiv h) := by
    simp only [List.map_append, List.map_map, List.getLast?_map]
    congr 1
    cases P.getLast? <;> simp
  rw [this, List.nodup_map_iff (vtxEquiv h).injective]

end CutGlue

end BipolarBusemann
