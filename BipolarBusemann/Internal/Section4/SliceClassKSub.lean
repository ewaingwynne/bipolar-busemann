module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceClassRestr
public import BipolarBusemann.Internal.Section4.SliceClassStage
public import BipolarBusemann.Internal.Quadrant.Prop37SideKSub
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStep
public import BipolarBusemann.Internal.KMSW.KMapPlanar
public import BipolarBusemann.Internal.CutGlue.RestrictLemmas

/-!
# Finite restrictions of a stage (packet B8b, `sliceG` class existence, part 2)

* `isAcyclic_of_restriction`: a restriction of an acyclic map is acyclic;
* `ksubDM_univ_of_kiso`: a map `KIso` to a good state is its `KSubDM` for all edges;
* `exists_ksub_restriction`: for a good state `s` and a set `D` of edge ids, a restriction of `kmap s` to
  the darts with edge id in `D` is a `KSubDM` of `s` for `D` (this is where the generalisation of
  `exists_restriction` to maps with missing edges is used);
* `ofRel_isSome_of_restriction`: class existence for the eventual restrictions, from the planarity of one
  restriction (conditional helper: planarity is a hypothesis).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState DirectedDistances.PlanarMap CutGlue

section Acyclic

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

/-- **A restriction of an acyclic map is acyclic.** -/
theorem isAcyclic_of_restriction (hA : M.IsAcyclic) (h : IsRestriction M M' ι) : M'.IsAcyclic := by
  classical
  let f : CombinatorialMap.VertexQuotient M'.toCombinatorialMap →
      CombinatorialMap.VertexQuotient M.toCombinatorialMap :=
    Quotient.lift (fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) (ι a))
      (fun a b hab => Quotient.sound (restr_sameCycle_of h hab))
  have hstep : ∀ v w, M'.directedStep v w → M.directedStep (f v) (f w) := by
    intro v w ⟨d, hd1, hd2, hv, hw⟩
    refine ⟨ι d, fun hm => hd1 ((h.2.2.1 d).2 hm), (h.2.2.2 d).1 hd2, ?_, ?_⟩
    · rw [← hv]; rfl
    · rw [← hw]
      show _ = Quotient.mk _ (ι (M'.edgeInv d))
      rw [h.1]
  intro v hv
  exact hA (f v) (Relation.TransGen.lift f (fun a b hab => hstep a b hab) v v hv)

end Acyclic

section KSubUniv

variable {s : KState}

/-- **A map `KIso` to a good state is its `KSubDM` for all edges.** -/
def ksubUniv (hs : Good s) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso s M) {o : ℕ} (ho : (K.e M.outer).1 = o) :
    KSubDM s Set.univ ∅ o M := by
  have hiff : ∀ d : ℕ, d < 2 * s.E.length ↔ (d < 2 * s.E.length ∧ d / 2 ∈ (Set.univ : Set ℕ)) :=
    fun d => by simp
  let e : Fin N ≃ {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ (Set.univ : Set ℕ)} :=
    K.e.trans (Equiv.subtypeEquivRight hiff)
  have hev : ∀ x, (e x).1 = (K.e x).1 := fun x => rfl
  have hdm : ∀ x, (K.e x).1 < 2 * s.E.length := fun x => (K.e x).2
  refine ⟨e, fun x => by rw [hev, hev]; exact K.edgeInv x, ?_, ?_, ?_, by rw [hev]; exact ho⟩
  · intro x
    set g := M.toCombinatorialMap.faceSucc.symm x with hg
    have hgx : M.toCombinatorialMap.faceSucc g = x := by simp [hg]
    have h1 := K.phi g
    rw [hgx] at h1
    have hl : s.leftNb (K.e x).1 = some (K.e (M.rot x)).1 := by
      have := leftNb_of_phi hs (g := (K.e g).1) (by have := hdm g; omega) h1
      rw [this, Thm25.rot_eq M.toCombinatorialMap x, K.edgeInv g]
    refine ⟨1, one_pos, by rw [hev, hev]; simpa [rotIter?] using hl, ?_⟩
    intro j hj hj1
    omega
  · intro x
    rw [hev, K.missing x]
    simp
  · intro x
    rw [hev, K.tail x, presentFwd_iff (hdm x)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hm => ?_⟩
      have := (K.missing x).1 hm
      rw [missing_iff (hdm x), h2] at this
      exact absurd this (by simp)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hne
      apply h2
      rw [K.missing x, missing_iff (hdm x)]
      simpa using hne

theorem ksubUniv_val (hs : Good s) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (K : KIso s M) {o : ℕ} (ho : (K.e M.outer).1 = o) (x : Fin N) :
    ((ksubUniv hs K ho).e x).1 = (K.e x).1 := rfl

end KSubUniv

section Restrict

variable {s : KState}

/-- The darts of a state whose edge id lies in `D`. -/
def dartSet (s : KState) (D : Set ℕ) : Set (Fin (2 * s.E.length)) := {x | x.1 / 2 ∈ D}

theorem dartSet_edgeInv (hs : Good s) (D : Set ℕ) :
    ∀ x ∈ dartSet s D, (kmap s hs).edgeInv x ∈ dartSet s D := by
  intro x hx
  show ((alphaPerm s.E.length) x).1 / 2 ∈ D
  rw [alphaPerm_val, xor1_div]
  exact hx

/-- The restriction of the stage map `kmap s` to the darts with edge id in `D`, with marked dart `o`. -/
def stageRestr (hs : Good s) (D : Set ℕ) (o : ℕ) (hoS : o < 2 * s.E.length ∧ o / 2 ∈ D)
    (hout : MissingOuterS (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2) :
    DirectedMapWithMissing (Fin (restrictSize (dartSet s D))) :=
  restrictMapM (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2 hout

/-- **The restriction of the stage map to a set of edges is a `KSubDM` of the state** (this is where the
generalisation of `exists_restriction` to maps with missing edges is used).  The hypothesis `hout` of
`stageRestr` says that the missing edges of the edge set lie on the external face of the restriction. -/
theorem stageRestr_ksub (hs : Good s) (D : Set ℕ) (o : ℕ) (hoS : o < 2 * s.E.length ∧ o / 2 ∈ D)
    (hout : MissingOuterS (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2) :
    Nonempty (KSubDM s D ∅ o (stageRestr hs D o hoS hout)) := by
  have hR := isRestriction_restrictMapM (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩
    hoS.2 hout
  let K1 := ksubUniv hs (kiso s hs) (o := (kmap s hs).outer.1) rfl
  refine Internal.Quadrant.ksubDM_comp hR K1 (Set.subset_univ _) ?_ ?_
  · intro x
    rw [range_restrictEmb]
    exact Iff.rfl
  · have h : restrictEmb (dartSet s D) (restrictMapM (kmap s hs) (dartSet s D)
        (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2 hout).outer = ⟨o, hoS.1⟩ := by
      simp [restrictMapM, restrictEmb_apply]
    rw [h]
    exact rfl

/-- The restriction of the (acyclic) stage map is acyclic. -/
theorem stageRestr_acyclic (hs : Good s) (D : Set ℕ) (o : ℕ) (hoS : o < 2 * s.E.length ∧ o / 2 ∈ D)
    (hout : MissingOuterS (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2) :
    (stageRestr hs D o hoS hout).IsAcyclic :=
  isAcyclic_of_restriction (kmap_isAcyclic hs)
    (isRestriction_restrictMapM (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2 hout)

end Restrict

end BipolarBusemann.Internal.Section4

end
