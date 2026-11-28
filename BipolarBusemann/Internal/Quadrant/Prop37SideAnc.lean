/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideDef
public import BipolarBusemann.Internal.Quadrant.Prop37SideVert

/-!
# Prop 3.7, geometry, step 9: ancestors in the side of the bead (packet G5b; S37.6)

Setting (`SideSetup`): a cut stage `m`, a bead `M` with `K : KIso (stageN ζ m) M`, a dart path `g` of `M`
whose old edges are those of the infinite path `P`, and a restriction `Ml` of `M` (`ι`) to the closed side
`SideDarts M g side`.  `Φ u = vid (vmap u)` is the vertex id of a vertex of `Ml`.

* `eid_mem_iff_range`: `eid K d ∈ SideEdgesHalf ζ P side ↔ d ∈ range ι`;
* `fwd_ends_side`: for a forward dart `d'` of `Ml`, the ids of its ends in `M_{0,∞}`;
* `anc_iff`: `a ⇝ u` in `Ml` iff `Φ a ⇝ Φ u` by edges of the side in `M_{0,∞}`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step} {m N Nl : ℕ} {M : DirectedMapWithMissing (Fin N)}
  {Ml : DirectedMapWithMissing (Fin Nl)} {ι : Fin Nl ↪ Fin N}

/-- The vertex id of a vertex of the restriction. -/
def phiV (K : KIso (stageN ζ m) M) (hR : IsRestriction M Ml ι) (u : MapVertex Ml) : ℕ :=
  vid (KState.good_stageN ζ m) K (vmap hR u)

theorem phiV_injective (K : KIso (stageN ζ m) M) (hR : IsRestriction M Ml ι) :
    Function.Injective (phiV K hR) := fun a b h =>
  vmap_injective hR (vid_inj (KState.good_stageN ζ m) K h)

theorem eid_mem_iff_range (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (hB : ζ ∈ quadB (m + 1)) (K : KIso (stageN ζ m) M) (hm : ∀ d, ¬ M.missing d)
    {g : List (Fin N)} (hgt : ∀ d ∈ g, M.tail d) {P : Set ℕ}
    (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid K d = e)) (side : Bool)
    (hr : Set.range ι = SideDarts M g side) (d : Fin N) :
    eid K d ∈ SideEdgesHalf ζ P side ↔ d ∈ Set.range ι := by
  rw [eid_mem_sideEdges_iff hL hA hB K hm hgt hP, hr]

/-- The ids of the ends of the edge of a forward dart of the restriction. -/
theorem fwd_ends_side (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (K : KIso (stageN ζ m) M)
    (hR : IsRestriction M Ml ι) {d : Fin Nl} (ht : Ml.tail d) :
    edgeEnd ζ (eid K (ι d)) false = some (phiV K hR (dartTailVertex Ml d)) ∧
      edgeEnd ζ (eid K (ι d)) true = some (phiV K hR (dartHeadVertex Ml d)) := by
  have htM : M.tail (ι d) := (hR.2.2.2 d).mp ht
  have hev : (K.e (ι d)).1 % 2 = 0 := by
    have := (K.tail (ι d)).mp htM
    exact ((KState.presentFwd_iff (K.e (ι d)).2).mp this).1
  have hlt := (K.e (ι d)).2
  have hE : (K.e (ι d)).1 / 2 < (stageN ζ m).E.length := by omega
  have h2 : (K.e (ι d)).1 = 2 * ((K.e (ι d)).1 / 2) := by omega
  refine ⟨?_, ?_⟩
  · rw [phiV, vmap_tail, vid_tail, h2, KState.vt_fwd]
    unfold eid
    rw [edgeEnd_tail_eq ζ hE]
  · rw [phiV, vmap_head, vid_head, h2, KState.en_fwd]
    unfold eid
    rw [edgeEnd_head_eq ζ hE]

theorem isActive_of_lt (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) {e : ℕ}
    (he : e < (stageN ζ m).E.length) : IsActiveEdge ζ e :=
  ((lemma_3_8_second hL hA).2.2.2.2.1 e he).2

theorem tail_of_dartSide_false (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1))
    (K : KIso (stageN ζ m) M) {d : Fin N} (hd : dartSide K d = false) : M.tail d := by
  have hlt := (K.e d).2
  have hE : (K.e d).1 / 2 < (stageN ζ m).E.length := by omega
  have hev : (K.e d).1 % 2 = 0 := by
    unfold dartSide at hd
    simpa using hd
  have hpres := ((lemma_3_8_second hL hA).2.2.2.2.1 _ hE).1
  refine (K.tail d).mpr ((KState.presentFwd_iff (K.e d).2).mpr ⟨hev, ?_⟩)
  rw [hpres]

/-- **Ancestors in the side.** -/
theorem anc_iff (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) {M : DirectedMapWithMissing (Fin N)}
    (K : KIso (stageN ζ m) M) (hm : ∀ d, ¬ M.missing d) {g : List (Fin N)} (hgt : ∀ d ∈ g, M.tail d)
    {P : Set ℕ} (hP : ∀ e, e < m + 1 → (e ∈ P ↔ ∃ d ∈ g, eid K d = e)) (side : Bool)
    {Nl : ℕ} {Ml : DirectedMapWithMissing (Fin Nl)} {ι : Fin Nl ↪ Fin N}
    (hR : IsRestriction M Ml ι) (hr : Set.range ι = SideDarts M g side) (a' u' : MapVertex Ml) :
    Relation.ReflTransGen (ancF Ml) a' u' ↔
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ P side)) (phiV K hR a') (phiV K hR u') := by
  have hE := E_length_at_cut hg.1 hc.1
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨d, ht, hmiss, rfl, rfl⟩ := hstep
      refine ih.tail ⟨eid K (ι d), ?_, ?_, (fwd_ends_side hg.1 hc.1 K hR ht).1, (fwd_ends_side hg.1 hc.1 K hR ht).2⟩
      · exact (eid_mem_iff_range hg.1 hc.1 hc.2 K hm hgt hP side hr _).mpr ⟨d, rfl⟩
      · exact isActive_of_lt hg.1 hc.1 (by have := eid_lt K hg.1 hc.1 (ι d); omega)
  · intro h
    have key : ∀ a, Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ P side)) a (phiV K hR u') →
        ∃ a', phiV K hR a' = a ∧ Relation.ReflTransGen (ancF Ml) a' u' := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨u', rfl, Relation.ReflTransGen.refl⟩
      | head hstep hrest ih =>
        rename_i a c
        obtain ⟨c', hc', hanc⟩ := ih
        obtain ⟨e, heS, hact, h1, h2⟩ := hstep
        have hu : phiV K hR u' < (stageN ζ m).nv := vid_lt K _
        have hcl : c < (stageN ζ m).nv := ancestor_lt hg hc hrest hu
        have hal : a < (stageN ζ m).nv :=
          ancestor_lt hg hc (Relation.ReflTransGen.head ⟨e, heS, hact, h1, h2⟩ hrest) hu
        have hel := edge_lt_of_ends_lt hg hc hact h1 h2 hal hcl
        obtain ⟨d, hde, hds⟩ := exists_dart_of_edge K (show e < (stageN ζ m).E.length by omega) false
        have hdr : d ∈ Set.range ι :=
          (eid_mem_iff_range hg.1 hc.1 hc.2 K hm hgt hP side hr d).mp (by rw [hde]; exact heS)
        obtain ⟨d', rfl⟩ := hdr
        have htl : Ml.tail d' := (hR.2.2.2 d').mpr (tail_of_dartSide_false hg.1 hc.1 K hds)
        obtain ⟨f1, f2⟩ := fwd_ends_side hg.1 hc.1 K hR htl
        rw [hde] at f1 f2
        have ea : phiV K hR (dartTailVertex Ml d') = a := by
          rw [h1] at f1; exact (Option.some.inj f1).symm
        have ec : phiV K hR (dartHeadVertex Ml d') = c := by
          rw [h2] at f2; exact (Option.some.inj f2).symm
        have hh : dartHeadVertex Ml d' = c' := phiV_injective K hR (ec.trans hc'.symm)
        refine ⟨dartTailVertex Ml d', ea, ?_⟩
        refine Relation.ReflTransGen.head ⟨d', htl, fun hmiss => hm _ ((hR.2.2.1 d').mp hmiss), rfl, hh⟩ hanc
    obtain ⟨a'', ha'', hanc⟩ := key _ h
    have : a'' = a' := phiV_injective K hR ha''
    rw [← this]; exact hanc

end BipolarBusemann.Internal.Quadrant

end
