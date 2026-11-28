/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.Prop37SideDet
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab6

/-!
# Prop 3.7, the side piece of a bead (packet G6b; G1)

`BeadPiece ζ X q side m`: the finite data of a cut stage `m` of a good sample path: a bipolar map `M`
with `KIso (stageN ζ m) M`, the finite geodesic `g` of the `q`-most geodesic `p`, and the piece `Ml`
(restriction to the closed `side` of `g`).  `BeadPiece.exists` constructs it.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.CutGlue BipolarBusemann.FinGeod

variable {ζ : ℕ → Step}

/-- The finite data of a cut stage: the bead, the finite geodesic and the side piece. -/
structure BeadPiece (ζ : ℕ → Step) (X : XDPKind) (q side : Bool) (m : ℕ) where
  N : ℕ
  M : DirectedMapWithMissing (Fin N)
  K : KIso (stageN ζ m) M
  hb : IsBipolar M
  g : List (Fin N)
  p : ℕ → ℕ
  hqg : qGeod q X ζ 0 = some p
  hgt : ∀ d ∈ g, M.tail d
  hSS : IsSSPath M g
  hP : ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, eid K d = e)
  hmap : g.map (eid K) = (List.range g.length).map p
  Nl : ℕ
  Ml : DirectedMapWithMissing (Fin Nl)
  ι : Fin Nl ↪ Fin N
  hR : IsRestriction M Ml ι
  hr : Set.range ι = SideDarts M g side
  hbl : IsBipolar Ml
  hF1 : ∀ d', Ml.IsOuter d' ↔
    (if side then ι d' ∈ M.ulDarts ∨ M.edgeInv (ι d') ∈ g else ι d' ∈ M.lrDarts ∨ ι d' ∈ g)
  hF2 : (if side then M.ulDarts else M.lrDarts) ⊆ Set.range ι
  hF3 : ∀ w, IsSourceV Ml w ↔ IsSourceV M (vmap hR w)

theorem BeadPiece.exists (hg : BeadGood ζ) (X : XDPKind) (q side : Bool) {m : ℕ} (hc : IsCut ζ m) :
    Nonempty (BeadPiece ζ X q side m) := by
  obtain ⟨M', ⟨K⟩⟩ := exists_rep_stage hg.1 hc.1
  obtain ⟨p, sv, tv, g, hqg, hsrc, hsnk, hgeo, hQ, hlen, hmap, hlt⟩ :=
    qGeod_restrict_bead hg X q hc M' K
  have hb : IsBipolar M'.1 := M'.2.1
  have hxdp : IsXDPGeodesic M'.1 X g := ⟨sv, tv, hsrc, hsnk, hgeo.1, hgeo.2⟩
  have hP : ∀ e, e < m + 1 → (e ∈ Set.range p ↔ ∃ d ∈ g, eid K d = e) :=
    range_iff_of_bridge _ hmap hlt
  have hgt : ∀ d ∈ g, M'.1.tail d := fun d hd => (hgeo.1.1.1 d hd).2
  have hSS : IsSSPath M'.1 g := geod_isSSPath hb hsrc hsnk hxdp
  cases side
  · obtain ⟨Nl, Ml, ι, hR, hr, hmark, hbl, -, -⟩ := exists_cutRight hb hSS
    obtain ⟨hF1, hF2, hF3⟩ := cutRight_facts hb hSS hR hr hmark
    exact ⟨⟨_, M'.1, K, hb, g, p, hqg, hgt, hSS, hP, hmap, Nl, Ml, ι, hR, hr, hbl,
      by simpa using hF1, by simpa using hF2, hF3⟩⟩
  · obtain ⟨Nl, Ml, ι, hR, hr, hmark, hbl, -, -⟩ := exists_cutLeft hb hSS
    obtain ⟨hF1, hF2, hF3⟩ := cutLeft_facts hb hSS hR hr hmark
    exact ⟨⟨_, M'.1, K, hb, g, p, hqg, hgt, hSS, hP, hmap, Nl, Ml, ι, hR, hr, hbl,
      by simpa using hF1, by simpa using hF2, hF3⟩⟩

/-- The length of the boundary list of a side at a cut stage. -/
def bdyLen (ζ : ℕ → Step) (m : ℕ) (side : Bool) : ℕ :=
  if side then (stageN ζ m).UL.length else (stageN ζ m).LR.length

/-- The end of the boundary of a bead is the cut vertex. -/
theorem bdyVtxZ_bdyLen (hg : BeadGood ζ) {m : ℕ} (hc : IsCut ζ m) (side : Bool) :
    bdyVtxZ ζ side (bdyLen ζ m side) = some (endId ζ (m + 1) false) := by
  have hI := inv_stageN ζ m
  obtain ⟨hULc, hLRc⟩ := stage_boundary_chains hg.1 hc.1
  have hne : (stageN ζ m).UL ≠ [] := hI.wf.ne
  have hlr : (stageN ζ m).LR ≠ [] := hI.lrne
  cases side
  · unfold bdyVtxZ bdyLen
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hb1 : 1 ≤ (stageN ζ m).LR.length := List.length_pos_iff.mpr hlr
    obtain ⟨e, he, -, -, -, -, -, h2, -⟩ := rightBdy_stage (ζ := ζ) (n := m)
      (t := (stageN ζ m).LR.length - 1) (by omega)
    have : (stageN ζ m).LR.length - 1 + 1 = (stageN ζ m).LR.length := by omega
    rw [this] at h2
    have hlast : (stageN ζ m).LR.getLast hlr = e := by
      have h3 : (stageN ζ m).LR.getLast? = some e := by
        rw [List.getLast?_eq_getElem?]; exact he
      rw [List.getLast?_eq_getLast_of_ne_nil hlr] at h3
      exact Option.some.inj h3
    rw [h2, ← fw_last_head hLRc hlr, hlast]
  · unfold bdyVtxZ bdyLen
    simp only [↓reduceIte]
    have ha1 : 1 ≤ (stageN ζ m).UL.length := List.length_pos_iff.mpr hne
    obtain ⟨e, he, -, h2⟩ := leftBdy_at_cut hg.1 hc.1 hc.2 (t := (stageN ζ m).UL.length - 1) (by omega)
    have : (stageN ζ m).UL.length - 1 + 1 = (stageN ζ m).UL.length := by omega
    rw [this] at h2
    have hlast : (stageN ζ m).UL.getLast hne = e := by
      have h3 : (stageN ζ m).UL.getLast? = some e := by
        rw [List.getLast?_eq_getElem?]; exact he
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at h3
      exact Option.some.inj h3
    rw [h2, ← fw_last_head hULc hne, hlast]

theorem rtg_ancF_of_reachable {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {a b : MapVertex M}
    (h : Quiver.Reachable a b) : Relation.ReflTransGen (ancF M) a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons p e ih => exact ih.tail ⟨e.1.1, e.1.2.2, e.1.2.1, e.2.1, e.2.2⟩

namespace BeadPiece

variable {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)

theorem eid_mem (hg : BeadGood ζ) (hc : IsCut ζ m) (d : Fin BP.N) :
    eid BP.K d ∈ SideEdgesHalf ζ (Set.range BP.p) side ↔ d ∈ Set.range BP.ι :=
  eid_mem_iff_range hg.1 hc.1 hc.2 BP.K BP.hb.noMissing BP.hgt BP.hP side BP.hr d

theorem exists_sink (hg : BeadGood ζ) (hc : IsCut ζ m) :
    ∃ t' : MapVertex BP.Ml, IsSinkV BP.Ml t' ∧ phiV BP.K BP.hR t' = endId ζ (m + 1) false := by
  obtain ⟨side', s, t, h⟩ := exists_cutSetup BP.hb BP.hSS
  obtain ⟨t', ht'⟩ := h.exists_vmap_sink BP.hR BP.hr
  refine ⟨t', (h.isSinkV_iff BP.hR BP.hr t').mpr ht', ?_⟩
  unfold phiV
  rw [ht']
  exact (isSinkV_iff_vid hg.1 hc.1 BP.K t).mp h.snk

theorem rtg_sink (t' a' : MapVertex BP.Ml) (ht' : IsSinkV BP.Ml t') :
    Relation.ReflTransGen (ancF BP.Ml) a' t' :=
  rtg_ancF_of_reachable (reachable_to_sink BP.hbl ht' a')

/-- Every edge of the side of the bead has its ends joined to the cut vertex by edges of the side. -/
theorem ends_reach (hg : BeadGood ζ) (hc : IsCut ζ m) {e : ℕ}
    (he : e ∈ SideEdgesHalf ζ (Set.range BP.p) side) (hel : e < m + 1) :
    ∃ a b, edgeEnd ζ e false = some a ∧ edgeEnd ζ e true = some b ∧
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ (Set.range BP.p) side)) a
        (endId ζ (m + 1) false) ∧
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ (Set.range BP.p) side)) b
        (endId ζ (m + 1) false) := by
  have hE := E_length_at_cut hg.1 hc.1
  obtain ⟨d, hde, hds⟩ := exists_dart_of_edge BP.K (show e < (stageN ζ m).E.length by omega) false
  have hdr : d ∈ Set.range BP.ι := (BP.eid_mem hg hc d).mp (by rw [hde]; exact he)
  obtain ⟨d', rfl⟩ := hdr
  have htl : BP.Ml.tail d' := (BP.hR.2.2.2 d').mpr (tail_of_dartSide_false hg.1 hc.1 BP.K hds)
  obtain ⟨f1, f2⟩ := fwd_ends_side hg.1 hc.1 BP.K BP.hR htl
  rw [hde] at f1 f2
  obtain ⟨t', ht', hvt⟩ := BP.exists_sink hg hc
  refine ⟨_, _, f1, f2, ?_, ?_⟩
  · rw [← hvt]
    exact (anc_iff hg hc BP.K BP.hb.noMissing BP.hgt BP.hP side BP.hR BP.hr _ _).mp
      (BP.rtg_sink t' _ ht')
  · rw [← hvt]
    exact (anc_iff hg hc BP.K BP.hb.noMissing BP.hgt BP.hP side BP.hR BP.hr _ _).mp
      (BP.rtg_sink t' _ ht')

theorem dset_bdyLen (hg : BeadGood ζ) (hc : IsCut ζ m) :
    DsetZ ζ side BP.p (bdyLen ζ m side) =
      {e | e ∈ SideEdgesHalf ζ (Set.range BP.p) side ∧ e < m + 1} := by
  have hu := bdyVtxZ_bdyLen hg hc side
  obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hg.1 hc.1
  ext e
  constructor
  · intro he
    exact ⟨he.1, DsetZ_lt hg hc BP.K side _ hu hcN he⟩
  · rintro ⟨he, hel⟩
    have hE := E_length_at_cut hg.1 hc.1
    obtain ⟨a, b, ha, hb, h1, h2⟩ := BP.ends_reach hg hc he hel
    exact ⟨he, isActive_of_lt hg.1 hc.1 (by omega), a, b, _, ha, hb, hu, h1, h2⟩

end BeadPiece

theorem bdyLen_ne (hg : BeadGood ζ) {m m' : ℕ} (hc : IsCut ζ m) (hc' : IsCut ζ m') (hlt : m + 1 ≤ m')
    (side : Bool) : bdyLen ζ m side ≠ bdyLen ζ m' side := by
  intro h
  have h1 := bdyVtxZ_bdyLen hg hc side
  have h2 := bdyVtxZ_bdyLen hg hc' side
  rw [h, h2] at h1
  have h3 := nv_le_endId_of_later hg.1 hc.1 hc.2 hc'.1 hlt
  obtain ⟨-, -, -, hcN, -⟩ := lemma_3_8_second hg.1 hc.1
  have := Option.some.inj h1
  omega

/-- The boundary lists of the cut stages are arbitrarily long. -/
theorem exists_cut_bdyLen_gt (hg : BeadGood ζ) (side : Bool) (K M : ℕ) :
    ∃ m, IsCut ζ m ∧ M ≤ m ∧ K < bdyLen ζ m side := by
  by_contra hcon
  push Not at hcon
  have hinf : {m | IsCut ζ m ∧ M ≤ m}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (n + 1) M)
    exact ⟨m, ⟨hc, le_trans (le_max_right _ _) hm⟩, by have := le_max_left (n + 1) M; omega⟩
  have hinj : Set.InjOn (fun m => bdyLen ζ m side) {m | IsCut ζ m ∧ M ≤ m} := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact bdyLen_ne hg ha.1 hb.1 h side hab
    · exact bdyLen_ne hg hb.1 ha.1 h side hab.symm
  have hfin : ((fun m => bdyLen ζ m side) '' {m | IsCut ζ m ∧ M ≤ m}).Finite :=
    (Set.finite_Iic K).subset (by
      rintro _ ⟨m, hm, rfl⟩
      exact hcon m hm.1 hm.2)
  exact hinf (Set.Finite.of_finite_image hfin hinj)

theorem dart_val {N : ℕ} {M : DirectedMapWithMissing (Fin N)} {m : ℕ} (K : KIso (stageN ζ m) M)
    {d : Fin N} {e : ℕ} (hd : eid K d = e) (σ : Bool) (hs : dartSide K d = σ) :
    (K.e d).1 = 2 * e + (if σ then 1 else 0) := by
  unfold eid at hd
  unfold dartSide at hs
  cases σ
  · simp only [decide_eq_false_iff_not] at hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [decide_eq_true_eq] at hs
    simp only [↓reduceIte]
    omega

namespace BeadPiece

variable {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)

/-- The `j`-th boundary edge of the bead lies in the side and joins the `j`-th and `(j+1)`-st boundary
vertices. -/
theorem bdy_step (hg : BeadGood ζ) (hc : IsCut ζ m) {j : ℕ} (hj : j < bdyLen ζ m side) :
    ∃ a b, bdyVtxZ ζ side j = some a ∧ bdyVtxZ ζ side (j + 1) = some b ∧
      EdgeStep ζ (SideEdgesHalf ζ (Set.range BP.p) side) a b := by
  obtain ⟨hz, hUR, hLL, -⟩ := lemma_3_8_second hg.1 hc.1
  have hE := E_length_at_cut hg.1 hc.1
  have hI := inv_stageN ζ m
  cases side
  · -- right boundary
    unfold bdyLen at hj
    simp only [Bool.false_eq_true, ↓reduceIte] at hj
    obtain ⟨e, he, -, hact, hel, -, h1, h2, h3, h4⟩ := rightBdy_stage (ζ := ζ) (n := m) (t := j) hj
    obtain ⟨d, hde, hds⟩ := exists_dart_of_edge BP.K hel true
    have hval := dart_val BP.K hde true hds
    have hmem : e ∈ (stageN ζ m).LR := List.mem_of_getElem? he
    have hlr : d ∈ BP.M.lrDarts := by
      refine ⟨BP.hb.noMissing d, ?_, ?_⟩
      · intro ht
        have := (BP.K.tail d).mp ht
        rw [KState.presentFwd_iff (BP.K.e d).2] at this
        simp only [↓reduceIte] at hval
        omega
      · rw [outer_iff_mem BP.K]
        refine (outer_mem_of_nil hUR hLL).mpr (Or.inr ⟨e, hmem, ?_⟩)
        simpa using hval
    have hd := BP.hF2 (by simpa using hlr)
    refine ⟨_, _, by simpa [bdyVtxZ] using h1, by simpa [bdyVtxZ] using h2, e, ?_, hact, h3, h4⟩
    rw [← hde]
    exact (BP.eid_mem hg hc d).mpr hd
  · unfold bdyLen at hj
    simp only [↓reduceIte] at hj
    obtain ⟨e, he, h1, h2⟩ := leftBdy_at_cut hg.1 hc.1 hc.2 hj
    have hmem : e ∈ (stageN ζ m).UL := List.mem_of_getElem? he
    have hel : e < (stageN ζ m).E.length := hI.wf.lt e (by simp [hmem])
    obtain ⟨d, hde, hds⟩ := exists_dart_of_edge BP.K hel false
    have hval := dart_val BP.K hde false hds
    have hul : d ∈ BP.M.ulDarts := by
      refine ⟨BP.hb.noMissing d, tail_of_dartSide_false hg.1 hc.1 BP.K hds, ?_⟩
      rw [outer_iff_mem BP.K]
      refine (outer_mem_of_nil hUR hLL).mpr (Or.inl ⟨e, hmem, ?_⟩)
      simpa using hval
    have hd := BP.hF2 (by simpa using hul)
    refine ⟨_, _, by simpa [bdyVtxZ] using h1, by simpa [bdyVtxZ] using h2, e, ?_,
      isActive_of_lt hg.1 hc.1 (by omega), edgeEnd_tail_eq ζ hel, edgeEnd_head_eq ζ hel⟩
    rw [← hde]
    exact (BP.eid_mem hg hc d).mpr hd

end BeadPiece

/-- The cut vertex of the bead of `m` is joined to every later boundary vertex by edges of the side. -/
theorem bdy_chain (hg : BeadGood ζ) (X : XDPKind) (q side : Bool) {p : ℕ → ℕ}
    (hqg : qGeod q X ζ 0 = some p) {m : ℕ} (hc : IsCut ζ m) :
    ∀ s, bdyLen ζ m side ≤ s → ∃ u, bdyVtxZ ζ side s = some u ∧
      Relation.ReflTransGen (EdgeStep ζ (SideEdgesHalf ζ (Set.range p) side))
        (endId ζ (m + 1) false) u := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨_, bdyVtxZ_bdyLen hg hc side, Relation.ReflTransGen.refl⟩
  | succ s hs ih =>
    obtain ⟨u, hu, hch⟩ := ih
    obtain ⟨m', hc', -, hlt⟩ := exists_cut_bdyLen_gt hg side s 0
    obtain ⟨BP'⟩ := BeadPiece.exists hg X q side hc'
    have hpp : BP'.p = p := Option.some.inj (BP'.hqg.symm.trans hqg)
    obtain ⟨a, b, ha, hb, hab⟩ := BP'.bdy_step hg hc' hlt
    rw [hu] at ha
    obtain rfl := Option.some.inj ha
    rw [hpp] at hab
    exact ⟨b, hb, hch.tail hab⟩

theorem BeadPiece.exh {X : XDPKind} {q side : Bool} {m : ℕ} (BP : BeadPiece ζ X q side m)
    (hg : BeadGood ζ) (hc : IsCut ζ m) {s : ℕ} (hs : bdyLen ζ m side ≤ s) {e : ℕ}
    (he : e ∈ SideEdgesHalf ζ (Set.range BP.p) side) (hel : e < m + 1) :
    e ∈ DsetZ ζ side BP.p s := by
  have hE := E_length_at_cut hg.1 hc.1
  obtain ⟨a, b, ha, hb, h1, h2⟩ := BP.ends_reach hg hc he hel
  obtain ⟨u, hu, hch⟩ := bdy_chain hg X q side BP.hqg hc s hs
  exact ⟨he, isActive_of_lt hg.1 hc.1 (by omega), a, b, u, ha, hb, hu, h1.trans hch, h2.trans hch⟩

end BipolarBusemann.Internal.Quadrant

end
