/-
Busemann functions for directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.BeadLinkChain
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Frozen.Geodesic.IsBead

/-!
# `BeadNoEarlierCut` (packet G78b, deliverable 2)

A "bad vertex" of a map is a non-source, non-sink vertex on both boundary paths: it is exactly what
`IsBead` forbids.  At a cut time `m + 1` an earlier cut vertex `λ̂_j^-` is a bad vertex of the stage map
(it is the head of an `UL` edge and of an `LR` edge, has an incoming and an outgoing edge), the notion
is invariant under `DIso`, hence a bead has no earlier cut time.
-/

@[expose] public section

noncomputable section

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann

/-- A vertex lying on both boundary paths which is neither the source nor the sink. -/
def BadVertex {N : ℕ} (X : DirectedMapWithMissing (Fin N)) : Prop :=
  ∃ v : MapVertex X,
    (∃ d ∈ X.ulDarts, dartTailVertex X d = v ∨ dartHeadVertex X d = v) ∧
    (∃ d ∈ X.lrDarts, dartTailVertex X d = v ∨ dartHeadVertex X d = v) ∧
    ¬ (IsSourceV X v ∨ IsSinkV X v)

theorem not_isBead_of_bad {N : ℕ} {X : DirectedMapWithMissing (Fin N)} (h : BadVertex X) :
    ¬ IsBead X := by
  rintro ⟨-, hb⟩
  obtain ⟨v, h1, h2, h3⟩ := h
  exact h3 (hb v h1 h2)

theorem bad_of_diso {N N' : ℕ} {X : DirectedMapWithMissing (Fin N)}
    {Y : DirectedMapWithMissing (Fin N')} (h : DIso X Y) (hX : BadVertex X) : BadVertex Y := by
  obtain ⟨v, ⟨d1, hd1, hv1⟩, ⟨d2, hd2, hv2⟩, hn⟩ := hX
  refine ⟨CutGlue.vtxEquiv h v, ⟨h.e d1, ⟨(h.missing d1).not.mp hd1.1, (h.tail d1).mp hd1.2.1,
    (h.outer d1).mp hd1.2.2⟩, ?_⟩, ⟨h.e d2, ⟨(h.missing d2).not.mp hd2.1,
    fun ht => hd2.2.1 ((h.tail d2).mpr ht), (h.outer d2).mp hd2.2.2⟩, ?_⟩, ?_⟩
  · rcases hv1 with rfl | rfl
    · exact Or.inl (CutGlue.vtxEquiv_tail h d1).symm
    · exact Or.inr (CutGlue.vtxEquiv_head h d1).symm
  · rcases hv2 with rfl | rfl
    · exact Or.inl (CutGlue.vtxEquiv_tail h d2).symm
    · exact Or.inr (CutGlue.vtxEquiv_head h d2).symm
  · rintro (hs | hs)
    · exact hn (Or.inl ((CutGlue.isSourceV_iff h v).mp hs))
    · exact hn (Or.inr ((CutGlue.isSinkV_iff h v).mp hs))

section KMapDarts

variable {s : KState} (hs : KState.Good s)

/-- The forward dart `2e` of the map of a state. -/
def fwdD (s : KState) {e : ℕ} (he : e < s.E.length) : Fin (2 * s.E.length) := ⟨2 * e, by omega⟩

/-- The reverse dart `2e + 1` of the map of a state. -/
def bwdD (s : KState) {e : ℕ} (he : e < s.E.length) : Fin (2 * s.E.length) := ⟨2 * e + 1, by omega⟩

theorem kmap_edgeInv_fwd {e : ℕ} (he : e < s.E.length) :
    (KState.kmap s hs).edgeInv (fwdD s he) = bwdD s he := by
  apply Fin.ext
  show (2 * e) ^^^ 1 = 2 * e + 1
  exact KState.xor1_even e

theorem kmap_edgeInv_bwd {e : ℕ} (he : e < s.E.length) :
    (KState.kmap s hs).edgeInv (bwdD s he) = fwdD s he := by
  apply Fin.ext
  show (2 * e + 1) ^^^ 1 = 2 * e
  exact KState.xor1_odd e

theorem kmap_fwd_present {e : ℕ} (he : e < s.E.length) (hp : (s.edge e).missing = false) :
    ¬ (KState.kmap s hs).missing (fwdD s he) ∧ (KState.kmap s hs).tail (fwdD s he) := by
  have hd : (fwdD s he).1 < 2 * s.E.length := (fwdD s he).2
  have h2 : (fwdD s he).1 / 2 = e := by simp [fwdD]
  refine ⟨?_, ?_⟩
  · intro hm
    have : (s.E[(fwdD s he).1 / 2]?).map ERec.missing = some true := hm
    rw [KState.missing_iff hd, h2, hp] at this
    exact absurd this (by simp)
  · show s.presentFwd (fwdD s he).1 = true
    rw [KState.presentFwd_iff hd, h2]
    exact ⟨by simp [fwdD], hp⟩

theorem kmap_bwd_present {e : ℕ} (he : e < s.E.length) (hp : (s.edge e).missing = false) :
    ¬ (KState.kmap s hs).missing (bwdD s he) ∧ ¬ (KState.kmap s hs).tail (bwdD s he) := by
  have hd : (bwdD s he).1 < 2 * s.E.length := (bwdD s he).2
  have h2 : (bwdD s he).1 / 2 = e := by simp [bwdD]; omega
  refine ⟨?_, ?_⟩
  · intro hm
    have : (s.E[(bwdD s he).1 / 2]?).map ERec.missing = some true := hm
    rw [KState.missing_iff hd, h2, hp] at this
    exact absurd this (by simp)
  · intro ht
    have ht' : s.presentFwd (bwdD s he).1 = true := ht
    rw [KState.presentFwd_iff hd] at ht'
    have := ht'.1
    simp [bwdD] at this

theorem fwd_mem_ul {e : ℕ} (he : e < s.E.length) (hp : (s.edge e).missing = false)
    (hm : e ∈ s.UL) : fwdD s he ∈ (KState.kmap s hs).ulDarts := by
  obtain ⟨h1, h2⟩ := kmap_fwd_present hs he hp
  exact ⟨h1, h2, (KState.kmap_isOuter_iff hs _).mpr
    (KState.mem_outerCycle_iff.mpr (Or.inl ⟨e, hm, rfl⟩))⟩

theorem bwd_mem_lr {e : ℕ} (he : e < s.E.length) (hp : (s.edge e).missing = false)
    (hm : e ∈ s.LR) : bwdD s he ∈ (KState.kmap s hs).lrDarts := by
  obtain ⟨h1, h2⟩ := kmap_bwd_present hs he hp
  exact ⟨h1, h2, (KState.kmap_isOuter_iff hs _).mpr
    (KState.mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inl ⟨e, hm, rfl⟩))))⟩

/-- Darts with the same vertex id have the same vertex. -/
theorem kmap_vertex_eq {x y : Fin (2 * s.E.length)} (h : s.vt x.1 = s.vt y.1) :
    dartTailVertex (KState.kmap s hs) x = dartTailVertex (KState.kmap s hs) y :=
  Quotient.sound ((KState.Good.vt_eq_iff hs).mp h)

end KMapDarts

/-- At a cut time `m + 1`, an earlier cut vertex gives a bad vertex of the map of the stage `m`. -/
theorem bad_kmap_stage {ζ : ℕ → Step} (hg : BeadGood ζ) {m : ℕ}
    (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hAj : ζ ∈ quadA j) (hBj : ζ ∈ quadB j) :
    BadVertex (KState.kmap (stageN ζ m) (KState.good_stageN ζ m)) := by
  obtain ⟨hc0, hcĉ, hcm, ⟨e1, he1, hh1⟩, ⟨e2, he2, hh2⟩⟩ := earlier_cut_on_chains hg hA hB hj1 hjm hAj hBj
  obtain ⟨hz, hUR, hLL, hcN, hpres, hhead0, hin, htailc, hout⟩ := lemma_3_8_second hg.1 hA
  set s := stageN ζ m with hsdef
  set hs := KState.good_stageN ζ m with hshs
  set c := endId ζ j false with hc
  have hI := inv_stageN ζ m
  have hl1 : e1 < s.E.length := hI.wf.lt e1 (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl he1)))
  have hl2 : e2 < s.E.length := hI.wf.lt e2 (by simp only [List.mem_append]; exact Or.inl (Or.inr he2))
  have p1 : (s.edge e1).missing = false := hI.wf.ul e1 he1
  have p2 : (s.edge e2).missing = false := hI.wf.lr e2 he2
  have hd1 := fwd_mem_ul hs hl1 p1 he1
  have hd2 := bwd_mem_lr hs hl2 p2 he2
  -- the common vertex: the vertex of the reverse dart of `e2`
  have hv12 : dartHeadVertex (KState.kmap s hs) (fwdD s hl1) =
      dartTailVertex (KState.kmap s hs) (bwdD s hl2) := by
    unfold dartHeadVertex
    rw [kmap_edgeInv_fwd hs hl1]
    apply kmap_vertex_eq hs
    show s.vt (2 * e1 + 1) = s.vt (2 * e2 + 1)
    rw [KState.vt_bwd, KState.vt_bwd, hh1, hh2]
  refine ⟨dartTailVertex (KState.kmap s hs) (bwdD s hl2), ⟨_, hd1, Or.inr hv12⟩,
    ⟨_, hd2, Or.inl rfl⟩, ?_⟩
  rintro (hsrc | hsnk)
  · obtain ⟨e, he, hhe⟩ := hin c hcm hc0
    have hp := (hpres e he)
    apply hsrc
    refine ⟨dartTailVertex (KState.kmap s hs) (fwdD s he), ?_⟩
    obtain ⟨h1, h2⟩ := kmap_fwd_present hs he hp.1
    refine ⟨_, h1, h2, rfl, ?_⟩
    rw [kmap_edgeInv_fwd hs he]
    apply kmap_vertex_eq hs
    show s.vt (2 * e + 1) = s.vt (2 * e2 + 1)
    rw [KState.vt_bwd, KState.vt_bwd, hhe, hh2]
  · obtain ⟨e, he, hte⟩ := hout c hcm hcĉ
    have hp := (hpres e he)
    apply hsnk
    refine ⟨dartHeadVertex (KState.kmap s hs) (fwdD s he), ?_⟩
    obtain ⟨h1, h2⟩ := kmap_fwd_present hs he hp.1
    refine ⟨fwdD s he, h1, h2, ?_, rfl⟩
    apply kmap_vertex_eq hs
    show s.vt (2 * e) = s.vt (2 * e2 + 1)
    rw [KState.vt_fwd, KState.vt_bwd, hte, hh2]

/-- **`BeadNoEarlierCut`**: a bead at an `A_{m+1} ∩ B_{m+1}` time has no earlier cut time. -/
theorem beadNoEarlierCut : BeadNoEarlierCut := by
  intro ζ hg m hA hB n ℓ r M hM hK j hj1 hjm ⟨hAj, hBj⟩
  obtain ⟨M', hMM, ⟨K⟩⟩ := hK
  have hbad := bad_kmap_stage hg hA hB hj1 hjm hAj hBj
  have hs := KState.good_stageN ζ m
  have hD1 := Thm25.kisoDiso hs K (KState.kiso _ hs)
  have hbad' := bad_of_diso (Thm25.kisoDiso hs (KState.kiso _ hs) K) hbad
  have hDM : Nonempty (DIso M'.1 M.1) := by
    have := Quotient.exact hMM
    exact this
  obtain ⟨D⟩ := hDM
  exact not_isBead_of_bad (bad_of_diso D hbad') hM

end BipolarBusemann.Internal.Quadrant

end
