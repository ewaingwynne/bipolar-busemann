module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.FinGeodScan

/-!
# Consistency of the greedy geodesics along a cut vertex (packet G3, part 5, step S36.7)

Let `M'` be a restriction of the bipolar map `M` (the bead `B_j` inside `B_J`) with a vertex `c`
(the image of the sink of `M'`) that every directed path of `M` from a vertex of `M'` to the sink of
`M` passes through (`RestrictLink.cut`), such that the dart paths from a vertex of `M'` to `c` stay
in `M'` (`RestrictLink.closed`), and such that the scan reference at the source agrees
(`RestrictLink.corner`).  Then for every vertex `x'` of `M'`, the greedy (equivalently
barrier-extreme) XDP geodesic `g` of `M` from `x'` to the sink of `M` has, as initial segment up to
`c`, the greedy geodesic `g'` of `M'` from `x'` to its sink: `g = g'.map ι ++ k`
(`greedy_consistency`, `barrierLeftmost_consistency`, `barrierRightmost_consistency`).

`RestrictLink.identity` shows that the hypotheses are satisfiable (`M' = M`).
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann

namespace FinGeod

open CutGlue

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
  {ι : Fin N' ↪ Fin N}

/-- The structural hypotheses on a restriction `M'` of `M` that make `M'` the part of `M` before a
cut vertex: see the module docstring. -/
structure RestrictLink (hR : IsRestriction M M' ι) : Prop where
  bip : IsBipolar M
  bip' : IsBipolar M'
  src : ∀ s', IsSourceV M' s' → IsSourceV M (vmap hR s')
  cut : ∀ t', IsSinkV M' t' → ∀ (x' : MapVertex M') (t : MapVertex M) (g : List (Fin N)),
    IsSinkV M t → IsDartPathFromTo M (vmap hR x') t g →
      ∃ A B, g = A ++ B ∧ IsDartPathFromTo M (vmap hR x') (vmap hR t') A ∧
        IsDartPathFromTo M (vmap hR t') t B
  closed : ∀ t', IsSinkV M' t' → ∀ (x' : MapVertex M') (g : List (Fin N)),
    IsDartPathFromTo M (vmap hR x') (vmap hR t') g → ∀ d ∈ g, d ∈ Set.range ι
  corner : ∀ s' a₀', IsSourceV M' s' → SrcRef M' s' a₀' → SrcRef M (vmap hR s') (ι a₀')

theorem srcRef_unique {s : MapVertex M} {a b : Fin N} (ha : SrcRef M s a) (hb : SrcRef M s b) :
    a = b := by
  have hbo : M.IsOuter (M.edgeInv b) := by
    have := hb.2.2.1
    rw [CutSetup.rotinv_apply] at this
    exact (outer_faceSucc_iff _).mp this
  exact (ha.2.1 b hb.1 hbo).symm

theorem nextRef_map (hR : IsRestriction M M' ι) :
    ∀ (A : List (Fin N')) (r : Fin N'), nextRef M (ι r) (A.map ι) = ι (nextRef M' r A)
  | [], r => rfl
  | a :: A, r => by
    simp only [List.map_cons, nextRef]
    rw [← hR.1]
    exact nextRef_map hR A (M'.edgeInv a)

theorem extLe_add {X : XDPKind} {a a' b b' : ℕ} (h1 : ExtLe X a a') (h2 : ExtLe X b b') :
    ExtLe X (a + b) (a' + b') := by
  cases X <;> simp only [ExtLe] at * <;> omega

/-- Concatenating geodesics at a vertex through which every path passes gives a geodesic. -/
theorem isDartGeodesic_append {X : XDPKind} {u v w : MapVertex M} {A B : List (Fin N)}
    (hA : IsDartGeodesic M X u v A) (hB : IsDartGeodesic M X v w B)
    (hcut : ∀ Q, IsDartPathFromTo M u w Q →
      ∃ A₂ B₂, Q = A₂ ++ B₂ ∧ IsDartPathFromTo M u v A₂ ∧ IsDartPathFromTo M v w B₂) :
    IsDartGeodesic M X u w (A ++ B) := by
  rw [isDartGeodesic_iff] at *
  refine ⟨(isDartPathFromTo_append_iff u w A B).mpr ⟨v, hA.1, hB.1⟩, fun Q hQ => ?_⟩
  obtain ⟨A₂, B₂, rfl, h1, h2⟩ := hcut Q hQ
  simpa using extLe_add (hA.2 A₂ h1) (hB.2 B₂ h2)

section Consistency

variable {hR : IsRestriction M M' ι}

theorem greedy_consistency (hL : RestrictLink hR) (X : XDPKind) {s' t' x' : MapVertex M'}
    (hs' : IsSourceV M' s') (ht' : IsSinkV M' t') {t : MapVertex M} (ht : IsSinkV M t)
    {Lx' : List (Fin N')} (hLx' : IsDartPathFromTo M' s' x' Lx') {a₀ : Fin N} {a₀' : Fin N'}
    (ha₀ : SrcRef M (vmap hR s') a₀) (ha₀' : SrcRef M' s' a₀') (c : Bool) {g : List (Fin N)}
    {g' : List (Fin N')}
    (hg : IsGreedy M X (vmap hR x') t (Lx'.map ι) a₀ c g)
    (hg' : IsGreedy M' X x' t' Lx' a₀' c g') :
    ∃ k, g = g'.map ι ++ k ∧ IsDartGeodesic M X (vmap hR t') t k := by
  have hs : IsSourceV M (vmap hR s') := hL.src s' hs'
  have ha : ι a₀' = a₀ := srcRef_unique (hL.corner s' a₀' hs' ha₀') ha₀
  -- split `g` at the cut vertex
  obtain ⟨A, B, rfl, hA, hB⟩ := hL.cut t' ht' x' t g ht hg.1.1
  obtain ⟨v, hAg, hBg⟩ := dartGeodesic_split hg.1
  have hv : v = vmap hR t' := isDartPathFromTo_endpoint hAg.1 hA
  subst hv
  have hclosed := hL.closed t' ht' x'
  obtain ⟨A', rfl⟩ := exists_map_of_subset_range ι A (hclosed A hA)
  have hA'geo : IsDartGeodesic M' X x' t' A' := (isDartGeodesic_map_iff hR X (hclosed)).mpr hAg
  -- `A'` is greedy in `M'`
  have hgreedy : IsGreedy M' X x' t' Lx' a₀' c A' := by
    refine ⟨hA'geo, ?_⟩
    intro P p' Q hPQ q' ⟨P2, Q2, hq'⟩ htail hqp
    have hext : ∀ Q₀, IsDartPathFromTo M (vmap hR x') t Q₀ →
        ∃ A₂ B₂, Q₀ = A₂ ++ B₂ ∧ IsDartPathFromTo M (vmap hR x') (vmap hR t') A₂ ∧
          IsDartPathFromTo M (vmap hR t') t B₂ := fun Q₀ hQ₀ => hL.cut t' ht' x' t Q₀ ht hQ₀
    -- `ι q'` is good in `M`
    have hgoodq : IsGood M X (vmap hR x') t (ι q') := by
      refine ⟨P2.map ι, Q2.map ι ++ B, ?_⟩
      have hq'g : IsDartGeodesic M X (vmap hR x') (vmap hR t') ((P2 ++ q' :: Q2).map ι) :=
        (isDartGeodesic_map_iff hR X hclosed).mp hq'
      have h2 := isDartGeodesic_append hq'g hBg hext
      have h3 : IsDartGeodesic M X (vmap hR x') t (P2.map ι ++ ι q' :: (Q2.map ι ++ B)) := by
        simpa using h2
      exact h3
    have hpos : A'.map ι ++ B = (P.map ι) ++ ι p' :: (Q.map ι ++ B) := by
      rw [hPQ]; simp
    have hpref := hg.2 (P.map ι) (ι p') (Q.map ι ++ B) hpos (ι q') hgoodq
      (by rw [← vmap_tail hR, ← vmap_tail hR, htail]) (fun e => hqp (ι.injective e))
    -- transport the reference and the scan order
    have hPss : IsSSPath M' (Lx' ++ A') :=
      isSSPath_of_dartPathFromTo hL.bip' hs' ht'
        ((isDartPathFromTo_append_iff s' t' Lx' A').mpr ⟨x', hLx', hA'geo.1⟩)
    obtain ⟨side, s2, t2, hC⟩ := exists_cutSetup hL.bip' hPss
    obtain ⟨s₀, -, hs₀⟩ := hL.bip'.exists_source
    have hss : s2 = s' := (hs₀ s2 hC.src).trans (hs₀ s' hs').symm
    subst hss
    have hPe : Lx' ++ A' = (Lx' ++ P) ++ p' :: Q := by rw [hPQ]; simp
    have hr := hC.isRef_nextRef (a₀ := a₀') hPe
    have hcyc_p := hC.ref_sameCycle ha₀' hr (y := p') rfl
    have hcyc_q := hC.ref_sameCycle ha₀' hr (y := q') htail
    have href : nextRef M a₀ ((Lx'.map ι) ++ P.map ι) = ι (nextRef M' a₀' (Lx' ++ P)) := by
      rw [← List.map_append, ← ha, nextRef_map hR]
    rw [href] at hpref
    unfold Pref at hpref ⊢
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpref ⊢
      exact (scan_lt_iff hR hcyc_p hcyc_q).mp hpref
    · simp only [↓reduceIte] at hpref ⊢
      exact (scan_lt_iff hR hcyc_q hcyc_p).mp hpref
  have e := isGreedy_unique hL.bip' X hs' ht' hLx' ha₀' c hgreedy hg'
  subst e
  exact ⟨B, rfl, hBg⟩

/-- **S36.7 (barrier-leftmost).**  The barrier-leftmost XDP geodesic from `x'` in `M` passes the
cut vertex `c = vmap t'` and its initial segment up to `c` is the barrier-leftmost XDP geodesic
from `x'` in `M'`.  The extension of `M` is the image of the extension of `M'`. -/
theorem barrierLeftmost_consistency (hL : RestrictLink hR) (X : XDPKind) {s' t' x' : MapVertex M'}
    (hs' : IsSourceV M' s') (ht' : IsSinkV M' t') {t : MapVertex M} (ht : IsSinkV M t)
    {Lx' : List (Fin N')} (hLx' : IsDartPathFromTo M' s' x' Lx') {a₀ : Fin N} {a₀' : Fin N'}
    (ha₀ : SrcRef M (vmap hR s') a₀) (ha₀' : SrcRef M' s' a₀') {R : List (Fin N)}
    {R' : List (Fin N')} (hRM : IsRightmostDirected M (vmap hR x') t (Lx'.map ι) R)
    (hRM' : IsRightmostDirected M' x' t' Lx' R') {g : List (Fin N)} {g' : List (Fin N')}
    (hg : IsBarrierLeftmost M X (vmap hR x') t (Lx'.map ι) R g)
    (hg' : IsBarrierLeftmost M' X x' t' Lx' R' g') :
    ∃ k, g = g'.map ι ++ k ∧ IsDartGeodesic M X (vmap hR t') t k := by
  have hs : IsSourceV M (vmap hR s') := hL.src s' hs'
  exact greedy_consistency hL X hs' ht' ht hLx' ha₀ ha₀' false
    ((isBarrierLeftmost_iff_greedy hL.bip X hs ht (lift_dartPath hR hLx') ha₀ hRM).mp hg)
    ((isBarrierLeftmost_iff_greedy hL.bip' X hs' ht' hLx' ha₀' hRM').mp hg')

/-- **S36.7 (barrier-rightmost).** -/
theorem barrierRightmost_consistency (hL : RestrictLink hR) (X : XDPKind) {s' t' x' : MapVertex M'}
    (hs' : IsSourceV M' s') (ht' : IsSinkV M' t') {t : MapVertex M} (ht : IsSinkV M t)
    {Lx' : List (Fin N')} (hLx' : IsDartPathFromTo M' s' x' Lx') {a₀ : Fin N} {a₀' : Fin N'}
    (ha₀ : SrcRef M (vmap hR s') a₀) (ha₀' : SrcRef M' s' a₀') {R : List (Fin N)}
    {R' : List (Fin N')} (hRM : IsLeftmostDirected M (vmap hR x') t (Lx'.map ι) R)
    (hRM' : IsLeftmostDirected M' x' t' Lx' R') {g : List (Fin N)} {g' : List (Fin N')}
    (hg : IsBarrierRightmost M X (vmap hR x') t (Lx'.map ι) R g)
    (hg' : IsBarrierRightmost M' X x' t' Lx' R' g') :
    ∃ k, g = g'.map ι ++ k ∧ IsDartGeodesic M X (vmap hR t') t k := by
  have hs : IsSourceV M (vmap hR s') := hL.src s' hs'
  exact greedy_consistency hL X hs' ht' ht hLx' ha₀ ha₀' true
    ((isBarrierRightmost_iff_greedy hL.bip X hs ht (lift_dartPath hR hLx') ha₀ hRM).mp hg)
    ((isBarrierRightmost_iff_greedy hL.bip' X hs' ht' hLx' ha₀' hRM').mp hg')

end Consistency

/-! ### Non-vacuity: the identity restriction -/

theorem isRestriction_refl (M : DirectedMapWithMissing (Fin N)) :
    IsRestriction M M (Function.Embedding.refl (Fin N)) :=
  ⟨fun _ => rfl, fun d => ⟨1, Nat.one_pos, rfl, fun j hj hj1 => by omega⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem vmap_refl (v : MapVertex M) : vmap (isRestriction_refl M) v = v := by
  induction v using Quotient.inductionOn with
  | _ a => rfl

/-- The hypotheses of `RestrictLink` are satisfiable: a bipolar map is a link over itself
(`c` is the sink). -/
theorem restrictLink_refl (hB : IsBipolar M) : RestrictLink (isRestriction_refl M) where
  bip := hB
  bip' := hB
  src s' hs' := by rw [vmap_refl]; exact hs'
  cut t' ht' x' t g ht hg := by
    obtain ⟨t₀, -, ht₀⟩ := hB.exists_sink
    have : t' = t := (ht₀ t' ht').trans (ht₀ t ht).symm
    subst this
    refine ⟨g, [], by simp, by simpa [vmap_refl] using hg, ?_⟩
    rw [vmap_refl]
    exact ⟨⟨by simp, by simp⟩, by simp, by simp, fun _ => rfl⟩
  closed t' ht' x' g hg d hd := ⟨d, rfl⟩
  corner s' a₀' hs' h := by rw [vmap_refl]; exact h


end FinGeod

end BipolarBusemann

end
