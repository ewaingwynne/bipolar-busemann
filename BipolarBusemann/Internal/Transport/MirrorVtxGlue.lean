module

public import Mathlib
public import BipolarBusemann.Internal.Transport.TimeMap
public import BipolarBusemann.Internal.Transport.MirrorSel
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarBusemann.Frozen.Infinite.Glue

/-!
# Gluing is transported by the time bijection (packet LL-T4d2, part 1)

* `vt_eq_iff_of_partIso`: two darts of `Reach r` have the same vertex id iff their images do;
* `glue_at_iff_of_partIso`: the corresponding statement for the `endId` equalities at the window start;
* `exists_window_two_large`: a window, admissible for both `ξ` and `η`, large in both parameters, whose
  ball contains two given labelled darts;
* `glue_iff_of_tmData`: `Glue ξ p q ↔ Glue η (tm p) (tm q)` for a time map `tm` (given by `TmData`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- **Vertex ids of darts of the ball are transported by a window partial isomorphism.** -/
theorem vt_eq_iff_of_partIso {ξ η : ℤ → Step} {K K' r : ℕ}
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d e : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)}
    (hd : d ∈ (winRF ξ K).Reach r) (he : e ∈ (winRF ξ K).Reach r) :
    (stage ξ (-(K : ℤ)) (2 * K)).vt d.1 = (stage ξ (-(K : ℤ)) (2 * K)).vt e.1 ↔
      (stage η (-(K' : ℤ)) (2 * K')).vt (ι d).1 = (stage η (-(K' : ℤ)) (2 * K')).vt (ι e).1 := by
  have hdm : d ∈ (winRF ξ K).mirror.Reach r := by rw [RFMapOn.Reach_mirror]; exact hd
  have hem : e ∈ (winRF ξ K).mirror.Reach r := by rw [RFMapOn.Reach_mirror]; exact he
  rw [← kRF_sameCycle_iff (good_stage ξ _ _) (rootFin (shiftSeq ξ (-(K : ℤ))) (2 * K) K (by omega)),
    ← kRF_sameCycle_iff (good_stage η _ _) (rootFin (shiftSeq η (-(K' : ℤ))) (2 * K') K' (by omega))]
  change (winRF ξ K).rot.SameCycle d e ↔ (winRF η K').rot.SameCycle (ι d) (ι e)
  rw [← (winRF ξ K).mirror_rot_sameCycle d e,
    sameCycle_image_iff (winRF ξ K).mirror (winRF η K') r ι hι.rot hdm]
  constructor
  · intro h; exact ⟨e, h, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have hyR : y ∈ (winRF ξ K).mirror.Reach r := PartIso.reach_of_sameCycle hdm hy
    have : y = e := hι.inj (Or.inl hyR) (Or.inl hem) hye
    exact this ▸ hy

/-- The `endId` equalities at the window starts correspond under a window partial isomorphism. -/
theorem glue_at_iff_of_partIso {ξ η : ℤ → Step} {K K' r : ℕ}
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d e : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)}
    (hd : d ∈ (winRF ξ K).Reach r) (he : e ∈ (winRF ξ K).Reach r)
    {j j' t t' : ℤ} {σ σ' τ τ' : Bool}
    (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ))
    (hl' : dartLab ξ (-(K : ℤ)) (2 * K) e.1 = some (j', σ'))
    (hm : dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (t, τ))
    (hm' : dartLab η (-(K' : ℤ)) (2 * K') (ι e).1 = some (t', τ')) :
    endId (shiftSeq ξ (-(K : ℤ))) (j - -(K : ℤ)).toNat σ =
        endId (shiftSeq ξ (-(K : ℤ))) (j' - -(K : ℤ)).toNat σ' ↔
      endId (shiftSeq η (-(K' : ℤ))) (t - -(K' : ℤ)).toNat τ =
        endId (shiftSeq η (-(K' : ℤ))) (t' - -(K' : ℤ)).toNat τ' := by
  rw [← vt_of_label ξ K hl, ← vt_of_label ξ K hl', ← vt_of_label η K' hm, ← vt_of_label η K' hm']
  exact vt_eq_iff_of_partIso hι hd he

/-- The label of a dart of the window starting at `a = -K` has `a ≤` its time. -/
theorem dartLab_ge {ξ : ℤ → Step} {K : ℕ} {d : ℕ} {t : ℤ} {σ : Bool}
    (h : dartLab ξ (-(K : ℤ)) (2 * K) d = some (t, σ)) : -(K : ℤ) ≤ t := by
  obtain ⟨i, -, -, ht, -⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h
  omega

/-- A window, admissible for `ξ` and `η`, with both window parameters at least `L`, whose ball of radius
`r` contains darts carrying two given labels. -/
theorem exists_window_two_large {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η)
    (j₁ : ℤ) (σ₁ : Bool) (j₂ : ℤ) (σ₂ : Bool) (L : ℕ) :
    ∃ K K' r : ℕ, L ≤ K ∧ L ≤ K' ∧ ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
      (∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j₁, σ₁)) ∧
      (∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j₂, σ₂)) := by
  obtain ⟨r1, K1, h1⟩ := exists_window_for_label ξ j₁ σ₁
  obtain ⟨r2, K2, h2⟩ := exists_window_for_label ξ j₂ σ₂
  have hr1 : r1 ≤ max r1 r2 := le_max_left _ _
  have hr2 : r2 ≤ max r1 r2 := le_max_right _ _
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ (max r1 r2)
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη (max r1 r2)
  set K := max (max (max K1 K2) Kr) L with hKdef
  have hK1 : K1 ≤ K := by omega
  have hK2 : K2 ≤ K := by omega
  have hKr' : Kr ≤ K := by omega
  have hKL : L ≤ K := by omega
  refine ⟨K, max K'r L, max r1 r2, hKL, le_max_right _ _, hKr _ hKr', hK'r _ (le_max_left _ _),
    h1 K hK1 _ hr1, h2 K hK2 _ hr2⟩

/-- The image of a labelled dart under admissible window data is labelled by `(tm j, σ)`. -/
theorem label_image {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {K K' r : ℕ}
    (hK : ξ ∈ GEv K r) (hK' : η ∈ GEv K' r)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)} (hd : d ∈ (winRF ξ K).Reach r)
    {j : ℤ} {σ : Bool} (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ)) :
    dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (tm j, σ) := by
  obtain ⟨t', ht'⟩ := partIso_dartLab hι (Or.inl hd) hl
  have := tmData_label_unique h1 h2 (htm j σ) hK hK' hι hd hl ht'
  rw [this] at ht'
  exact ht'

/-- **`glue_iff`, deterministic core.**  A time map `tm` given by `TmData` for all labels transports
gluing of edge endpoints in both directions. -/
theorem glue_iff_of_tmData {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ → ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) (p q : ℤ × Bool) :
    Glue ξ p q ↔ Glue η (tm p.1, p.2) (tm q.1, q.2) := by
  obtain ⟨j, σ⟩ := p
  obtain ⟨j', σ'⟩ := q
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨K, K', r, hKL, hK'L, hK, hK', ⟨d, hd, hl⟩, ⟨e, hde, hl'⟩⟩ :=
      exists_window_two_large hξ hη j σ j' σ' a.natAbs
    obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
    have hm := label_image h1 h2 htm hK hK' hι hd hl
    have hm' := label_image h1 h2 htm hK hK' hι hde hl'
    have haK : -(K : ℤ) ≤ a := by omega
    have hmin : a ≤ min j j' := ha
    have e1 := glue_mono ξ a (-(K : ℤ)) haK j j' (le_trans hmin (min_le_left _ _))
      (le_trans hmin (min_le_right _ _)) σ σ' he
    have e2 := (glue_at_iff_of_partIso hι hd hde hl hl' hm hm').1 e1
    exact ⟨-(K' : ℤ), le_min (dartLab_ge hm) (dartLab_ge hm'), e2⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨K, K', r, hKL, hK'L, hK, hK', ⟨d, hd, hl⟩, ⟨e, hde, hl'⟩⟩ :=
      exists_window_two_large hξ hη j σ j' σ' a.natAbs
    obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
    have hm := label_image h1 h2 htm hK hK' hι hd hl
    have hm' := label_image h1 h2 htm hK hK' hι hde hl'
    have haK : -(K' : ℤ) ≤ a := by omega
    have hmin : a ≤ min (tm j) (tm j') := ha
    have e1 := glue_mono η a (-(K' : ℤ)) haK (tm j) (tm j') (le_trans hmin (min_le_left _ _))
      (le_trans hmin (min_le_right _ _)) σ σ' he
    have e2 := (glue_at_iff_of_partIso hι hd hde hl hl' hm hm').2 e1
    exact ⟨-(K : ℤ), le_min (dartLab_ge hl) (dartLab_ge hl'), e2⟩

end BipolarBusemann

end
