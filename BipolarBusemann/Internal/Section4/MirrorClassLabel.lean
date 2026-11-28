module

public import Mathlib
public import BipolarBusemann.Internal.Transport.TimeMap
public import BipolarBusemann.Internal.Section4.PlaneSubDef
public import BipolarBusemann.Internal.Section4.MirrorClassRestrict

/-!
# Labels and sub-map edge sets under the window partial isomorphism (packet T3b)

* `planeSubSet ξ a k T`: the edges of the stage `m_{a,a+k}` whose plane times lie in `T`;
* `partIso_label_tm`: a window `PartIso` carries the dart labelled `(t, σ)` to the dart labelled `(tm t, σ)`;
* `window_sub_corr`: the window partial isomorphism corresponds `planeSubSet ξ _ _ T` with
  `planeSubSet η _ _ (tm '' T)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- The edges of the stage `m_{a,a+k}` of `ξ` whose plane times lie in `T`. -/
def planeSubSet (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (T : Set ℤ) : Set ℕ :=
  {e | ∃ t ∈ T, planeEdgeTime ξ a k e = some t}

/-- A window partial isomorphism carries the dart labelled `(t, σ)` to the dart labelled `(tm t, σ)`. -/
theorem partIso_label_tm {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ ≃ ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {K K' r : ℕ} (hK : ξ ∈ GEv K r)
    (hK' : η ∈ GEv K' r)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)} (hd : d ∈ (winRF ξ K).Reach r)
    {t : ℤ} {σ : Bool} (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, σ)) :
    dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (tm t, σ) := by
  obtain ⟨t', ht'⟩ := partIso_dartLab hι (Or.inl hd) hl
  have := tmData_label_unique h1 h2 (htm t σ) hK hK' hι hd hl ht'
  rw [this] at ht'
  exact ht'

/-- **The window partial isomorphism corresponds the edge sets.** -/
theorem window_sub_corr {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {tm : ℤ ≃ ℤ}
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j)) {K K' r : ℕ} (hK : ξ ∈ GEv K r)
    (hK' : η ∈ GEv K' r)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι) (T : Set ℤ) :
    ∀ d ∈ (winRF ξ K).Reach r, (d.1 / 2 ∈ planeSubSet ξ (-(K : ℤ)) (2 * K) T ↔
      (ι d).1 / 2 ∈ planeSubSet η (-(K' : ℤ)) (2 * K') (tm '' T)) := by
  intro d hd
  constructor
  · rintro ⟨t, ht, he⟩
    have hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (t, d.1 % 2 == 1) := by
      unfold dartLab; rw [he]; rfl
    have := partIso_label_tm h1 h2 htm hK hK' hι hd hl
    unfold dartLab at this
    obtain ⟨t', ht', e⟩ := Option.map_eq_some_iff.1 this
    have e1 : t' = tm t := (Prod.mk.inj e).1
    exact ⟨tm t, ⟨t, ht, rfl⟩, by rw [← e1]; exact ht'⟩
  · rintro ⟨t', ⟨t0, ht0, rfl⟩, he'⟩
    have hlη : dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (tm t0, (ι d).1 % 2 == 1) := by
      unfold dartLab; rw [he']; rfl
    obtain ⟨-, hpres'⟩ := dartLab_present _ _ _ _ hlη
    have hd' : d ∈ (winRF ξ K).mirror.Keep r := by rw [RFMapOn.Keep_mirror]; exact Or.inl hd
    have hmiss : ((stage ξ (-(K : ℤ)) (2 * K)).edge (d.1 / 2)).missing = false :=
      (hι.miss d hd').symm.trans hpres'
    have hlt : d.1 / 2 < (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).E.length := by
      have := d.2
      change d.1 < 2 * (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).E.length at this
      omega
    obtain ⟨i, hi, he0⟩ := edgeTime_present (shiftSeq ξ (-(K : ℤ))) (2 * K) hlt hmiss
    have hpe : planeEdgeTime ξ (-(K : ℤ)) (2 * K) (d.1 / 2) = some (-(K : ℤ) + i) :=
      planeEdgeTime_of_some he0
    have hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (-(K : ℤ) + i, d.1 % 2 == 1) := by
      unfold dartLab; rw [hpe]; rfl
    have h3 := partIso_label_tm h1 h2 htm hK hK' hι hd hl
    rw [hlη] at h3
    have e1 : tm t0 = tm (-(K : ℤ) + i) := (Prod.mk.inj (Option.some.inj h3)).1
    have e2 : t0 = -(K : ℤ) + i := tm.injective e1
    exact ⟨t0, ht0, by rw [e2]; exact hpe⟩

end BipolarBusemann

end
