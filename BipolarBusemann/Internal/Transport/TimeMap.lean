module

public import Mathlib
public import BipolarBusemann.Internal.Transport.WindowLabel

/-!
# The time map of a mirror isomorphism (packet LL-T4c2)

For plane sequences `ξ`, `η` with balls `x` and `x.mirror` the time map `tm : ℤ ≃ ℤ` sends the time `j` of an
edge of `ξ` to the time of the image edge under any admissible window partial isomorphism.

* `TmData ξ η j σ t`: some admissible window data sends the dart labelled `(j, σ)` to a dart labelled `(t, σ)`;
* `TmGood ξ η f`: `f 0 = 0` and `TmData ξ η j σ (f j)` for all labels;
* `tmData_label_unique`: functionality (from `window_label_agree`);
* `exists_tmGood`: existence of `f`;
* `tm_symm`: `g ∘ f = id` for the swapped data;
* `exists_tm`: the time bijection.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState

/-- Some admissible window data sends the dart labelled `(j, σ)` to a dart labelled `(t, σ)`. -/
def TmData (ξ η : ℤ → Step) (j : ℤ) (σ : Bool) (t : ℤ) : Prop :=
  ∃ K K' r : ℕ, ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
    ∃ ι, PartIso (winRF ξ K).mirror (winRF η K') r ι ∧
      ∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) ∧
        dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (t, σ)

/-- `f` is a time map: `f 0 = 0` and every label `(j, σ)` is sent to `(f j, σ)` by admissible data. -/
def TmGood (ξ η : ℤ → Step) (f : ℤ → ℤ) : Prop :=
  f 0 = 0 ∧ ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (f j)

theorem xor1_mod_two_aux (x : ℕ) : (x ^^^ 1) % 2 = 1 - x % 2 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [xor1_even]; omega
  · rw [xor1_odd]; omega

/-- The label of the reverse dart. -/
theorem dartLab_xor1 (ξ : ℤ → Step) (a : ℤ) (k d : ℕ) {t : ℤ} {σ : Bool}
    (h : dartLab ξ a k d = some (t, σ)) : dartLab ξ a k (d ^^^ 1) = some (t, !σ) := by
  obtain ⟨i, hik, hlam, ht, hσ⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h
  refine (dartLab_eq_some _ _ _ _ _ _).2 ⟨i, hik, by rw [xor1_div]; exact hlam, ht, ?_⟩
  rw [xor1_mod_two_aux]
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h0 <;> simp [h0] at hσ ⊢ <;> simp [hσ]

/-- Two labels have darts in `Reach r` of a common admissible window, for all large `r`. -/
theorem exists_data_two {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η)
    (j₁ : ℤ) (σ₁ : Bool) (j₂ : ℤ) (σ₂ : Bool) :
    ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ K K' : ℕ, ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
      (∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j₁, σ₁)) ∧
      (∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j₂, σ₂)) := by
  obtain ⟨r1, K1, h1⟩ := exists_window_for_label ξ j₁ σ₁
  obtain ⟨r2, K2, h2⟩ := exists_window_for_label ξ j₂ σ₂
  refine ⟨max r1 r2, fun r hr => ?_⟩
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ r
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη r
  have hK : K1 ≤ max (max K1 K2) Kr := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : K2 ≤ max (max K1 K2) Kr := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨max (max K1 K2) Kr, K'r, hKr _ (le_max_right _ _), hK'r _ le_rfl, ?_, ?_⟩
  · exact h1 _ hK r (le_trans (le_max_left _ _) hr)
  · exact h2 _ hK2 r (le_trans (le_max_right _ _) hr)

/-- **Functionality of the time map.** -/
theorem tmData_label_unique {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {j : ℤ} {σ : Bool} {t : ℤ} (hD : TmData ξ η j σ t)
    {K K' r : ℕ} (hK : ξ ∈ GEv K r) (hK' : η ∈ GEv K' r)
    {ι : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length) →
      Fin (2 * (stage η (-(K' : ℤ)) (2 * K')).E.length)}
    (hι : PartIso (winRF ξ K).mirror (winRF η K') r ι)
    {d : Fin (2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length)} (hd : d ∈ (winRF ξ K).Reach r)
    (hl : dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ)) {t' : ℤ}
    (hl' : dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (t', σ)) : t' = t := by
  obtain ⟨K1, K1', r1, hK1, hK1', ι1, hι1, d1, hd1, hl1, hl1'⟩ := hD
  obtain ⟨t0, ha, hb⟩ := window_label_agree h1 h2 hK hK' hK1 hK1' hι hι1 hd hd1 hl hl1
  rw [ha] at hl'
  rw [hb] at hl1'
  have e1 := (Prod.mk.inj (Option.some.inj hl')).1
  have e2 := (Prod.mk.inj (Option.some.inj hl1')).1
  omega

/-- For every time `j`, the labels `(j, false)` and `(j, true)` have a common image time. -/
theorem exists_tmData_both {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) (j : ℤ) :
    ∃ t, TmData ξ η j false t ∧ TmData ξ η j true t := by
  obtain ⟨r0, hr0⟩ := exists_data_two hξ hη j false j true
  obtain ⟨K, K', hK, hK', ⟨d1, hd1, hl1⟩, ⟨d2, hd2, hl2⟩⟩ := hr0 r0 le_rfl
  obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
  obtain ⟨t1, ht1⟩ := partIso_dartLab hι (Or.inl hd1) hl1
  obtain ⟨t2, ht2⟩ := partIso_dartLab hι (Or.inl hd2) hl2
  have hx := dartLab_xor1 _ _ _ _ hl1
  have hd21 : d2.1 = d1.1 ^^^ 1 := dartLab_inj _ _ _ hl2 hx
  have hinv : ι d2 = (winRF η K').edgeInv (ι d1) := by
    have : d2 = (winRF ξ K).mirror.edgeInv d1 := Fin.ext hd21
    rw [this]
    exact hι.inv d1 (by rw [RFMapOn.Reach_mirror]; exact hd1)
  have hx' := dartLab_xor1 _ _ _ _ ht1
  have hh : (ι d2).1 = (ι d1).1 ^^^ 1 := by rw [hinv]; rfl
  rw [hh] at ht2
  have e : (t2, true) = (t1, !false) := Option.some.inj (ht2.symm.trans hx')
  have e2 : t2 = t1 := (Prod.mk.inj e).1
  subst e2
  refine ⟨t2, ⟨K, K', r0, hK, hK', ι, hι, d1, hd1, hl1, ht1⟩, ⟨K, K', r0, hK, hK', ι, hι, d2, hd2, hl2, ?_⟩⟩
  rw [hh]; exact ht2

/-- The root dart of the window map carries the label `(0, false)`. -/
theorem dartLab_root (ξ : ℤ → Step) (K : ℕ) :
    dartLab ξ (-(K : ℤ)) (2 * K) (winRF ξ K).root.1 = some (0, false) := by
  rw [dartLab_eq_some]
  refine ⟨K, by omega, ?_, by omega, ?_⟩
  · change lamId (shiftSeq ξ (-(K : ℤ))) K = 2 * lamId (shiftSeq ξ (-(K : ℤ))) K / 2
    omega
  · change false = decide (2 * lamId (shiftSeq ξ (-(K : ℤ))) K % 2 = 1)
    simp

/-- The time map exists. -/
theorem exists_tmGood {ξ η : ℤ → Step} {x : LocalMap} (hξ : VertexExh ξ) (hη : VertexExh η)
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ f : ℤ → ℤ, TmGood ξ η f := by
  choose t ht using exists_tmData_both hξ hη h1 h2
  refine ⟨t, ?_, fun j σ => by cases σ; exacts [(ht j).1, (ht j).2]⟩
  obtain ⟨Kr, hKr⟩ := exists_GEv_of_vertexExh hξ 0
  obtain ⟨K'r, hK'r⟩ := exists_GEv_of_vertexExh hη 0
  have hK := hKr _ le_rfl
  have hK' := hK'r _ le_rfl
  obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
  have hroot := dartLab_root ξ Kr
  have hroot' := dartLab_root η K'r
  have hd : (winRF ξ Kr).root ∈ (winRF ξ Kr).Reach 0 := root_mem_Reach _ _
  have him : ι (winRF ξ Kr).root = (winRF η K'r).root := hι.root
  rw [← him] at hroot'
  exact (tmData_label_unique h1 h2 (ht 0).1 hK hK' hι hd hroot hroot').symm

/-- **Symmetry.**  The time maps of the swapped data are mutually inverse. -/
theorem tm_symm {ξ η : ℤ → Step} {x : LocalMap} (h1 : ballOfPlane ξ 0 = some x)
    (h2 : ballOfPlane η 0 = some x.mirror) {f g : ℤ → ℤ} (hf : TmGood ξ η f)
    (hg : TmGood η ξ g) (j : ℤ) : g (f j) = j := by
  have h1' : ballOfPlane ξ 0 = some x.mirror.mirror := by rw [LocalMap.mirror_mirror]; exact h1
  obtain ⟨K, K', r, hK, hK', ι, hι, d, hd, hl, hl'⟩ := hf.2 j false
  obtain ⟨κ, hκ⟩ := exists_window_partIso (ξ := η) (η := ξ) (x := x.mirror) h2 h1' hK' hK
  have hdr : d ∈ (winRF ξ K).mirror.Reach r := by rw [RFMapOn.Reach_mirror]; exact hd
  have hid : ι d ∈ (winRF η K').Reach r := hι.maps_reach hdr
  obtain ⟨t', ht'⟩ := partIso_dartLab hκ (Or.inl hid) hl'
  have e1 : t' = g (f j) :=
    tmData_label_unique h2 h1' (hg.2 (f j) false) hK' hK hκ hid hl' ht'
  have hcomp : PartIso (winRF ξ K).mirror (winRF ξ K).mirror r (κ ∘ ι) :=
    hι.comp hκ.mirror_both
  have hid' := hcomp.unique (PartIso.refl _ r) d (by rw [RFMapOn.Keep_mirror]; exact Or.inl hd)
  have hκd : κ (ι d) = d := hid'
  rw [hκd, hl] at ht'
  have := Option.some.inj ht'
  rw [e1] at this
  exact ((Prod.mk.inj this).1).symm

/-- **The time bijection (II-1, time part).** -/
theorem exists_tm {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η) {x : LocalMap}
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) :
    ∃ tm : ℤ ≃ ℤ, tm 0 = 0 ∧ ∀ (j : ℤ) (σ : Bool), ∃ K K' r : ℕ, ξ ∈ GEv K r ∧ η ∈ GEv K' r ∧
      ∃ ι, PartIso (winRF ξ K).mirror (winRF η K') r ι ∧
        ∃ d ∈ (winRF ξ K).Reach r, dartLab ξ (-(K : ℤ)) (2 * K) d.1 = some (j, σ) ∧
          dartLab η (-(K' : ℤ)) (2 * K') (ι d).1 = some (tm j, σ) := by
  have h1' : ballOfPlane ξ 0 = some x.mirror.mirror := by rw [LocalMap.mirror_mirror]; exact h1
  obtain ⟨f, hf⟩ := exists_tmGood hξ hη h1 h2
  obtain ⟨g, hg⟩ := exists_tmGood hη hξ h2 h1'
  refine ⟨⟨f, g, tm_symm h1 h2 hf hg, ?_⟩, hf.1, hf.2⟩
  intro j
  exact tm_symm h2 h1' hg hf j

end BipolarBusemann

end
