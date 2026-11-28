module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceFactorAbs
public import BipolarBusemann.Internal.Section4.SliceFactorBorel
public import BipolarBusemann.Internal.Section4.SliceMeasPath

/-!
# C3b-factor: the measurable factors `ΦL`, `ΦR` of `slices_determined`

* `exists_measurable_factor_shift`: a countable family of a.e. measurable pairs `(Q m, G m)` on a
  probability-free measure space that is rigid along `Q` on an a.e. set factors through a single Borel map
  `Φ` (`Ω = (ℤ → Step) × ℤ`, `q (ξ, m) = Q m ξ`, `G (ξ, m) = G m ξ`, `exists_measurable_factor`).
* `slices_determined_of_rigid`: **conditional helper** (not the interface statement `slices_determined`).
  Hypotheses: a measurable version of every `qGeod` (`QGeodMeasAE`), an a.e. set `Good` of walks, and the two
  rigidity statements of the interface (`slice_eq_of_side_eq_right`, `slice_eq_of_side_eq_left`) for walks in
  `Good`.  Conclusion: the uniform measurable factors `ΦL d`, `ΦR d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- **Measurable factor along a family of a.e. measurable pairs.** -/
theorem exists_measurable_factor_shift {μ : Measure (ℤ → Step)} {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [Nonempty β] (Q : ℤ → (ℤ → Step) → α) (G : ℤ → (ℤ → Step) → β) (Good : (ℤ → Step) → Prop)
    (hQ : ∀ m, AEMeasurable (Q m) μ) (hG : ∀ m, AEMeasurable (G m) μ)
    (hgood : ∀ᵐ ξ ∂μ, Good ξ)
    (hrig : ∀ ξ ξ', Good ξ → Good ξ' → ∀ m m', Q m ξ = Q m' ξ' → G m ξ = G m' ξ') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ᵐ ξ ∂μ, ∀ m, G m ξ = Φ (Q m ξ) := by
  have hae : ∀ᵐ ξ ∂μ, Good ξ ∧ ∀ m, Q m ξ = (hQ m).mk (Q m) ξ ∧ G m ξ = (hG m).mk (G m) ξ := by
    have h1 : ∀ᵐ ξ ∂μ, ∀ m, Q m ξ = (hQ m).mk (Q m) ξ := ae_all_iff.2 fun m => (hQ m).ae_eq_mk
    have h2 : ∀ᵐ ξ ∂μ, ∀ m, G m ξ = (hG m).mk (G m) ξ := ae_all_iff.2 fun m => (hG m).ae_eq_mk
    filter_upwards [hgood, h1, h2] with ξ a b c
    exact ⟨a, fun m => ⟨b m, c m⟩⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  set T₀ : Set (ℤ → Step) := Nᶜ with hT₀def
  have hT₀good : ∀ ξ ∈ T₀, Good ξ ∧ ∀ m, Q m ξ = (hQ m).mk (Q m) ξ ∧ G m ξ = (hG m).mk (G m) ξ := by
    intro ξ hξ
    by_contra h
    exact hξ (hNsub h)
  have hqm : Measurable fun ω : (ℤ → Step) × ℤ => (hQ ω.2).mk (Q ω.2) ω.1 :=
    measurable_from_prod_countable_left (fun m => (hQ m).measurable_mk)
  have hGm : Measurable fun ω : (ℤ → Step) × ℤ => (hG ω.2).mk (G ω.2) ω.1 :=
    measurable_from_prod_countable_left (fun m => (hG m).measurable_mk)
  obtain ⟨Φ, hΦ, hΦT⟩ := exists_measurable_factor hqm hGm (T₀ ×ˢ Set.univ) (hNm.compl.prod MeasurableSet.univ)
    (by
      rintro ⟨ξ, m⟩ ⟨hξ, -⟩ ⟨ξ', m'⟩ ⟨hξ', -⟩ hq
      obtain ⟨g1, h1⟩ := hT₀good ξ hξ
      obtain ⟨g2, h2⟩ := hT₀good ξ' hξ'
      have hq' : Q m ξ = Q m' ξ' := by rw [(h1 m).1, (h2 m').1]; exact hq
      have := hrig ξ ξ' g1 g2 m m' hq'
      simp only
      rw [← (h1 m).2, ← (h2 m').2]; exact this)
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hN0 : ∀ᵐ ξ ∂μ, ξ ∈ T₀)] with ξ hξ m
  obtain ⟨-, h1⟩ := hT₀good ξ hξ
  have := hΦT (ξ, m) ⟨hξ, Set.mem_univ _⟩
  simp only at this
  rw [(h1 m).2, this, ← (h1 m).1]

/-- **Conditional helper** (not the interface statement `slices_determined`).  The uniform measurable
factors of the slices through the side classes, from a measurable version of every `qGeod` (`hgeo`), an
a.e. set `Good` of walks (the walks of `SliceGood`) and the two rigidity statements of the interface
(`slice_eq_of_side_eq_right`, `slice_eq_of_side_eq_left`) for walks in `Good`. -/
theorem slices_determined_of_rigid {μ : Measure (ℤ → Step)} (X : XDPKind) (left : Bool)
    (Good : (ℕ → Step) → Prop) (hgeo : ∀ k : ℤ, QGeodMeasAE μ X left k)
    (hgood : ∀ᵐ ξ ∂μ, Good (shiftSeq ξ 0))
    (hrigR : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X false ζ m = qSideMap left X false ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d))
    (hrigL : ∀ {ζ ζ' : ℕ → Step}, Good ζ → Good ζ' → ∀ {m m' : ℤ},
      qSideMap left X true ζ m = qSideMap left X true ζ' m' → ∀ d : ℕ,
        sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d)) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧
      (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂μ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) =
          ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) =
          ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  have hR : ∀ d : ℕ, ∃ Φ : Option LocalMap → Option MapWM, Measurable Φ ∧ ∀ᵐ ξ ∂μ, ∀ m : ℤ,
      sliceG left X (shiftSeq ξ 0) (m + 1 + d) = Φ (qSideMap left X false (shiftSeq ξ 0) m) := by
    intro d
    refine exists_measurable_factor_shift (μ := μ)
      (fun m ξ => qSideMap left X false (shiftSeq ξ 0) m)
      (fun m ξ => sliceG left X (shiftSeq ξ 0) (m + 1 + d)) (fun ξ => Good (shiftSeq ξ 0))
      (fun m => aemeasurable_qSideMap_shift (hgeo m) false)
      (fun m => aemeasurable_sliceG_shift (hgeo _) (hgeo _)) hgood
      (fun ξ ξ' h h' m m' hq => hrigR h h' hq d)
  have hL : ∀ d : ℕ, ∃ Φ : Option LocalMap → Option MapWM, Measurable Φ ∧ ∀ᵐ ξ ∂μ, ∀ m : ℤ,
      sliceG left X (shiftSeq ξ 0) (m - d) = Φ (qSideMap left X true (shiftSeq ξ 0) m) := by
    intro d
    refine exists_measurable_factor_shift (μ := μ)
      (fun m ξ => qSideMap left X true (shiftSeq ξ 0) m)
      (fun m ξ => sliceG left X (shiftSeq ξ 0) (m - d)) (fun ξ => Good (shiftSeq ξ 0))
      (fun m => aemeasurable_qSideMap_shift (hgeo m) true)
      (fun m => aemeasurable_sliceG_shift (hgeo _) (hgeo _)) hgood
      (fun ξ ξ' h h' m m' hq => hrigL h h' hq d)
  choose ΦR hΦR hR' using hR
  choose ΦL hΦL hL' using hL
  refine ⟨ΦL, ΦR, hΦL, hΦR, ?_⟩
  filter_upwards [ae_all_iff.2 hR', ae_all_iff.2 hL'] with ξ h1 h2 m
  exact ⟨fun d => h2 d m, fun d => h1 d m⟩

end BipolarBusemann.Internal.Section4
