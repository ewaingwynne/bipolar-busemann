module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasPast
public import BipolarBusemann.Internal.Section4.HatPrimeFinal
public import BipolarBusemann.Internal.Section4.MirrorClassGeo

/-!
# GEOm, part 5: `geo_functional`, modulo the stage-level region lemma (conditional helper)

`ae_hatMap'_mirror_planeSubBall`: almost surely, `hatMap' (shiftSeq ξ τ₁)` is the mirror of the plane sub-map class
of `Ψ ξ` on `ι(M̂'_{τ₁,∞})` (`bh_hatMap'` and `planeSubBall_mirror`, `E = hatEdges'`, `X = hatMissing'`).

`geo_functional_of_stage` (conditional): if the plane sub-map of `Ψ ξ` on `ι(M̂'_{τ₁,∞})` is a.s. the past ball
`ballPastSub` of some stage-level data `(D, X, ρ)` (the stage-level region lemma of §3.4.1, the only
hypothesis), then `geo_functional` holds with `G₁ := mirror ∘ G1pre D X ρ` and `G₂ := G2`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Internal.Section4 Internal.LocalLimit.Ball

/-- **Plane form of `hatMap'` at `τ₁`.** -/
theorem ae_hatMap'_mirror_planeSubBall (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), Nonempty (MirrorFaceMap I) ∧
      planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
          (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) =
        (hatMap' (shiftSeq ξ (tau1Z ξ))).map LocalMap.mirror := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [ae_mirrorWindows W, bh_hatMap' W,
    Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hW hbh hV hiso hVΨ
  obtain ⟨I, hF, htm, htm'⟩ := hW
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  refine ⟨I, hF, ?_⟩
  rw [hbh (tau1Z ξ)]
  exact planeSubBall_mirror hV hVΨ hx hiso I.tm htm htm' _ _ _


/-- The root of the mirrored sub-map is `λ_{τ̄₁}`: `ι(β_{τ₁}(1))` is the rightmost out-edge of `x̄₁`. -/
theorem ae_mirror_root (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ I : MirrorPlaneIso ξ (Transport.Psi ξ),
    I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ)) = tau1Z (Transport.Psi ξ) := by
  filter_upwards [ae_geo_root_quad W, Internal.LocalLimit.Exhaust.ae_vertexExh W] with ξ hRQ hV I
  obtain ⟨⟨hl, hr⟩, -⟩ := hRQ I
  obtain ⟨t, ht⟩ := leftOutPlane_isSome hV (tau1Z ξ) false
  have h1 : betaV ξ (tau1Z ξ) 1 = some t := ht
  have h2 := I.leftOut (tau1Z ξ) false
  rw [ht] at h2
  simp only [Option.map_some] at h2
  have hv : (Quot.mk (Glue (Transport.Psi ξ)) (I.tm (tau1Z ξ), false) : Vtx (Transport.Psi ξ)) =
      Quot.mk (Glue (Transport.Psi ξ)) (0, true) := leftOutPlane_vtx hl
  have hg : Glue (Transport.Psi ξ) (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue _ _ _).1 hv
  have h3 := rightOutPlane_glue (Transport.Psi ξ) hg
  simp only at h3
  rw [h1, Option.getD_some]
  have : rightOutPlane (Transport.Psi ξ) (I.tm (tau1Z ξ)) false = some (I.tm t) := h2.symm
  rw [this] at h3
  exact Option.some.inj (h3.trans hr)

/-- **`geo_functional`, modulo the stage-level region lemma** (conditional helper): the hypothesis `hreg` says
that the plane sub-map class of `Ψ ξ` on `ι(M̂'_{τ₁,∞})` (flags `ι(β^L ∪ β)`, root `ι(β_{τ₁}(1))`) is the past
ball of stage-level data `(D, X, ρ)`. -/
theorem geo_functional_of_stage (W : Weights) (D X : KState → Set ℕ) (ρ : KState → ℕ)
    (hreg : ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I)),
      planeSubBall (Transport.Psi ξ) (I.tm '' hatEdges' ξ (tau1Z ξ)) (I.tm '' hatMissing' ξ (tau1Z ξ))
          (I.tm ((betaV ξ (tau1Z ξ) 1).getD (tau1Z ξ))) = ballPastSub (Transport.Psi ξ) D X ρ) :
    ∃ (G₁ : (Set.Iic (0 : ℤ) → Step) → Option LocalMap) (G₂ : (Set.Ici (1 : ℤ) → Step) → Option LocalMap),
      Measurable G₁ ∧ Measurable G₂ ∧
      ∀ᵐ ξ ∂W.lawZ, hatMap' (shiftSeq ξ (tau1Z ξ)) = G₁ (fun j : Set.Iic (0 : ℤ) => Transport.Psi ξ j) ∧
        hatMap (shiftSeq ξ (tau1Z ξ)) = G₂ (fun j : Set.Ici (1 : ℤ) => Transport.Psi ξ j) := by
  refine ⟨fun ω => (G1pre D X ρ ω).map LocalMap.mirror, G2,
    measurable_optionMapMirror.comp (measurable_G1pre D X ρ), measurable_G2, ?_⟩
  filter_upwards [ae_hatMap'_mirror_planeSubBall W, hreg, ae_geo_future W] with ξ h1 h2 h3
  obtain ⟨I, hF, hI⟩ := h1
  refine ⟨?_, h3⟩
  rw [h2 I hF, ← G1pre_eq] at hI
  rw [hI, Option.map_map]
  simp [Function.comp_def, LocalMap.mirror_mirror]

end BipolarBusemann

end
