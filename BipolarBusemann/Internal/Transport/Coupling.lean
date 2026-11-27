module

public import Mathlib
public import BipolarBusemann.Internal.Transport.Recover
public import BipolarBusemann.Internal.Transport.CouplingPlane
public import BipolarBusemann.Internal.LocalLimit.Reflect
public import BipolarBusemann.Internal.Mirror.Local
public import BipolarBusemann.Frozen.Walk.Weights_dual

/-!
# The reflection coupling `Ψ` (packet LL-T3, COUP)

`Psi ξ := Phi (mirror (ballOfPlane ξ 0))` reads the walk of the mirror image of the plane map of `ξ`.

* `coup_law`: `(W.lawZ).map Psi = W.dual.lawZ`;
* `coup_iso`: almost surely, the plane map of `Psi ξ` is the mirror image of the plane map of `ξ`;
* `aemeasurable_Psi`: `Psi` is almost everywhere measurable.

The proof is Lemma 2.14 (`Internal.LocalLimit.Reflect.lemma_2_14`, the sealed `lemma_2_14`) together with walk
recovery (`ae_phi_ballOfPlane`) for the dual weights: the set `G = {m | PhiT m recovers m}` is measurable
(`measurableSet_G`) and has full measure for the dual plane law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BipolarBusemann

namespace Transport

open Internal.LocalLimit.Ball Internal.LocalLimit.Exhaust

/-- **The coupling** `Ψ`: the walk recovered from the mirror image of the plane map of `ξ` (junk `east`
walk if the plane map does not exist). -/
def Psi (ξ : ℤ → Step) : ℤ → Step :=
  match ballOfPlane ξ 0 with
  | some m => PhiT m.mirror
  | none => fun _ => Step.east

theorem Psi_of_eq {ξ : ℤ → Step} {m : LocalMap} (h : ballOfPlane ξ 0 = some m) :
    Psi ξ = PhiT m.mirror := by
  simp [Psi, h]

/-- The set of points of `LocalMap` whose recovered walk has them as its plane map. -/
def RecoveredSet : Set LocalMap := {m | ∀ r, PhiT m ∈ cylF r (m.1 r)}

theorem measurableSet_G : MeasurableSet RecoveredSet := by
  have : RecoveredSet = ⋂ r : ℕ, ⋃ c : BallClass,
      (PhiT ⁻¹' cylF r c) ∩ {m : LocalMap | m.ball r = c} := by
    ext m
    simp [RecoveredSet, LocalMap.ball]
  rw [this]
  exact MeasurableSet.iInter fun r => MeasurableSet.iUnion fun c =>
    (measurable_PhiT (measurableSet_cylF r c)).inter (measurableSet_ball_eq r c)

theorem ae_PhiT_g (W : Weights) {g : (ℤ → Step) → LocalMap}
    (hae : ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 = some (g ξ)) : ∀ᵐ ξ ∂W.lawZ, PhiT (g ξ) = ξ := by
  filter_upwards [ae_phi_ballOfPlane W, hae] with ξ h1 h2
  exact ((Phi_eq_some_iff _ _).1 (h1 _ h2)).2

theorem ae_g_mem_G (W : Weights) {g : (ℤ → Step) → LocalMap}
    (hae : ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 = some (g ξ)) : ∀ᵐ ξ ∂W.lawZ, g ξ ∈ RecoveredSet := by
  filter_upwards [ae_vertexExh W, ae_PhiT_g W hae, hae] with ξ hV h1 h2 r
  rw [h1]
  exact (planeCyl_iff_cylF hV r _).1 ⟨g ξ, h2, rfl⟩

theorem aemeasurable_Psi (W : Weights) : AEMeasurable Psi W.lawZ := by
  obtain ⟨g, hg, hae⟩ := exists_measurable_plane W
  refine ⟨fun ξ => PhiT (g ξ).mirror,
    measurable_PhiT.comp (LocalMap.measurable_mirror.comp hg), ?_⟩
  filter_upwards [hae] with ξ h
  exact Psi_of_eq h

/-- **COUP (a).**  `Ψ` pushes the law of the `Ω`-walk to the law of the `Ω*`-walk. -/
theorem coup_law (W : Weights) : W.lawZ.map Psi = W.dual.lawZ := by
  obtain ⟨g, hg, hae⟩ := exists_measurable_plane W
  obtain ⟨g', hg', hae'⟩ := exists_measurable_plane W.dual
  have h214 := Internal.LocalLimit.Reflect.lemma_2_14 W _ _ (isPlaneLaw_map W hg hae)
    (isPlaneLaw_map W.dual hg' hae')
  have hPsi : Psi =ᵐ[W.lawZ] fun ξ => PhiT (g ξ).mirror := by
    filter_upwards [hae] with ξ h
    exact Psi_of_eq h
  rw [Measure.map_congr hPsi]
  have e1 : W.lawZ.map (fun ξ => PhiT (g ξ).mirror) =
      (W.lawZ.map (LocalMap.mirror ∘ g)).map PhiT := by
    rw [Measure.map_map measurable_PhiT (LocalMap.measurable_mirror.comp hg)]
    rfl
  rw [e1, ← Measure.map_map LocalMap.measurable_mirror hg, h214,
    Measure.map_map measurable_PhiT hg']
  have e2 : (PhiT ∘ g') =ᵐ[W.dual.lawZ] id := by
    filter_upwards [ae_PhiT_g W.dual hae'] with η h
    exact h
  rw [Measure.map_congr e2, Measure.map_id]

/-- **COUP (b).**  Almost surely the plane map of `Ψ ξ` is the mirror image of the plane map of `ξ`. -/
theorem coup_iso (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ballOfPlane (Psi ξ) 0 = (ballOfPlane ξ 0).map LocalMap.mirror := by
  obtain ⟨g, hg, hae⟩ := exists_measurable_plane W
  obtain ⟨g', hg', hae'⟩ := exists_measurable_plane W.dual
  have h214 := Internal.LocalLimit.Reflect.lemma_2_14 W _ _ (isPlaneLaw_map W hg hae)
    (isPlaneLaw_map W.dual hg' hae')
  have hmap : W.dual.lawZ.map g' = W.lawZ.map (LocalMap.mirror ∘ g) := by
    rw [← h214, Measure.map_map LocalMap.measurable_mirror hg]
  have hν : W.dual.lawZ.map g' RecoveredSetᶜ = 0 := by
    rw [Measure.map_apply hg' measurableSet_G.compl]
    exact ae_iff.1 (ae_g_mem_G W.dual hae')
  rw [hmap] at hν
  have hG : ∀ᵐ ξ ∂W.lawZ, (g ξ).mirror ∈ RecoveredSet :=
    ae_of_ae_map (LocalMap.measurable_mirror.comp hg).aemeasurable (ae_iff.2 hν)
  filter_upwards [hG, hae] with ξ h1 h2
  rw [Psi_of_eq h2, h2]
  exact ballOfPlane_eq_of_cylF h1

end Transport

end BipolarBusemann

end
