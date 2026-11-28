module

public import Mathlib
public import BipolarBusemann.Internal.Section4.MirrorClassSub
public import BipolarBusemann.Internal.Transport.MirrorFace

/-!
# Class transport of plane sub-maps under the mirror (packet T3b)

* `planeSubBall_mirror`: for time maps `tm` given by window data (`TmData`) in both directions,
  `planeSubBall η (tm '' E) (tm '' X) (tm root) = (planeSubBall ξ E X root).map LocalMap.mirror`;
* `ae_mirrorWindows`: almost surely, `ξ` and `Psi ξ` have a `MirrorPlaneIso` with a `MirrorFaceMap` whose time
  bijection has window data in both directions.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open Internal.LocalLimit.Ball KState Internal.Section4

/-- The label of the root dart of the window map. -/
theorem dartLab_root_dart (ξ : ℤ → Step) (K : ℕ) {j : ℤ} (h1 : -(K : ℤ) ≤ j) (h2 : j ≤ K) :
    dartLab ξ (-(K : ℤ)) (2 * K) (2 * lamId (shiftSeq ξ (-(K : ℤ))) (j - -(K : ℤ)).toNat) =
      some (j, false) := by
  rw [dartLab_eq_some]
  refine ⟨(j - -(K : ℤ)).toNat, by omega, ?_, by omega, ?_⟩
  · omega
  · simp

theorem dart_eq_of_label_root (ξ : ℤ → Step) (K : ℕ) {j : ℤ} {d : ℕ}
    (h : dartLab ξ (-(K : ℤ)) (2 * K) d = some (j, false)) :
    d = 2 * lamId (shiftSeq ξ (-(K : ℤ))) (j - -(K : ℤ)).toNat := by
  obtain ⟨i, hik, hlam, ht, hσ⟩ := (dartLab_eq_some _ _ _ _ _ _).1 h
  have hi : i = (j - -(K : ℤ)).toNat := by omega
  rw [← hi, hlam]
  have : d % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h0
    · exact h0
    · simp [h0] at hσ
  omega

/-- **Class transport of plane sub-maps** (CT).  The radius-`r` ball of the restriction to the edges in `E` of
a stage of `ξ`, with root `λ_root`, and that of the restriction to the edges in `tm '' E` of a stage of `η`,
with root `λ_{tm root}`, are mirror images. -/
theorem planeSubBall_mirror {ξ η : ℤ → Step} (hξ : VertexExh ξ) (hη : VertexExh η) {x : LocalMap}
    (h1 : ballOfPlane ξ 0 = some x) (h2 : ballOfPlane η 0 = some x.mirror) (tm : ℤ ≃ ℤ)
    (htm : ∀ (j : ℤ) (σ : Bool), TmData ξ η j σ (tm j))
    (htm' : ∀ (j : ℤ) (σ : Bool), TmData η ξ j σ (tm.symm j))
    (E X : Set ℤ) (root : ℤ) :
    planeSubBall η (tm '' E) (tm '' X) (tm root) = (planeSubBall ξ E X root).map LocalMap.mirror := by
  have _ := htm'
  by_cases hroot : root ∈ E
  swap
  · have hroot' : tm root ∉ tm '' E := fun ⟨e, he, h⟩ => hroot (tm.injective h ▸ he)
    rw [planeSubBall_eq_none hroot, planeSubBall_eq_none hroot']
    rfl
  have hroot' : tm root ∈ tm '' E := ⟨root, hroot, rfl⟩
  obtain ⟨x0, hx0⟩ := planeSubBall_exists hξ E X hroot
  obtain ⟨x1, hx1⟩ := planeSubBall_exists hη (tm '' E) (tm '' X) hroot'
  rw [hx0, hx1]
  refine congrArg some (Subtype.ext (funext fun r => ?_))
  show x1.1 r = BallClass.mirror (x0.1 r)
  obtain ⟨A, B, hAr, hst⟩ := planeSub_class_stable hξ hroot hx0 r
  obtain ⟨A', B', hAr', hst'⟩ := planeSub_class_stable hη hroot' hx1 r
  obtain ⟨ρ, K0, hlab⟩ := exists_window_for_label ξ root false
  obtain ⟨KG, hKG⟩ := exists_GEv_of_vertexExh hξ (ρ + r)
  obtain ⟨KG', hKG'⟩ := exists_GEv_of_vertexExh hη (ρ + r)
  obtain ⟨K, hK0, hKG1, hKA, hKB, hKr1, hKr2⟩ : ∃ K : ℕ, K0 ≤ K ∧ KG ≤ K ∧ -A ≤ (K : ℤ) ∧
      B ≤ (K : ℤ) ∧ -root ≤ (K : ℤ) ∧ root ≤ (K : ℤ) :=
    ⟨max (max K0 KG) (max (-A).toNat (max B.toNat (max (-root).toNat root.toNat))), by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  obtain ⟨K', hK0', hKA', hKB', hKr1', hKr2'⟩ : ∃ K' : ℕ, KG' ≤ K' ∧ -A' ≤ (K' : ℤ) ∧
      B' ≤ (K' : ℤ) ∧ -(tm root) ≤ (K' : ℤ) ∧ tm root ≤ (K' : ℤ) :=
    ⟨max KG' (max (-A').toNat (max B'.toNat (max (-(tm root)).toNat (tm root).toNat))), by omega,
      by omega, by omega, by omega, by omega⟩
  have hK : ξ ∈ GEv K (ρ + r) := hKG K hKG1
  have hK' : η ∈ GEv K' (ρ + r) := hKG' K' hK0'
  obtain ⟨ι, hι⟩ := exists_window_partIso h1 h2 hK hK'
  obtain ⟨N, Aw, ⟨KW⟩⟩ := planeSub_exists_ksub ξ E X hroot (a := -(K : ℤ)) (k := 2 * K)
    (by omega) (by omega)
  obtain ⟨N', Aw', ⟨KW'⟩⟩ := planeSub_exists_ksub η (tm '' E) (tm '' X) hroot' (a := -(K' : ℤ))
    (k := 2 * K') (by omega) (by omega)
  have hc1 : ballCls Aw r = x0.1 r := hst (-(K : ℤ)) (2 * K) (by omega) (by omega) N Aw KW
  have hc2 : ballCls Aw' r = x1.1 r := hst' (-(K' : ℤ)) (2 * K') (by omega) (by omega) N' Aw' KW'
  -- the root darts
  have hρ0 : 2 * lamId (shiftSeq ξ (-(K : ℤ))) (root - -(K : ℤ)).toNat <
      2 * (stage ξ (-(K : ℤ)) (2 * K)).E.length := by
    have := lamId_lt_ext (shiftSeq ξ (-(K : ℤ))) (show (root - -(K : ℤ)).toNat ≤ 2 * K by omega)
    change _ < 2 * (stageN (shiftSeq ξ (-(K : ℤ))) (2 * K)).E.length
    omega
  have hρ0' : 2 * lamId (shiftSeq η (-(K' : ℤ))) (tm root - -(K' : ℤ)).toNat <
      2 * (stage η (-(K' : ℤ)) (2 * K')).E.length := by
    have := lamId_lt_ext (shiftSeq η (-(K' : ℤ))) (show (tm root - -(K' : ℤ)).toNat ≤ 2 * K' by omega)
    change _ < 2 * (stageN (shiftSeq η (-(K' : ℤ))) (2 * K')).E.length
    omega
  obtain ⟨d, hdρ, hdl⟩ := hlab K (by omega) ρ le_rfl
  have hd0 : d = ⟨_, hρ0⟩ := Fin.ext (dart_eq_of_label_root ξ K hdl)
  have hdR : d ∈ (winRF ξ K).Reach (ρ + r) := Reach_mono _ (by omega) hdρ
  have hl1 := partIso_label_tm h1 h2 htm hK hK' hι hdR hdl
  have hl2 := dartLab_root_dart η K' (j := tm root) (by omega) (by omega)
  have hroot2 : ι ⟨_, hρ0⟩ = ⟨_, hρ0'⟩ := by
    rw [← hd0]
    exact Fin.ext (dartLab_inj _ _ _ hl1 hl2)
  obtain ⟨ι', hι'⟩ := PartIso.restrict (s := stage ξ (-(K : ℤ)) (2 * K)) (S := stage η (-(K' : ℤ)) (2 * K'))
    (good_stage ξ _ _) (good_stage η _ _) hι KW KW' hρ0 hρ0' (ρ := ρ) (r := r) (by rw [← hd0]; exact hdρ)
    le_rfl hroot2
    (fun d hd => window_sub_corr h1 h2 htm hK hK' hι E d hd)
    (fun d hd => window_sub_corr h1 h2 htm hK hK' hι X d hd)
  rw [← hc2, hι'.ballCls_eq, ballCls_mirror, hc1]

/-- Almost surely, `ξ` and `Psi ξ` have a mirror plane isomorphism with a face map and with window data in both
directions (`TmData`), as needed by `planeSubBall_mirror`. -/
theorem ae_mirrorWindows (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∃ I : MirrorPlaneIso ξ (Transport.Psi ξ), Nonempty (MirrorFaceMap I) ∧
      (∀ (j : ℤ) (σ : Bool), TmData ξ (Transport.Psi ξ) j σ (I.tm j)) ∧
      ∀ (j : ℤ) (σ : Bool), TmData (Transport.Psi ξ) ξ j σ (I.tm.symm j) := by
  have hΨ : ∀ᵐ ξ ∂W.lawZ, VertexExh (Transport.Psi ξ) :=
    MeasureTheory.ae_of_ae_map (Transport.aemeasurable_Psi W)
      (by rw [Transport.coup_law]; exact Internal.LocalLimit.Exhaust.ae_vertexExh W.dual)
  filter_upwards [Internal.LocalLimit.Exhaust.ae_vertexExh W, Transport.coup_iso W, hΨ]
    with ξ hV hiso hVΨ
  obtain ⟨x, hx, -⟩ := ballOfPlane_eq_some_of_vertexExh hV
  rw [hx] at hiso
  obtain ⟨I, htm, htm'⟩ := exists_mirrorPlaneIso_data hV hVΨ hx hiso
  exact ⟨I, exists_mirrorFaceMap_of_tmData hV hVΨ hx hiso I htm htm', htm, htm'⟩

end BipolarBusemann

end
