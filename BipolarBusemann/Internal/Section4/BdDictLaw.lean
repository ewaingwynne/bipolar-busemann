module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictBus
public import BipolarBusemann.Internal.Section4.BdDictZ
public import BipolarBusemann.Internal.Section4.CompareAe
public import BipolarBusemann.Internal.Section4.ZhatLawMain

/-!
# `Y_{-1} =ᵈ Y` (packet BD-CORE, LB assembly)

Almost surely a Busemann function of `M_{0,∞}` along `y_k` (resp. `z_k`) is the quadrant functional `Φ`
evaluated at `Zhat (shiftSeq ξ 0)` (resp. `Zhat (shiftSeq ξ τ_{-1})`); these two quadrant maps have the same law
(`law_hat_tau`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory ProbabilityTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk

/-- The quadrant functional: the Busemann increments along the left boundary, via the cut vertices. -/
def bdPhi (X : XDPKind) (ζ : ℕ → Step) : ℕ → ℤ := fun k =>
  busAlong X ζ (qbCutSeq ζ) ((yVtx ζ k).getD 0) ((yVtx ζ 0).getD 0)

theorem measurable_bdPhi (X : XDPKind) : Measurable (bdPhi X) :=
  measurable_pi_iff.2 fun k => measurable_busAlong_cut X (measurable_yVtxId k) (measurable_yVtxId 0)

variable {ξ : ℤ → Step} {n : ℕ}

theorem bd_busemann_eq_phi (hx : HatCtx ξ n) (X : XDPKind)
    (a : ℕ → UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (ha : ∀ k, HatReach ξ n (a k))
    (hy : ∀ k, yVtx (Zhat (shiftSeq ξ (n : ℤ))) k = some (a k).1)
    (v : ℤ → Option ℕ) (hv : ∀ k : ℤ, v k = some (hatToHalf0 ξ n (a k.toNat)).1)
    (Y' : (Set.Ici (0 : ℤ)) → ℤ)
    (hB : BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0) v Y') :
    ∀ k : ℕ, Y' ⟨(k : ℤ), Set.mem_Ici.2 (by positivity)⟩ = bdPhi X (Zhat (shiftSeq ξ (n : ℤ))) k := by
  obtain ⟨u, hu, hI⟩ := hB
  have hU := bd_busemann_quadrant_eq hx X (Set.Ici 0) (Set.mem_Ici.2 le_rfl)
    (fun k : ℤ => a k.toNat) (fun k _ => ha _) u
    (fun k hk => by
      have := (hu k hk).symm.trans (hv k)
      exact (Option.some.inj this).symm) Y' hI
  intro k
  have h1 := congrFun hU ⟨(k : ℤ), Set.mem_Ici.2 (by positivity)⟩
  rw [h1]
  unfold bdPhi
  rw [hy k, hy 0]
  simp only [Option.getD_some]
  exact (busAlong_cut_eq_qbBus hx.hg X (qbCreated_of_used (a k)) (qbCreated_of_used (a 0))).symm

theorem bd_aemeasurable_hat_tau (W : Weights) (k : ℤ) :
    AEMeasurable (fun ξ : ℤ → Step => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ)))
      W.lawZ := by
  have hτ := isCoordStoppingTime_tauStop k
  have hgood : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ (tauZ ξ k)) :=
    (ae_all_shift W (zl_ae_goodSeq W)).mono fun ξ h => h _
  have e : (fun ξ : ℤ → Step => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ)))
      =ᵐ[W.lawZ] fun ξ => (fun ζ => ZlZhatT (shiftN (tauStop k ζ).toNat ζ)) (shiftSeq ξ 0) := by
    filter_upwards [hgood, ae_shiftSeq_tauZ W k] with ξ hg hs
    show Zhat (shiftSeq ξ (tauZ ξ k)) = ZlZhatT (shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0))
    rw [← hs]
    simp [ZlZhatT, hg]
  have hm : Measurable fun ζ : ℕ → Step => ZlZhatT (shiftN (tauStop k ζ).toNat ζ) :=
    (zl_measurable_ZhatT W).comp (measurable_shiftTau hτ)
  exact (hm.comp zl_measurable_shift0).aemeasurable.congr e.symm

/-- **`Y_{-1} =ᵈ Y`** for measurable versions of the Busemann functions along `z_k` and `y_k`. -/
theorem bd_law_z (W : Weights) (X : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ := by
  have hf0 : ∀ᵐ ξ ∂W.lawZ, Y ξ = bdPhi X (Zhat (shiftSeq ξ 0)) := by
    filter_upwards [hBY, ae_y_vtx W, ae_lb_y W] with ξ hB hyv hlb
    choose a ha hy1 hy2 using hlb
    funext k
    have := bd_busemann_eq_phi hyv.1 X a ha hy1 (fun k => yVtx (shiftSeq ξ 0) k.toNat)
      (fun k => hy2 k.toNat) _ hB k
    simpa using this
  have hf1 : ∀ᵐ ξ ∂W.lawZ, Y₁ ξ = bdPhi X
      (Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) (-1)).getD 0 : ℕ) : ℤ))) := by
    filter_upwards [hBY₁, ae_hatCtx W, ae_lb_z W, ae_tauK_isSome W] with ξ hB hctx hlb htau
    obtain ⟨n, hn⟩ := htau (-1)
    have hlbn := hlb n hn
    choose a ha hy1 hy2 using hlbn
    have hx := hctx (-1) n hn
    have : (((tauK (shiftSeq ξ 0) (-1)).getD 0 : ℕ) : ℤ) = (n : ℤ) := by simp [hn]
    rw [this]
    funext k
    have := bd_busemann_eq_phi hx X a ha hy1 (fun k => zVtx (shiftSeq ξ 0) k.toNat)
      (fun k => hy2 k.toNat) _ hB k
    simpa using this
  have hae1 := bd_aemeasurable_hat_tau W (-1)
  have hae0 := zl_aemeasurable_Zhat_shift W
  refine ⟨hY₁.aemeasurable, hY.aemeasurable, ?_⟩
  calc Measure.map Y₁ W.lawZ
      = Measure.map (fun ξ => bdPhi X (Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) (-1)).getD 0 : ℕ) : ℤ))))
          W.lawZ := Measure.map_congr hf1
    _ = (Measure.map (fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) (-1)).getD 0 : ℕ) : ℤ))) W.lawZ).map
          (bdPhi X) :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_bdPhi X).aemeasurable hae1).symm
    _ = (Measure.map (fun ξ => Zhat (shiftSeq ξ 0)) W.lawZ).map (bdPhi X) := by
        rw [law_hat_tau W (-1)]
    _ = Measure.map (fun ξ => bdPhi X (Zhat (shiftSeq ξ 0))) W.lawZ :=
        AEMeasurable.map_map_of_aemeasurable (measurable_bdPhi X).aemeasurable hae0
    _ = Measure.map Y W.lawZ := (Measure.map_congr hf0).symm

end BipolarBusemann.Internal.Section4

end
