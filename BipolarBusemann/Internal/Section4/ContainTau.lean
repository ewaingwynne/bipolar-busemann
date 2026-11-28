module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainStop
public import BipolarBusemann.Internal.Section4.Lemma43Stopping
public import BipolarBusemann.Internal.Section4.Prop41LawMain

/-!
# The times `τ_k` and the law of the quadrant map at `τ_k` (packet B6a)

* `tauStop k`: `τ_k` as a coordinate stopping time of the walk (`westTime`/`eastTime`); almost surely
  `optE (tauK (shiftSeq ξ 0) k) = tauStop k (shiftSeq ξ 0)` (`ae_optE_tauK`), and `τ_k` is finite
  (`ae_tauK_isSome`, `ae_tauStop_ne_top`).  This closes B1: `τ_k` is an a.s. finite stopping time for all `k ∈ ℤ`.
* `map_shiftSeq_tau`: the two-sided walk shifted by `τ_k` has the law of the one-sided walk.
* `law_hat_tau` (S41.4, law part): the quadrant walk `Ẑ` of `M_{τ_k,∞}` has the law of the quadrant walk at `0`.
* `br2_tauK`: BR2 at the random time `τ_k`: `hatMap (shiftSeq ξ τ_k) = ballOfHalf (Ẑ (shiftSeq ξ τ_k))`.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- `τ_k` as a function of the one-sided walk: `westTime` for `k < 0`, `eastTime` otherwise. -/
noncomputable def tauStop (k : ℤ) (ζ : ℕ → Step) : ℕ∞ :=
  if k < 0 then westTime (-k).toNat ζ else eastTime k.toNat ζ

theorem isCoordStoppingTime_tauStop (k : ℤ) : IsCoordStoppingTime (tauStop k) := by
  unfold tauStop
  split_ifs
  · exact isCoordStoppingTime_westTime _
  · exact isCoordStoppingTime_eastTime _

/-- `τ_k` is, almost surely, the stopping time `tauStop k` of `shiftSeq ξ 0`. -/
theorem ae_optE_tauK (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, optE (tauK (shiftSeq ξ 0) k) = tauStop k (shiftSeq ξ 0) := by
  filter_upwards [(lemma_4_3_stopping W).2.2] with ξ h k
  unfold tauStop
  split_ifs with hk
  · have := (h (-k).toNat).1
    rwa [show -(((-k).toNat : ℕ) : ℤ) = k by omega] at this
  · have := (h k.toNat).2
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this

/-- Almost surely every `τ_k`, `k ∈ ℤ`, exists. -/
theorem ae_tauK_isSome (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ n : ℕ, tauK (shiftSeq ξ 0) k = some n := by
  filter_upwards [lemma_4_3_left W, lemma_4_3_right W] with ξ hl hr k
  by_cases hk : k < 0
  · obtain ⟨-, v, T, -, hT, -⟩ := hl (-k).toNat
    refine ⟨T, ?_⟩
    have := (hl (-k).toNat).1
    rw [show -(((-k).toNat : ℕ) : ℤ) = k by omega] at this
    rw [this, hT]
  · obtain ⟨-, ⟨n, hn, -⟩, -⟩ := hr k.toNat
    refine ⟨n, ?_⟩
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at hn

theorem ae_tauStop_ne_top_lawZ (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, tauStop k (shiftSeq ξ 0) ≠ ⊤ := by
  filter_upwards [ae_optE_tauK W, ae_tauK_isSome W] with ξ h1 h2
  obtain ⟨n, hn⟩ := h2 k
  rw [← h1 k, hn]
  exact ENat.natCast_ne_top n

/-- `τ_k` is almost surely finite for the one-sided walk. -/
theorem ae_tauStop_ne_top (W : Weights) (k : ℤ) : ∀ᵐ ζ ∂W.lawN, tauStop k ζ ≠ ⊤ := by
  have : Nonempty Step := ⟨Step.east⟩
  rw [← zl_map_shift0 W]
  exact (ae_map_iff zl_measurable_shift0.aemeasurable
    (isCoordStoppingTime_tauStop k).measurableSet_top.compl).2 (ae_tauStop_ne_top_lawZ W k)

/-- The time `τ_k` as an integer (junk off the almost sure event where it exists). -/
noncomputable def tauZ (ξ : ℤ → Step) (k : ℤ) : ℤ := (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ)

theorem shiftSeq_natCast (ξ : ℤ → Step) (m : ℕ) :
    shiftSeq ξ (m : ℤ) = shiftN m (shiftSeq ξ 0) := by
  funext i
  simp only [shiftSeq, shiftN]
  congr 1
  push_cast
  ring

/-- Almost surely `shiftSeq ξ τ_k` is the stopped shift of the one-sided walk `shiftSeq ξ 0`. -/
theorem ae_shiftSeq_tauZ (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, shiftSeq ξ (tauZ ξ k) =
      shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0) := by
  filter_upwards [ae_optE_tauK W, ae_tauK_isSome W] with ξ h1 h2
  obtain ⟨n, hn⟩ := h2 k
  have h3 : tauStop k (shiftSeq ξ 0) = n := by rw [← h1 k, hn]; rfl
  rw [h3, ENat.toNat_natCast]
  unfold tauZ
  rw [hn]
  exact shiftSeq_natCast ξ n

/-- **Strong Markov at `τ_k`.**  The two-sided walk shifted by `τ_k` has the law of the one-sided walk. -/
theorem map_shiftSeq_tau (W : Weights) (k : ℤ) :
    W.lawZ.map (fun ξ => shiftSeq ξ (tauZ ξ k)) = W.lawN := by
  have hτ := isCoordStoppingTime_tauStop k
  have e : (fun ξ => shiftSeq ξ (tauZ ξ k)) =ᵐ[W.lawZ]
      fun ξ => (fun ζ => shiftN (tauStop k ζ).toNat ζ) (shiftSeq ξ 0) :=
    (ae_shiftSeq_tauZ W k)
  rw [Measure.map_congr e]
  change Measure.map ((fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ) ∘
    fun ξ : ℤ → Step => shiftSeq ξ 0) W.lawZ = W.lawN
  rw [← Measure.map_map (measurable_shiftTau hτ) zl_measurable_shift0, zl_map_shift0,
    map_shiftN_tau W hτ (ae_tauStop_ne_top W k)]

/-- `ae_zero_of_ae_tau` for `τ_k`: an a.s. property of the walk shifted by `τ_k` is an a.s. property of the walk. -/
theorem ae_zero_of_ae_tauK (W : Weights) (k : ℤ) (P : (ℕ → Step) → Prop)
    (h : ∀ᵐ ζ ∂W.lawN, P (shiftN (tauStop k ζ).toNat ζ)) : ∀ᵐ ζ ∂W.lawN, P ζ :=
  ae_zero_of_ae_tau W (isCoordStoppingTime_tauStop k) (ae_tauStop_ne_top W k) P h

/-- **S41.4, law part.**  The quadrant walk `Ẑ` of `M_{τ_k,∞}` has the same law as the quadrant walk of
`M_{0,∞}`, for every `k ∈ ℤ`. -/
theorem law_hat_tau (W : Weights) (k : ℤ) :
    (W.lawZ.map fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ))) =
      W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0) := by
  have hτ := isCoordStoppingTime_tauStop k
  have hgood : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ (tauZ ξ k)) :=
    (ae_all_shift W (zl_ae_goodSeq W)).mono fun ξ h => h _
  have e : (fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ))) =ᵐ[W.lawZ]
      fun ξ => (fun ζ => ZlZhatT (shiftN (tauStop k ζ).toNat ζ)) (shiftSeq ξ 0) := by
    filter_upwards [hgood, ae_shiftSeq_tauZ W k] with ξ hg hs
    show Zhat (shiftSeq ξ (tauZ ξ k)) = ZlZhatT (shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0))
    rw [← hs]
    simp [ZlZhatT, hg]
  have hm : Measurable fun ζ : ℕ → Step => ZlZhatT (shiftN (tauStop k ζ).toNat ζ) :=
    (zl_measurable_ZhatT W).comp (measurable_shiftTau hτ)
  rw [Measure.map_congr e]
  change Measure.map ((fun ζ : ℕ → Step => ZlZhatT (shiftN (tauStop k ζ).toNat ζ)) ∘
    fun ξ : ℤ → Step => shiftSeq ξ 0) W.lawZ = _
  rw [← Measure.map_map hm zl_measurable_shift0, zl_map_shift0,
    show (fun ζ : ℕ → Step => ZlZhatT (shiftN (tauStop k ζ).toNat ζ)) =
      ZlZhatT ∘ fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ from rfl,
    ← Measure.map_map (zl_measurable_ZhatT W) (measurable_shiftTau hτ), map_shiftN_tau W hτ (ae_tauStop_ne_top W k)]
  exact map_ZhatT_eq W (zl_br1_isQuadrantLaw W)

/-- The quadrant walk of `M_{τ_k,∞}` satisfies `IsQuadrantLaw W 0`. -/
theorem law_hat_tau_isQuadrantLaw (W : Weights) (k : ℤ) :
    IsQuadrantLaw W 0 (W.lawZ.map fun ξ => Zhat (shiftSeq ξ (((tauK (shiftSeq ξ 0) k).getD 0 : ℕ) : ℤ))) := by
  rw [law_hat_tau]
  exact zl_br1_isQuadrantLaw W

/-- **BR2 at `τ_k`.**  Almost surely, for every `n : ℤ` and in particular at every `τ_k`,
`M̂_{n,∞} = ballOfHalf (Ẑ (shiftSeq ξ n))`. -/
theorem br2_all (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ, hatMap (shiftSeq ξ n) = ballOfHalf (Zhat (shiftSeq ξ n)) :=
  ae_all_shift W (ae_lawN_hatMap_eq_Zhat W)

theorem br2_tauK (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      hatMap (shiftSeq ξ (n : ℤ)) = ballOfHalf (Zhat (shiftSeq ξ (n : ℤ))) :=
  (br2_all W).mono fun _ h _ n _ => h n

end BipolarBusemann.Internal.Section4

end
