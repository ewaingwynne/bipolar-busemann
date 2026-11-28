module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SkelPast
public import BipolarBusemann.Internal.Section4.Indep41Law
public import BipolarBusemann.Internal.Section4.RecoverFinal
public import BipolarBusemann.Internal.Section4.HatMeasTau
public import BipolarBusemann.Internal.Quadrant.Prop37Lambda2
public import BipolarBusemann.Frozen.Anchors.prop_3_7

/-!
# Lemma 4.5, the skeleton `past ⟂ A ⟂ B ⟂ C` at `τ_k` (packet B9a)
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.Quadrant

/-- Product formula for the intersections of one set from each of finitely many σ-algebras implies
mutual independence. -/
theorem iIndep_of_inter_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ι → MeasurableSpace Ω)
    (h : ∀ f : ι → Set Ω, (∀ i, MeasurableSet[m i] (f i)) → μ (⋂ i, f i) = ∏ i, μ (f i)) :
    iIndep m μ := by
  rw [iIndep_iff]
  intro s f hf
  classical
  have key := h (fun i => if i ∈ s then f i else Set.univ)
    (fun i => by
      by_cases hi : i ∈ s
      · simpa [hi] using hf i hi
      · simp [hi])
  have e1 : (⋂ i, (if i ∈ s then f i else Set.univ)) = ⋂ i ∈ s, f i := by
    ext x; simp only [Set.mem_iInter]
    constructor
    · intro hx i hi; simpa [hi] using hx i
    · intro hx i; by_cases hi : i ∈ s <;> simp [hi, hx i]
  have e2 : ∏ i, μ (if i ∈ s then f i else Set.univ) = ∏ i ∈ s, μ (f i) := by
    have : ∀ i, μ (if i ∈ s then f i else Set.univ) = if i ∈ s then μ (f i) else 1 := by
      intro i; by_cases hi : i ∈ s <;> simp [hi]
    simp_rw [this]
    rw [Finset.prod_ite_mem]; simp
  rw [← e1, ← e2]; exact key

/-- `qSideMap` at `0` is a.e. measurable under a quadrant law. -/
theorem aemeasurable_qSideMap_zero (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (xdp : XDPKind) (left side : Bool) :
    AEMeasurable (fun ζ : ℕ → Step => qSideMap left xdp side ζ 0) μ := by
  have h1 := aemeasurable_sideSeq W hμ side left xdp
  have h2 : AEMeasurable (fun ζ => lamLim (gRead side) (sideSeq side left xdp ζ)) μ :=
    (measurable_lamLim _).comp_aemeasurable h1
  refine h2.congr ?_
  filter_upwards [ae_beadGood W hμ, lemma_3_6 W μ hμ xdp left] with ζ hg hl
  obtain ⟨p, hp, -⟩ := hl (hpOf ζ 0)
  have hqg := qGeod_eq_some_of_exists_unique xdp left (hl (hpOf ζ 0)) hp
  have h0 : edgeEnd ζ (p 0) false = some 0 := hp.1.1
  have hD : p 0 ∈ SideEdgesHalf ζ (Set.range p) side := Or.inl ⟨0, rfl⟩
  obtain ⟨x, hx, -⟩ := ballOfSub_spec hg _ hD h0
  exact (qSideMap_eq_lamLim hg xdp left side hqg hx).symm

open BipolarBusemann.Internal.Section4.Recover

/-- Recover `Ẑ` from the quadrant map (junk on `none`). -/
def ZhOf (o : Option LocalMap) : ℕ → Step := o.elim (fun _ => Step.east) PhiHT

theorem measurable_ZhOf : Measurable ZhOf := fun S hS => by
  change MeasurableSet (some ⁻¹' (ZhOf ⁻¹' S))
  exact measurable_PhiHT hS

/-- The stopped one-sided walk, as a function of the two-sided walk. -/
def stopU (k : ℤ) (ξ : ℤ → Step) : ℕ → Step :=
  shiftN (tauStop k (shiftSeq ξ 0)).toNat (shiftSeq ξ 0)

theorem measurable_stopU (k : ℤ) : Measurable (stopU k) :=
  (measurable_shiftTau (isCoordStoppingTime_tauStop k)).comp zl_measurable_shift0

theorem ae_shiftSeq_eq_stopU (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, shiftSeq ξ (tauZ ξ k) = stopU k ξ := ae_shiftSeq_tauZ W k

theorem map_stopU (W : Weights) (k : ℤ) : W.lawZ.map (stopU k) = W.lawN := by
  rw [← map_shiftSeq_tau W k]
  exact (Measure.map_congr (ae_shiftSeq_eq_stopU W k)).symm

/-- `Ẑ` at `τ_k` agrees a.e. with the total version on the stopped walk. -/
theorem ae_Zhat_eq_stop (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, Zhat (shiftSeq ξ (tauZ ξ k)) = ZlZhatT (stopU k ξ) := by
  have hgood : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ (tauZ ξ k)) :=
    (ae_all_shift W (zl_ae_goodSeq W)).mono fun ξ h => h _
  filter_upwards [hgood, ae_shiftSeq_eq_stopU W k] with ξ hg hs
  rw [← hs]; simp [ZlZhatT, hg]

theorem aemeasurable_ZhatU (W : Weights) (k : ℤ) :
    AEMeasurable (fun ξ => Zhat (shiftSeq ξ (tauZ ξ k))) W.lawZ :=
  (((zl_measurable_ZhatT W).comp (measurable_stopU k)).aemeasurable).congr
    ((ae_Zhat_eq_stop W k).mono fun _ h => h.symm)

/-- The quadrant law of `Ẑ` at `τ_k`. -/
theorem map_ZhatU (W : Weights) (k : ℤ) :
    W.lawZ.map (fun ξ => Zhat (shiftSeq ξ (tauZ ξ k))) =
      W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) := law_hat_tau W k

theorem isQuadrantLaw_ZhatU (W : Weights) (k : ℤ) :
    IsQuadrantLaw W 0 (W.lawZ.map fun ξ => Zhat (shiftSeq ξ (tauZ ξ k))) :=
  law_hat_tau_isQuadrantLaw W k

/-- Almost surely `Ẑ = Φ̂ (M̂)` at `τ_k`. -/
theorem ae_Zhat_eq_ZhOf (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, Zhat (shiftSeq ξ (tauZ ξ k)) = ZhOf (hatMap (shiftSeq ξ (tauZ ξ k))) := by
  have h1 := ae_of_ae_map (aemeasurable_ZhatU W k)
    (ae_phiHalfOpt_ballOfHalf W (isQuadrantLaw_ZhatU W k))
  filter_upwards [h1, br2_tauK W, ae_tauK_isSome W] with ξ hφ hb hs
  obtain ⟨n, hn⟩ := hs k
  have hτ : tauZ ξ k = (n : ℤ) := by simp [tauZ, hn]
  have hb' := hb k n hn
  rw [hτ] at hφ ⊢
  rw [hb']
  generalize hx : ballOfHalf (Zhat (shiftSeq ξ (n : ℤ))) = o at hφ ⊢
  cases o with
  | none => simp [PhiHalfOpt] at hφ
  | some x =>
    simp only [PhiHalfOpt, Option.bind_some] at hφ
    have := ((PhiHalf_eq_some_iff x _).1 hφ).2
    simpa [ZhOf] using this.symm

/-- `hatMap ⟂ hatMap'` at the stopped walk. -/
theorem indepFun_hat_stopU (W : Weights) (k : ℤ) :
    IndepFun (fun ξ => hatMap (stopU k ξ)) (fun ξ => hatMap' (stopU k ξ)) W.lawZ := by
  have : Nonempty Step := ⟨Step.east⟩
  have : IsProbabilityMeasure W.lawN := inferInstanceAs (IsProbabilityMeasure (iidLaw W.nu))
  have h0 := prop41_indep W 0
  have hN : IndepFun hatMap hatMap' W.lawN := by
    refine indepFun_of_map_pair_eq (aemeasurable_hatMap_shift _ 0) (aemeasurable_hatMap'_shift _ 0)
      measurable_hatMap.aemeasurable measurable_hatMap'.aemeasurable ?_ h0
    rw [← zl_map_shift0 W]
    have e : (fun ξ : ℤ → Step => (hatMap (shiftSeq ξ 0), hatMap' (shiftSeq ξ 0))) =
      (fun ζ : ℕ → Step => (hatMap ζ, hatMap' ζ)) ∘ (fun ξ => shiftSeq ξ 0) := rfl
    rw [e, Measure.map_map measurable_hatPair zl_measurable_shift0]
  have hG := measurable_shiftTau (isCoordStoppingTime_tauStop k)
  have hN' : IndepFun (fun ζ => hatMap (shiftN (tauStop k ζ).toNat ζ))
      (fun ζ => hatMap' (shiftN (tauStop k ζ).toNat ζ)) W.lawN := by
    have := indepFun_comp_of_map (μ := W.lawN) hG.aemeasurable (f := hatMap) (g := hatMap')
      (by rw [map_shiftN_tau W (isCoordStoppingTime_tauStop k) (ae_tauStop_ne_top W k)]
          exact measurable_hatMap.aemeasurable)
      (by rw [map_shiftN_tau W (isCoordStoppingTime_tauStop k) (ae_tauStop_ne_top W k)]
          exact measurable_hatMap'.aemeasurable)
      (by rw [map_shiftN_tau W (isCoordStoppingTime_tauStop k) (ae_tauStop_ne_top W k)]; exact hN)
    exact this
  exact indepFun_comp_of_map (μ := W.lawZ) zl_measurable_shift0.aemeasurable
    (f := fun ζ => hatMap (shiftN (tauStop k ζ).toNat ζ))
    (g := fun ζ => hatMap' (shiftN (tauStop k ζ).toNat ζ))
    (by rw [zl_map_shift0]; exact (measurable_hatMap_stopped k).aemeasurable)
    (by rw [zl_map_shift0]; exact (measurable_hatMap'_stopped k).aemeasurable)
    (by rw [zl_map_shift0]; exact hN')

/-- The past block is independent of the stopped walk (primed form of `indep_past_future_tau`). -/
theorem indepFun_past_stopU (W : Weights) (k : ℤ) :
    IndepFun (fun ξ => pastBlock k (shiftSeq ξ 0)) (stopU k) W.lawZ :=
  indepFun_comp_of_map (μ := W.lawZ) zl_measurable_shift0.aemeasurable (f := pastBlock k)
    (g := fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ)
    (by rw [zl_map_shift0]; exact (measurable_pastBlock k).aemeasurable)
    (by rw [zl_map_shift0]; exact (measurable_shiftTau (isCoordStoppingTime_tauStop k)).aemeasurable)
    (by rw [zl_map_shift0]; exact indepFun_pastBlock_shift W k)

/-- `ẑ ⟂ M̂'` at the stopped walk, with the measurable representative `ZlZhatT`. -/
theorem indepFun_Zhat_hat' (W : Weights) (k : ℤ) :
    IndepFun (fun ξ => ZlZhatT (stopU k ξ)) (fun ξ => hatMap' (stopU k ξ)) W.lawZ := by
  have h := (indepFun_hat_stopU W k).comp measurable_ZhOf (measurable_id)
  refine h.congr ?_ ?_
  · filter_upwards [ae_Zhat_eq_ZhOf W k, ae_Zhat_eq_stop W k, ae_shiftSeq_eq_stopU W k] with ξ h1 h2 h3
    simp only [Function.comp]
    rw [← h2, h1, h3]
  · exact Filter.Eventually.of_forall fun ξ => rfl

theorem ae_preimage_eq_of_ae_eq {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → β}
    (h : f =ᵐ[μ] g) (t : Set β) : f ⁻¹' t =ᵐ[μ] g ⁻¹' t :=
  Filter.eventuallyEqSet_iff.2 (h.mono fun ξ hξ => by
    change (f ξ ∈ t) ↔ (g ξ ∈ t)
    rw [hξ])

/-- Transfer of mutual independence along a.e. comparison of the σ-algebras. -/
theorem iIndep_congr_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m m' : ι → MeasurableSpace Ω)
    (hm : ∀ i s, MeasurableSet[m i] s → ∃ s', MeasurableSet[m' i] s' ∧ s =ᵐ[μ] s')
    (hi : iIndep m' μ) : iIndep m μ := by
  refine iIndep_of_inter_prod μ m fun f hf => ?_
  choose g hg hfg using fun i => hm i (f i) (hf i)
  have e1 : (⋂ i, f i) =ᵐ[μ] ⋂ i, g i := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    have : ∀ᵐ x ∂μ, ∀ i, (x ∈ f i ↔ x ∈ g i) :=
      ae_all_iff.2 fun i => Filter.eventuallyEqSet_iff.1 (hfg i)
    filter_upwards [this] with x hx
    simp only [Set.mem_iInter, hx]
  rw [measure_congr e1, hi.meas_iInter hg]
  exact Finset.prod_congr rfl fun i _ => (measure_congr (hfg i)).symm

/-- The measurable representative of `qSideMap … 0` under the quadrant law. -/
def qSideMk (W : Weights) (X : XDPKind) (left side : Bool) : (ℕ → Step) → Option LocalMap :=
  (aemeasurable_qSideMap_zero W (zl_br1_isQuadrantLaw W) X left side).mk _

theorem measurable_qSideMk (W : Weights) (X : XDPKind) (left side : Bool) :
    Measurable (qSideMk W X left side) :=
  (aemeasurable_qSideMap_zero W (zl_br1_isQuadrantLaw W) X left side).measurable_mk

theorem ae_qSideMap_eq_mk (W : Weights) (X : XDPKind) (left side : Bool) :
    (fun ζ : ℕ → Step => qSideMap left X side ζ 0) =ᵐ[W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)]
      qSideMk W X left side :=
  (aemeasurable_qSideMap_zero W (zl_br1_isQuadrantLaw W) X left side).ae_eq_mk

/-- The measurable skeleton variables at `τ_k`. -/
def skelP (k : ℤ) (ξ : ℤ → Step) : List Step := pastBlock k (shiftSeq ξ 0)

def skelA (W : Weights) (X : XDPKind) (left side : Bool) (k : ℤ) (ξ : ℤ → Step) : Option LocalMap :=
  qSideMk W X left side (ZlZhatT (stopU k ξ))

def skelC (k : ℤ) (ξ : ℤ → Step) : Option LocalMap := hatMap' (stopU k ξ)

theorem measurable_skelP (k : ℤ) : Measurable (skelP k) :=
  (measurable_pastBlock k).comp zl_measurable_shift0

theorem measurable_skelA (W : Weights) (X : XDPKind) (left side : Bool) (k : ℤ) :
    Measurable (skelA W X left side k) :=
  (measurable_qSideMk W X left side).comp ((zl_measurable_ZhatT W).comp (measurable_stopU k))

theorem measurable_skelC (k : ℤ) : Measurable (skelC k) := measurable_hatMap'.comp (measurable_stopU k)

theorem ae_pastOf_eq_skelP (W : Weights) (k : ℤ) : (fun ξ => pastOf ξ k) =ᵐ[W.lawZ] skelP k :=
  ae_pastOf_eq W k

theorem ae_qSide_eq_skelA (W : Weights) (X : XDPKind) (left side : Bool) (k : ℤ) :
    (fun ξ => qSideMap left X side (Zhat (shiftSeq ξ (tauZ ξ k))) 0) =ᵐ[W.lawZ]
      skelA W X left side k := by
  have hAe : ∀ᵐ ζ ∂(W.lawZ.map fun ξ => Zhat (shiftSeq ξ (tauZ ξ k))),
      qSideMap left X side ζ 0 = qSideMk W X left side ζ := by
    rw [map_ZhatU W k]; exact ae_qSideMap_eq_mk W X left side
  filter_upwards [ae_of_ae_map (aemeasurable_ZhatU W k) hAe, ae_Zhat_eq_stop W k] with ξ h1 h2
  show _ = qSideMk W X left side (ZlZhatT (stopU k ξ))
  rw [← h2]; exact h1

theorem ae_hat'_eq_skelC (W : Weights) (k : ℤ) :
    (fun ξ => hatMap' (shiftSeq ξ (tauZ ξ k))) =ᵐ[W.lawZ] skelC k :=
  (ae_shiftSeq_eq_stopU W k).mono fun ξ h => by simp only [skelC, h]

/-- **Skeleton independence for the measurable representatives.** -/
theorem skeleton_indep_meas (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    iIndep ![MeasurableSpace.comap (skelP k) ⊤,
      MeasurableSpace.comap (skelA W X left true k) inferInstance,
      MeasurableSpace.comap (skelA W X left false k) inferInstance,
      MeasurableSpace.comap (skelC k) inferInstance] W.lawZ := by
  have hμ := zl_br1_isQuadrantLaw W
  set μQ := W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)) with hμQ
  have ha'm : Measurable (qSideMk W X left true) := measurable_qSideMk W X left true
  have hb'm : Measurable (qSideMk W X left false) := measurable_qSideMk W X left false
  have h37 := (BipolarBusemann.prop_3_7 W μQ hμ X left).2
  have hab : IndepFun (qSideMk W X left true) (qSideMk W X left false) μQ :=
    h37.congr (ae_qSideMap_eq_mk W X left true) (ae_qSideMap_eq_mk W X left false)
  have hZm : Measurable fun ξ => ZlZhatT (stopU k ξ) := (zl_measurable_ZhatT W).comp (measurable_stopU k)
  have hmapE : W.lawZ.map (fun ξ => ZlZhatT (stopU k ξ)) = μQ := by
    rw [hμQ, ← map_ZhatU W k]
    exact Measure.map_congr ((ae_Zhat_eq_stop W k).mono fun _ h => h.symm)
  have I3 : IndepFun (fun ξ => qSideMk W X left true (ZlZhatT (stopU k ξ))) (fun ξ => qSideMk W X left false (ZlZhatT (stopU k ξ))) W.lawZ :=
    indepFun_comp_of_map (μ := W.lawZ) (h := fun ξ => ZlZhatT (stopU k ξ)) hZm.aemeasurable
      (f := qSideMk W X left true) (g := qSideMk W X left false) (by rw [hmapE]; exact ha'm.aemeasurable)
      (by rw [hmapE]; exact hb'm.aemeasurable) (by rw [hmapE]; exact hab)
  have I4 : IndepFun (fun ξ => (qSideMk W X left true (ZlZhatT (stopU k ξ)), qSideMk W X left false (ZlZhatT (stopU k ξ))))
      (fun ξ => hatMap' (stopU k ξ)) W.lawZ :=
    (indepFun_Zhat_hat' W k).comp (φ := fun z => (qSideMk W X left true z, qSideMk W X left false z)) (ha'm.prodMk hb'm) measurable_id
  have I1 := indepFun_past_stopU W k
  have : IsProbabilityMeasure W.lawZ := inferInstance
  refine iIndep_of_inter_prod W.lawZ _ ?_
  intro f hf
  obtain ⟨t0, ht0, e0⟩ := MeasurableSpace.measurableSet_comap.1
    (show MeasurableSet[MeasurableSpace.comap (skelP k) ⊤] (f 0) from hf 0)
  obtain ⟨t1, ht1, e1⟩ := MeasurableSpace.measurableSet_comap.1
    (show MeasurableSet[MeasurableSpace.comap (skelA W X left true k) inferInstance] (f 1) from hf 1)
  obtain ⟨t2, ht2, e2⟩ := MeasurableSpace.measurableSet_comap.1
    (show MeasurableSet[MeasurableSpace.comap (skelA W X left false k) inferInstance] (f 2) from hf 2)
  obtain ⟨t3, ht3, e3⟩ := MeasurableSpace.measurableSet_comap.1
    (show MeasurableSet[MeasurableSpace.comap (skelC k) inferInstance] (f 3) from hf 3)
  have hI : (⋂ i, f i) = f 0 ∩ f 1 ∩ f 2 ∩ f 3 := by
    ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ]
    simp [and_assoc]
  rw [hI, Fin.prod_univ_four, ← e0, ← e1, ← e2, ← e3]
  let R : Set (ℕ → Step) := {ζ | qSideMk W X left true (ZlZhatT ζ) ∈ t1 ∧ qSideMk W X left false (ZlZhatT ζ) ∈ t2 ∧ hatMap' ζ ∈ t3}
  have hRm : MeasurableSet R := by
    show MeasurableSet (((qSideMk W X left true ∘ ZlZhatT) ⁻¹' t1) ∩ (((qSideMk W X left false ∘ ZlZhatT) ⁻¹' t2) ∩ (hatMap' ⁻¹' t3)))
    exact (ha'm.comp (zl_measurable_ZhatT W) ht1).inter
      ((hb'm.comp (zl_measurable_ZhatT W) ht2).inter (measurable_hatMap' ht3))
  have hsplit : (skelA W X left true k ⁻¹' t1 ∩ skelA W X left false k ⁻¹' t2) ∩ skelC k ⁻¹' t3 =
      stopU k ⁻¹' R := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage, R, Set.mem_ofPred_eq, and_assoc, skelA, skelC]
  have hP' := (indepFun_iff_measure_inter_preimage_eq_mul.1 I1) t0 R ht0 hRm
  have hP'' := (indepFun_iff_measure_inter_preimage_eq_mul.1 I4)
    (t1 ×ˢ t2) t3 (ht1.prod ht2) ht3
  have hPre : (fun ξ => (qSideMk W X left true (ZlZhatT (stopU k ξ)), qSideMk W X left false (ZlZhatT (stopU k ξ)))) ⁻¹' (t1 ×ˢ t2) =
      skelA W X left true k ⁻¹' t1 ∩ skelA W X left false k ⁻¹' t2 := by
    ext ξ; simp [Set.mem_prod, skelA]
  rw [hPre] at hP''
  have hP''0 := hP''
  have hP3 := (indepFun_iff_measure_inter_preimage_eq_mul.1 I3) t1 t2 ht1 ht2
  have hset : ∀ (X0 X1 X2 X3 : Set (ℤ → Step)), X1 ∩ X2 ∩ X3 = stopU k ⁻¹' R →
      X0 ∩ X1 ∩ X2 ∩ X3 = X0 ∩ stopU k ⁻¹' R := by
    intro X0 X1 X2 X3 h; rw [← h]; ext x; simp only [Set.mem_inter_iff]; tauto
  have hP3' : W.lawZ (skelA W X left true k ⁻¹' t1 ∩ skelA W X left false k ⁻¹' t2) =
      W.lawZ (skelA W X left true k ⁻¹' t1) * W.lawZ (skelA W X left false k ⁻¹' t2) := hP3
  have hP''1 : W.lawZ (stopU k ⁻¹' R) = W.lawZ (skelA W X left true k ⁻¹' t1 ∩
      skelA W X left false k ⁻¹' t2) * W.lawZ (skelC k ⁻¹' t3) := by
    rw [← hsplit]; exact hP''0
  have hP'2 : W.lawZ (skelP k ⁻¹' t0 ∩ stopU k ⁻¹' R) =
      W.lawZ (skelP k ⁻¹' t0) * W.lawZ (stopU k ⁻¹' R) := hP'
  rw [hset _ _ _ _ hsplit, hP'2, hP''1, hP3']
  ring

/-- **The skeleton at `τ_k`**: the past block, the two sides of `M̂_{τ_k,∞}` and the complementary
map `M̂'_{τ_k,∞}` are mutually independent. -/
theorem skeleton_indep (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    iIndep ![MeasurableSpace.comap (fun ξ => pastOf ξ k) ⊤,
      MeasurableSpace.comap (fun ξ => qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0) inferInstance,
      MeasurableSpace.comap (fun ξ => qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0) inferInstance,
      MeasurableSpace.comap (fun ξ => hatMap' (shiftSeq ξ (tauZ ξ k))) inferInstance] W.lawZ := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  refine iIndep_congr_ae W.lawZ _ _ ?_ (skeleton_indep_meas W X left k)
  intro i s hs
  fin_cases i
  · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    exact ⟨skelP k ⁻¹' t, ⟨t, ht, rfl⟩, ae_preimage_eq_of_ae_eq (ae_pastOf_eq_skelP W k) t⟩
  · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    exact ⟨skelA W X left true k ⁻¹' t, ⟨t, ht, rfl⟩,
      ae_preimage_eq_of_ae_eq (ae_qSide_eq_skelA W X left true k) t⟩
  · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    exact ⟨skelA W X left false k ⁻¹' t, ⟨t, ht, rfl⟩,
      ae_preimage_eq_of_ae_eq (ae_qSide_eq_skelA W X left false k) t⟩
  · obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    exact ⟨skelC k ⁻¹' t, ⟨t, ht, rfl⟩, ae_preimage_eq_of_ae_eq (ae_hat'_eq_skelC W k) t⟩

end BipolarBusemann.Internal.Section4

end
