module

public import Mathlib
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.ContainStop
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Internal.Section4.Indep41Main

/-!
# Lemma 4.5, the past block at `τ_k` and its independence of the future (packet B9a)

* `pastOf ξ k`: the steps of `shiftSeq ξ 0` before `τ_k`.
* `indep_past_future_tau`: the past block is independent of the walk `shiftSeq ξ τ_k` after `τ_k`
  (strong Markov for the coordinate stopping time `tauStop k`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory

/-- The steps of `shiftSeq ξ 0` strictly before `τ_k`. -/
noncomputable def pastOf (ξ : ℤ → Step) (k : ℤ) : List Step :=
  (List.range ((tauK (shiftSeq ξ 0) k).getD 0)).map (shiftSeq ξ 0)

/-- The one-sided version of `pastOf`: the steps strictly before `tauStop k`. -/
noncomputable def pastBlock (k : ℤ) (ζ : ℕ → Step) : List Step :=
  (List.range (tauStop k ζ).toNat).map ζ

theorem ae_pastOf_eq (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, pastOf ξ k = pastBlock k (shiftSeq ξ 0) := by
  filter_upwards [ae_optE_tauK W, ae_tauK_isSome W] with ξ h1 h2
  obtain ⟨n, hn⟩ := h2 k
  have h3 : tauStop k (shiftSeq ξ 0) = n := by rw [← h1 k, hn]; rfl
  simp [pastOf, pastBlock, hn, h3]

theorem depsBelow_range_map (n : ℕ) (S : Set (List Step)) :
    DepsBelow n {ζ : ℕ → Step | (List.range n).map ζ ∈ S} := by
  intro ω ω' h
  have : (List.range n).map ω = (List.range n).map ω' :=
    List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
  simp [this]

theorem measurable_pastBlock (k : ℤ) : Measurable (pastBlock k) := by
  have : Nonempty Step := ⟨Step.east⟩
  refine measurable_to_countable' fun l => ?_
  have : pastBlock k ⁻¹' {l} = ⋃ n : ℕ, {ζ | (tauStop k ζ).toNat = n} ∩
      {ζ | (List.range n).map ζ ∈ ({l} : Set (List Step))} := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, pastBlock]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨m, hm, h⟩; rw [hm]; exact h
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    ((measurable_toNat_tau (isCoordStoppingTime_tauStop k)) (measurableSet_singleton n)).inter
      (depsBelow_range_map n _).measurableSet

theorem indepFun_pastBlock_shift (W : Weights) (k : ℤ) :
    IndepFun (pastBlock k) (fun ζ => shiftN (tauStop k ζ).toNat ζ) W.lawN := by
  have : Nonempty Step := ⟨Step.east⟩
  have : IsProbabilityMeasure W.lawN := inferInstanceAs (IsProbabilityMeasure (iidLaw W.nu))
  have hτ := isCoordStoppingTime_tauStop k
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hc : W.lawN {ω | tauStop k ω ≠ ⊤}ᶜ = 0 := ae_tauStop_ne_top W k
  have hmap := map_shiftN_tau W hτ (ae_tauStop_ne_top W k)
  have hg : Measurable fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ := measurable_shiftTau hτ
  have h2 : W.lawN ((fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ) ⁻¹' t) = W.lawN t := by
    rw [← Measure.map_apply hg ht, hmap]
  have hA : ∀ n : ℕ, DepsBelow n (pastBlock k ⁻¹' s ∩ {ω | tauStop k ω = n}) := by
    intro n ω ω' h
    have e1 := depsBelow_range_map n s ω ω' h
    have e2 := hτ n ω ω' h
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, pastBlock] at e1 e2 ⊢
    constructor
    · rintro ⟨a, b⟩
      have b' := e2.1 b
      refine ⟨?_, b'⟩
      rw [b'] 
      rw [b] at a
      simpa using e1.1 (by simpa using a)
    · rintro ⟨a, b⟩
      have b' := e2.2 b
      refine ⟨?_, b'⟩
      rw [b']
      rw [b] at a
      simpa using e1.2 (by simpa using a)
  have h1 := strongMarkov_inter W.nu (τ := tauStop k) (A := pastBlock k ⁻¹' s) (B := t) hA ht
  have hlhs : W.lawN (pastBlock k ⁻¹' s ∩ (fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ) ⁻¹' t) =
      W.lawN (pastBlock k ⁻¹' s ∩ {ω | tauStop k ω ≠ ⊤} ∩
        {ω | shiftN (tauStop k ω).toNat ω ∈ t}) := by
    rw [← measure_inter_conull (s := pastBlock k ⁻¹' s ∩
      (fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ) ⁻¹' t) hc]
    congr 1
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hrhs : W.lawN (pastBlock k ⁻¹' s ∩ {ω | tauStop k ω ≠ ⊤}) = W.lawN (pastBlock k ⁻¹' s) :=
    measure_inter_conull hc
  rw [hlhs, h2]
  change (iidLaw W.nu) _ = _
  rw [h1]
  change W.lawN (pastBlock k ⁻¹' s ∩ {ω | tauStop k ω ≠ ⊤}) * W.lawN t = _
  rw [hrhs]

/-- Independence of `f ∘ h` and `g ∘ h` under `μ` from independence of `f` and `g` under `μ.map h`. -/
theorem indepFun_comp_of_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → Ω'}
    (hh : AEMeasurable h μ) {f : Ω' → α} {g : Ω' → β} (hf : AEMeasurable f (μ.map h))
    (hg : AEMeasurable g (μ.map h)) (hind : IndepFun f g (μ.map h)) :
    IndepFun (fun ω => f (h ω)) (fun ω => g (h ω)) μ := by
  have : IsFiniteMeasure (μ.map h) := Measure.isFiniteMeasure_map μ h
  refine indepFun_of_map_pair_eq hf hg (hf.comp_aemeasurable hh) (hg.comp_aemeasurable hh) ?_ hind
  exact AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg) hh

theorem indepFun_pastOf_shiftSeq (W : Weights) (k : ℤ) :
    IndepFun (fun ξ => pastOf ξ k) (fun ξ => shiftSeq ξ (tauZ ξ k)) W.lawZ := by
  have hP : AEMeasurable (fun ξ : ℤ → Step => shiftSeq ξ 0) W.lawZ := zl_measurable_shift0.aemeasurable
  have hτ := isCoordStoppingTime_tauStop k
  have h := indepFun_comp_of_map (μ := W.lawZ) hP (f := pastBlock k)
    (g := fun ζ : ℕ → Step => shiftN (tauStop k ζ).toNat ζ)
    (by rw [zl_map_shift0]; exact (measurable_pastBlock k).aemeasurable)
    (by rw [zl_map_shift0]; exact (measurable_shiftTau hτ).aemeasurable)
    (by rw [zl_map_shift0]; exact indepFun_pastBlock_shift W k)
  refine h.congr ?_ ?_
  · exact (ae_pastOf_eq W k).mono fun ξ h => h.symm
  · exact (ae_shiftSeq_tauZ W k).mono fun ξ h => h.symm

/-- **Strong Markov at `τ_k`**: the steps before `τ_k` are independent of the walk after `τ_k`. -/
theorem indep_past_future_tau (W : Weights) (k : ℤ) :
    Indep (MeasurableSpace.comap (fun ξ => pastOf ξ k) ⊤)
      (MeasurableSpace.comap (fun ξ => shiftSeq ξ (tauZ ξ k)) inferInstance) W.lawZ :=
  indepFun_pastOf_shiftSeq W k

end BipolarBusemann.Internal.Section4

end
