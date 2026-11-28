module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45SkelIndep

/-!
# Lemma 4.5, assembly (packet B9a)

* `lemma45_of_glue`: **conditional helper** (not the statement `lemma45`).  The conclusion of Lemma 4.5 for a
  fixed `k`, from the three source facts of its proof: the right side at `τ_k` is the right side of the
  quadrant (`ae_qSide_right_eq_hat`), the glue functions `Γ₁, Γ₂, Γ₃` of `qSide_functions`, and the almost sure
  definedness of the two sides.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory

theorem ae_exists_tau (W : Weights) (k : ℤ) :
    ∀ᵐ ξ ∂W.lawZ, ∃ n : ℕ, tauK (shiftSeq ξ 0) k = some n ∧ tauZ ξ k = (n : ℤ) := by
  filter_upwards [ae_tauK_isSome W] with ξ h
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, hn, by simp [tauZ, hn]⟩

theorem indepFun_of_indep_sup {Ω β γ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m1 m2 : MeasurableSpace Ω} (h : Indep m1 m2 μ) [MeasurableSpace β] [MeasurableSpace γ]
    {f : Ω → β} {g : Ω → γ} (hf : Measurable[m1] f) (hg : Measurable[m2] g) : IndepFun f g μ :=
  indep_of_indep_of_le_left (indep_of_indep_of_le_right h hg.comap_le) hf.comap_le

theorem measurable_glue3 {Ω : Type*} [MeasurableSpace Ω] {P : Ω → List Step}
    {A C : Ω → Option LocalMap} (hP : Measurable P) (hA : Measurable A) (hC : Measurable C)
    {Γ : List Step → Option LocalMap → Option LocalMap → Option LocalMap}
    (hΓ : ∀ l, Measurable fun a : Option LocalMap × Option LocalMap => Γ l a.1 a.2) :
    Measurable fun ω => Γ (P ω) (A ω) (C ω) :=
  (measurable_from_prod_countable_right (f := fun p : List Step × (Option LocalMap × Option LocalMap) =>
      Γ p.1 p.2.1 p.2.2) hΓ).comp (hP.prodMk (hA.prodMk hC))

theorem measurable_glue3r {Ω : Type*} [MeasurableSpace Ω] {P : Ω → List Step}
    {B : Ω → Option LocalMap} (hP : Measurable P) (hB : Measurable B)
    {Γ : List Step → Option LocalMap → Option LocalMap} (hΓ : ∀ l, Measurable (Γ l)) :
    Measurable fun ω => Γ (P ω) (B ω) :=
  (measurable_from_prod_countable_right (f := fun p : List Step × Option LocalMap => Γ p.1 p.2) hΓ).comp
    (hP.prodMk hB)

/-- The four σ-algebras of the measurable skeleton. -/
abbrev skelM (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) : Fin 4 → MeasurableSpace (ℤ → Step) :=
  ![MeasurableSpace.comap (skelP k) ⊤,
    MeasurableSpace.comap (skelA W X left true k) inferInstance,
    MeasurableSpace.comap (skelA W X left false k) inferInstance,
    MeasurableSpace.comap (skelC k) inferInstance]

theorem skelM_le (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) (i : Fin 4) :
    skelM W X left k i ≤ (inferInstance : MeasurableSpace (ℤ → Step)) := by
  fin_cases i
  · exact (measurable_skelP k).comap_le
  · exact (measurable_skelA W X left true k).comap_le
  · exact (measurable_skelA W X left false k).comap_le
  · exact (measurable_skelC k).comap_le

theorem skelM_indep (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    iIndep (skelM W X left k) W.lawZ := skeleton_indep_meas W X left k

/-- `(past, A, C) ⟂ B`. -/
theorem skel_indep_013_2 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Indep (skelM W X left k 0 ⊔ skelM W X left k 1 ⊔ skelM W X left k 3) (skelM W X left k 2) W.lawZ := by
  have := indep_iSup_of_disjoint (skelM_le W X left k) (skelM_indep W X left k)
    (S := ({0, 1, 3} : Set (Fin 4))) (T := ({2} : Set (Fin 4))) (by
      rw [Set.disjoint_left]; intro i hi hi2; simp at hi hi2; subst hi2; simp at hi)
  simp only [iSup_insert, iSup_singleton] at this
  rwa [← sup_assoc] at this

/-- `(C, A) ⟂ (past, B)`. -/
theorem skel_indep_31_02 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Indep (skelM W X left k 3 ⊔ skelM W X left k 1) (skelM W X left k 0 ⊔ skelM W X left k 2) W.lawZ := by
  have := indep_iSup_of_disjoint (skelM_le W X left k) (skelM_indep W X left k)
    (S := ({3, 1} : Set (Fin 4))) (T := ({0, 2} : Set (Fin 4))) (by
      rw [Set.disjoint_left]; intro i hi hi2; simp at hi hi2; rcases hi with rfl | rfl <;> simp at hi2)
  simp only [iSup_insert, iSup_singleton] at this
  exact this

theorem measurable_skelM_0 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Measurable[skelM W X left k 0] (skelP k) := comap_measurable _

theorem measurable_skelM_1 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Measurable[skelM W X left k 1] (skelA W X left true k) := comap_measurable _

theorem measurable_skelM_2 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Measurable[skelM W X left k 2] (skelA W X left false k) := comap_measurable _

theorem measurable_skelM_3 (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    Measurable[skelM W X left k 3] (skelC k) := comap_measurable _

/-- The law of the measurable side variables does not depend on `k`. -/
theorem map_skelA (W : Weights) (X : XDPKind) (left side : Bool) (k : ℤ) :
    W.lawZ.map (skelA W X left side k) =
      (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)).map (qSideMk W X left side) := by
  have hZm : Measurable fun ξ => ZlZhatT (stopU k ξ) := (zl_measurable_ZhatT W).comp (measurable_stopU k)
  have hmapE : W.lawZ.map (fun ξ => ZlZhatT (stopU k ξ)) = W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0) := by
    rw [← map_ZhatU W k]
    exact Measure.map_congr ((ae_Zhat_eq_stop W k).mono fun _ h => h.symm)
  have : skelA W X left side k = qSideMk W X left side ∘ fun ξ => ZlZhatT (stopU k ξ) := rfl
  rw [this, ← Measure.map_map (measurable_qSideMk W X left side) hZm, hmapE]

/-- The law of `(M̂', A)` does not depend on `k`. -/
theorem map_skelCA (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    W.lawZ.map (fun ξ => (skelC k ξ, skelA W X left true k ξ)) =
      W.lawN.map (fun ζ => (hatMap' ζ, qSideMk W X left true (ZlZhatT ζ))) := by
  have hΨ : Measurable fun ζ : ℕ → Step => (hatMap' ζ, qSideMk W X left true (ZlZhatT ζ)) :=
    measurable_hatMap'.prodMk ((measurable_qSideMk W X left true).comp (zl_measurable_ZhatT W))
  have : (fun ξ => (skelC k ξ, skelA W X left true k ξ)) =
      (fun ζ : ℕ → Step => (hatMap' ζ, qSideMk W X left true (ZlZhatT ζ))) ∘ stopU k := rfl
  rw [this, ← Measure.map_map hΨ (measurable_stopU k), map_stopU W k]

/-- **Lemma 4.5, conditional on the three source facts of its proof.**  (Conditional helper with a distinct name;
the statement `lemma45` needs `ae_qSide_right_eq_hat` (`h3`), `qSide_functions` (`h4`) and the almost sure
definedness of the two sides in `M_{0,∞}` (`hsome`).) -/
theorem lemma45_of_glue (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ)
    (h3 : ∀ᵐ ξ ∂W.lawZ, ∀ (k n : ℕ), tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left xdp false (shiftSeq ξ 0) (k : ℤ) =
        qSideMap left xdp false (Zhat (shiftSeq ξ (n : ℤ))) 0)
    (h4 : ∃ (Γ₁ : List Step → Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₂ : Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₃ : List Step → Option LocalMap → Option LocalMap),
      (∀ l, Measurable fun a : Option LocalMap × Option LocalMap => Γ₁ l a.1 a.2) ∧
      Measurable (fun a : Option LocalMap × Option LocalMap => Γ₂ a.1 a.2) ∧ (∀ l, Measurable (Γ₃ l)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
        (0 ≤ k → qSideMap left xdp true (shiftSeq ξ 0) k =
          Γ₁ (pastOf ξ k) (qSideMap left xdp true (Zhat (shiftSeq ξ (n : ℤ))) 0)
            (hatMap' (shiftSeq ξ (n : ℤ)))) ∧
        (k ≤ 0 → qSideMap left xdp true (shiftSeq ξ 0) k =
          Γ₂ (hatMap' (shiftSeq ξ (n : ℤ))) (qSideMap left xdp true (Zhat (shiftSeq ξ (n : ℤ))) 0)) ∧
        (k ≤ 0 → qSideMap left xdp false (shiftSeq ξ 0) k =
          Γ₃ (pastOf ξ k) (qSideMap left xdp false (Zhat (shiftSeq ξ (n : ℤ))) 0)))
    (hsome : ∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) := by
  obtain ⟨Γ₁, Γ₂, Γ₃, hΓ₁, hΓ₂, hΓ₃, hae⟩ := h4
  have hR1 : ∀ j : ℤ, 0 ≤ j → (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) j) =ᵐ[W.lawZ]
      skelA W xdp left false j := by
    intro j hj
    filter_upwards [h3, ae_exists_tau W j, ae_qSide_eq_skelA W xdp left false j] with ξ h1 ⟨n, hn, htz⟩ h2
    have hn' : tauK (shiftSeq ξ 0) ((j.toNat : ℕ) : ℤ) = some n := by
      rw [Int.toNat_of_nonneg hj]; exact hn
    have := h1 j.toNat n hn'
    rw [Int.toNat_of_nonneg hj] at this
    show qSideMap left xdp false (shiftSeq ξ 0) j = skelA W xdp left false j ξ
    rw [this, ← htz]; exact h2
  have hL1 : ∀ j : ℤ, 0 ≤ j → (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) j) =ᵐ[W.lawZ]
      fun ξ => Γ₁ (skelP j ξ) (skelA W xdp left true j ξ) (skelC j ξ) := by
    intro j hj
    filter_upwards [hae, ae_exists_tau W j, ae_pastOf_eq_skelP W j, ae_qSide_eq_skelA W xdp left true j,
      ae_hat'_eq_skelC W j] with ξ h1 ⟨n, hn, htz⟩ e2 e3 e4
    have := (h1 j n hn).1 hj
    have e2' : pastOf ξ j = skelP j ξ := e2
    have e3' : qSideMap left xdp true (Zhat (shiftSeq ξ (tauZ ξ j))) 0 = skelA W xdp left true j ξ := e3
    have e4' : hatMap' (shiftSeq ξ (tauZ ξ j)) = skelC j ξ := e4
    show qSideMap left xdp true (shiftSeq ξ 0) j = _
    rw [this, ← htz, e2', e3', e4']
  have hL2 : ∀ j : ℤ, j ≤ 0 → (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) j) =ᵐ[W.lawZ]
      fun ξ => Γ₂ (skelC j ξ) (skelA W xdp left true j ξ) := by
    intro j hj
    filter_upwards [hae, ae_exists_tau W j, ae_qSide_eq_skelA W xdp left true j,
      ae_hat'_eq_skelC W j] with ξ h1 ⟨n, hn, htz⟩ e3 e4
    have := (h1 j n hn).2.1 hj
    have e3' : qSideMap left xdp true (Zhat (shiftSeq ξ (tauZ ξ j))) 0 = skelA W xdp left true j ξ := e3
    have e4' : hatMap' (shiftSeq ξ (tauZ ξ j)) = skelC j ξ := e4
    show qSideMap left xdp true (shiftSeq ξ 0) j = _
    rw [this, ← htz, e3', e4']
  have hR3 : ∀ j : ℤ, j ≤ 0 → (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) j) =ᵐ[W.lawZ]
      fun ξ => Γ₃ (skelP j ξ) (skelA W xdp left false j ξ) := by
    intro j hj
    filter_upwards [hae, ae_exists_tau W j, ae_pastOf_eq_skelP W j,
      ae_qSide_eq_skelA W xdp left false j] with ξ h1 ⟨n, hn, htz⟩ e2 e3
    have := (h1 j n hn).2.2 hj
    have e2' : pastOf ξ j = skelP j ξ := e2
    have e3' : qSideMap left xdp false (Zhat (shiftSeq ξ (tauZ ξ j))) 0 = skelA W xdp left false j ξ := e3
    show qSideMap left xdp false (shiftSeq ξ 0) j = _
    rw [this, ← htz, e2', e3']
  refine ⟨hsome, ?_, ?_, ?_⟩
  · rcases le_total 0 k with hk | hk
    · have hm01 : skelM W xdp left k 0 ≤ skelM W xdp left k 0 ⊔ skelM W xdp left k 1 ⊔ skelM W xdp left k 3 :=
        le_sup_left.trans le_sup_left
      have hm11 : skelM W xdp left k 1 ≤ skelM W xdp left k 0 ⊔ skelM W xdp left k 1 ⊔ skelM W xdp left k 3 :=
        le_sup_right.trans le_sup_left
      have hm31 : skelM W xdp left k 3 ≤ skelM W xdp left k 0 ⊔ skelM W xdp left k 1 ⊔ skelM W xdp left k 3 :=
        le_sup_right
      have hmeas : Measurable[skelM W xdp left k 0 ⊔ skelM W xdp left k 1 ⊔ skelM W xdp left k 3]
          (fun ξ => Γ₁ (skelP k ξ) (skelA W xdp left true k ξ) (skelC k ξ)) :=
        @measurable_glue3 (ℤ → Step)
          (skelM W xdp left k 0 ⊔ skelM W xdp left k 1 ⊔ skelM W xdp left k 3) _ _ _
          ((measurable_skelM_0 W xdp left k).mono hm01 le_rfl)
          ((measurable_skelM_1 W xdp left k).mono hm11 le_rfl)
          ((measurable_skelM_3 W xdp left k).mono hm31 le_rfl) _ hΓ₁
      have hI := indepFun_of_indep_sup (skel_indep_013_2 W xdp left k) hmeas
        (measurable_skelM_2 W xdp left k)
      exact hI.congr (hL1 k hk).symm (hR1 k hk).symm
    · have hm1 : skelM W xdp left k 3 ≤ skelM W xdp left k 3 ⊔ skelM W xdp left k 1 := le_sup_left
      have hm2 : skelM W xdp left k 1 ≤ skelM W xdp left k 3 ⊔ skelM W xdp left k 1 := le_sup_right
      have hm3 : skelM W xdp left k 0 ≤ skelM W xdp left k 0 ⊔ skelM W xdp left k 2 := le_sup_left
      have hm4 : skelM W xdp left k 2 ≤ skelM W xdp left k 0 ⊔ skelM W xdp left k 2 := le_sup_right
      have hmeasL : Measurable[skelM W xdp left k 3 ⊔ skelM W xdp left k 1]
          (fun ξ => Γ₂ (skelC k ξ) (skelA W xdp left true k ξ)) :=
        hΓ₂.comp (((measurable_skelM_3 W xdp left k).mono hm1 le_rfl).prodMk
          ((measurable_skelM_1 W xdp left k).mono hm2 le_rfl))
      have hmeasR : Measurable[skelM W xdp left k 0 ⊔ skelM W xdp left k 2]
          (fun ξ => Γ₃ (skelP k ξ) (skelA W xdp left false k ξ)) :=
        @measurable_glue3r (ℤ → Step) (skelM W xdp left k 0 ⊔ skelM W xdp left k 2) _ _
          ((measurable_skelM_0 W xdp left k).mono hm3 le_rfl)
          ((measurable_skelM_2 W xdp left k).mono hm4 le_rfl) _ hΓ₃
      have hI := indepFun_of_indep_sup (skel_indep_31_02 W xdp left k) hmeasL hmeasR
      exact hI.congr (hL2 k hk).symm (hR3 k hk).symm
  · intro hk
    have hmeas : ∀ j : ℤ, Measurable (skelA W xdp left false j) := measurable_skelA W xdp left false
    refine ⟨((hmeas k).aemeasurable).congr (hR1 k hk).symm,
      ((hmeas 0).aemeasurable).congr (hR1 0 le_rfl).symm, ?_⟩
    rw [Measure.map_congr (hR1 k hk), Measure.map_congr (hR1 0 le_rfl), map_skelA, map_skelA]
  · intro hk
    have hmeas : ∀ j : ℤ, Measurable fun ξ => Γ₂ (skelC j ξ) (skelA W xdp left true j ξ) := fun j =>
      hΓ₂.comp ((measurable_skelC j).prodMk (measurable_skelA W xdp left true j))
    have hlaw : ∀ j : ℤ, W.lawZ.map (fun ξ => Γ₂ (skelC j ξ) (skelA W xdp left true j ξ)) =
        (W.lawN.map (fun ζ => (hatMap' ζ, qSideMk W xdp left true (ZlZhatT ζ)))).map
          (fun a : Option LocalMap × Option LocalMap => Γ₂ a.1 a.2) := by
      intro j
      rw [← map_skelCA W xdp left j, Measure.map_map hΓ₂
        ((measurable_skelC j).prodMk (measurable_skelA W xdp left true j))]
      rfl
    refine ⟨((hmeas k).aemeasurable).congr (hL2 k hk).symm,
      ((hmeas 0).aemeasurable).congr (hL2 0 le_rfl).symm, ?_⟩
    rw [Measure.map_congr (hL2 k hk), Measure.map_congr (hL2 0 le_rfl), hlaw, hlaw]

end BipolarBusemann.Internal.Section4

end
