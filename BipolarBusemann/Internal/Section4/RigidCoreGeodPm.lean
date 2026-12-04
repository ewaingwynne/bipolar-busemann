module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeodSector
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeMain

/-!
# Rigidity core (packet RIGID-CORE), round 2, geodesic part 2: the geodesic `P_m` is transported

* `PmFacts left X ζ`: at late stages, `P_m` is an arc of the outer face of each of its closed sides
  (`pm_sector_right`, `pm_sector_left`); `ae_pmFacts`: it holds almost surely.
* `sideReachId_of_next`: the reach of a restriction is closed under inverse first returns.
* `pm_prefix_transport`: **a partial isomorphism of a closed side of `P_m` maps the darts `2 * pm t` onto the
  darts `2 * pm' t`**, `t ≤ n`, for radius `≥ n + 1`.  This is the clause of the geodesic core for the geodesic
  bounding the side (`p = P_m` for the slice `m + 1`, `q = P_m` for the slice `m`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- At late stages, `P_m` is an arc of the outer face of each of its closed sides. -/
def PmFacts (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  ∀ (m : ℤ) (pm : ℕ → ℕ), qGeod left X ζ m = some pm → ∀ t : ℕ, ∀ᶠ K in atTop,
    pm (t + 1) < (stageN ζ K).E.length ∧
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) false) (2 * pm (t + 1)) (2 * pm t ^^^ 1) ∧
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) (2 * pm t ^^^ 1) (2 * pm (t + 1))

theorem pmFacts_of_reg {left : Bool} {X : XDPKind} {ζ : ℕ → Step}
    (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c) (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hJ : ∀ (k : ℤ) (p : ℕ → ℕ), qGeod left X ζ k = some p →
      RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range p) = ∅) :
    PmFacts left X ζ := by
  intro m pm hpm t
  obtain ⟨x, -, hpQ⟩ := qGeod_isQMost hpm
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hpQ.1 (t + 1)
  have ht0 := hKp t (by omega)
  have hlt : ((stageN ζ Kp).edge (pm t)).head < (stageN ζ Kp).nv :=
    ((good_stageN ζ Kp).inv.wf.edge_lt ht0).2
  obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
  filter_upwards [eventually_ge_atTop (max Kp kf)] with K hK
  have ht : pm t < (stageN ζ K).E.length := lt_of_lt_of_le ht0 (stageN_E_mono ζ (by omega))
  have ht1 : pm (t + 1) < (stageN ζ K).E.length :=
    lt_of_lt_of_le (hKp (t + 1) le_rfl) (stageN_E_mono ζ (by omega))
  have hhead : ((stageN ζ K).edge (pm t)).head = ((stageN ζ Kp).edge (pm t)).head :=
    Option.some.inj ((edgeEnd_head_eq ζ ht).symm.trans (edgeEnd_head_eq ζ ht0))
  have hfzK : p41Fz (stageN ζ K) ((stageN ζ K).edge (pm t)).head := by
    rw [hhead]; exact p41_fz_stageN ζ (by omega) hfz
  exact ⟨ht1, pm_sector_right hR hpQ.1 (hJ m pm hpm) ht ht1 hfzK,
    pm_sector_left hR hpQ.1 (hJ m pm hpm) ht ht1 hfzK⟩

/-- **`PmFacts` holds almost surely.** -/
theorem ae_pmFacts (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, PmFacts left X (shiftSeq ξ 0) := by
  filter_upwards [ae_planeReg W, ae_goodSeq_all W, ae_rightFaces_inter_leftFaces_empty W X left]
    with ξ hreg hG hJ
  obtain ⟨hLz, hRz⟩ := hG 0
  exact pmFacts_of_reg hLz hRz (hR_of_oscZ hreg.osc) hJ

/-- The reach of a restriction is closed under inverse first returns. -/
theorem sideReachId_of_next {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A)
    {j y z : ℕ} (hz : SideReachId s D X ρ j z) (hy : y < 2 * s.E.length ∧ y / 2 ∈ D)
    (h : StageNext s D y z) : SideReachId s D X ρ j y := by
  obtain ⟨x, hx, hxz⟩ := (sideReachId_iff K j z).1 hz
  have e1 : (K.e (K.e.symm ⟨y, hy⟩)).1 = y := by simp
  have h1 := K.stageNext (K.e.symm ⟨y, hy⟩)
  rw [e1] at h1
  have h2 : (K.e (A.rot (K.e.symm ⟨y, hy⟩))).1 = (K.e x).1 := (h1.unique h).trans hxz.symm
  have h3 : A.rot (K.e.symm ⟨y, hy⟩) = x := K.e.injective (Subtype.ext h2)
  exact ⟨N, A, K, K.e.symm ⟨y, hy⟩, (Reach_rot_iff A j _).2 (by rw [h3]; exact hx), e1⟩

/-- **The geodesic bounding a side is transported.** -/
theorem pm_prefix_transport {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (hF : PmFacts left X ζ)
    (hF' : PmFacts left X ζ') (side : Bool) {m m' : ℤ} {pm pm' : ℕ → ℕ}
    (hpm : qGeod left X ζ m = some pm) (hpm' : qGeod left X ζ' m' = some pm') (n : ℕ) :
    ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ (R : ℕ) (f : ℕ → ℕ), n + 1 ≤ R →
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
        (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
      ∀ t ≤ n, SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) t
        (2 * pm t) ∧ f (2 * pm t) = 2 * pm' t := by
  have hall := (Filter.eventually_all_finite (Set.finite_Iio n)).2 (fun t _ => hF m pm hpm t)
  have hall' := (Filter.eventually_all_finite (Set.finite_Iio n)).2 (fun t _ => hF' m' pm' hpm' t)
  filter_upwards [hall] with K hK
  filter_upwards [hall'] with K' hK' R f hR hf t
  have hs := restrSpec_of_restrPartIso hf
  have hroot := restrPartIso_root_reach (restrPartIso_mono (R₀ := 0) (Nat.zero_le _) hf)
  obtain ⟨N, N', A0, A0', K0, K0', ι, hι, hfι⟩ := hf
  induction t with
  | zero => exact fun _ => ⟨hroot, hs.root⟩
  | succ t ih =>
    intro htn
    obtain ⟨hr, hft⟩ := ih (by omega)
    have hx := sideReachId_inv hr
    have hrR : SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) R
        (2 * pm t) := sideReachId_mono hr (by omega)
    have e1 : f (2 * pm t ^^^ 1) = 2 * pm' t ^^^ 1 := by rw [hs.inv _ hrR, hft]
    obtain ⟨hlt, hNr, hNl⟩ := hK t (by simp only [Set.mem_Iio]; omega)
    obtain ⟨hlt', hNr', hNl'⟩ := hK' t (by simp only [Set.mem_Iio]; omega)
    cases side
    · have hy : 2 * pm (t + 1) < 2 * (stageN ζ K).E.length ∧
          2 * pm (t + 1) / 2 ∈ SideEdgesHalf ζ (Set.range pm) false :=
        ⟨by omega, by rw [show 2 * pm (t + 1) / 2 = pm (t + 1) by omega]; exact Or.inl ⟨t + 1, rfl⟩⟩
      have hy' : 2 * pm' (t + 1) < 2 * (stageN ζ' K').E.length ∧
          2 * pm' (t + 1) / 2 ∈ SideEdgesHalf ζ' (Set.range pm') false :=
        ⟨by omega, by rw [show 2 * pm' (t + 1) / 2 = pm' (t + 1) by omega]; exact Or.inl ⟨t + 1, rfl⟩⟩
      have hreach := sideReachId_of_next K0 hx hy hNr
      have hreachR := sideReachId_mono hreach (show t + 1 ≤ R by omega)
      have h1 := hs.next _ hreachR _ hNr
      rw [e1] at h1
      exact ⟨hreach, ksub_stageNext_inj K0' (hs.mem _ hreachR) hy' h1 hNr'⟩
    · have hreach := hx.next hNl
      have h1 := hs.next _ (sideReachId_mono hx (show t + 1 ≤ R by omega)) _ hNl
      rw [e1] at h1
      exact ⟨hreach, h1.unique hNl'⟩

end BipolarBusemann.Internal.Section4

end
