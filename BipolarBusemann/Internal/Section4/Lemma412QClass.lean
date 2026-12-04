module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallHat
public import BipolarBusemann.Internal.Section4.SliceClassStage
public import BipolarBusemann.Internal.Section4.SliceClassKSub
public import BipolarBusemann.Internal.Section4.SliceClassRestr
public import BipolarBusemann.Internal.Section4.SliceRestrBasic

/-!
# `HQuadCompare` (packet T6bF-2), part 1: slice classes of `M_{0,∞}` and of the quadrant map `M̂_{0,∞}`

Deterministic class comparison.  For a walk `ζ` with `L`, `R` unbounded below and a good quadrant walk
`Ẑ = Zhat ζ`, and a set `D̂` of active edges of `M(Ẑ)`, the class of the finite stage restrictions
(`MapWM.ofRel` of the eventual `KSubDM`s) of `M(ζ)` to the canonical image `canonEdges ζ D̂` equals the class
of the stage restrictions of `M(Ẑ)` to `D̂`, rooted at corresponding darts:

* `ksubDM_transfer_sub`: a `KSubDM` of the quadrant stage transfers along a `StageMatch` (cut times of `Ẑ`);
* `ksubDM_bound`: if `KSubDM`s to `D` exist at all late stages, `D` is contained in one stage (a counting
  argument), so it is finite;
* `ofRel_ksubDM_hat_canon`: the class equality.  A witness at one late cut time persists (`ksub_persist`) because
  the flags of the finite set `D` are eventually constant; the quadrant side has no missing edge at a cut time, so
  the restriction exists (`stageRestr_ksub`) and is unique up to `DIso` (`ksubDM_diso`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState Filter DirectedDistances.PlanarMap BipolarBusemann.Internal.Quadrant
  BipolarBusemann.CutGlue BipolarBusemann.Internal.LocalLimit.Ball

theorem dPhi_dart (ι : ℕ → ℕ) (a b : ℕ) (hb : b < 2) : dPhi ι (2 * a + b) = 2 * ι a + b := by
  unfold dPhi
  have h1 : (2 * a + b) / 2 = a := by omega
  have h2 : (2 * a + b) % 2 = b := by omega
  rw [h1, h2]

/-- **Transfer of a `KSubDM` from the quadrant stage to the half-plane stage along a `StageMatch`.** -/
theorem ksubDM_transfer_sub {s sh : KState} {D Dh D' : Set ℕ} {ι : ℕ → ℕ} {o : ℕ}
    (hsh : KState.Good sh) (h : StageMatch s sh D ι)
    (hcorr : ∀ a, a < sh.E.length → (a ∈ Dh ↔ ι a ∈ D'))
    (hsurj : ∀ e, e < s.E.length → e ∈ D' → ∃ a, a < sh.E.length ∧ ι a = e)
    {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (K : KSubDM sh Dh ∅ o M) :
    Nonempty (KSubDM s D' ∅ (dPhi ι o) M) := by
  have hmem : ∀ d : {d : ℕ // d < 2 * sh.E.length ∧ d / 2 ∈ Dh},
      dPhi ι d.1 < 2 * s.E.length ∧ dPhi ι d.1 / 2 ∈ D' := by
    intro d
    have hlt : d.1 / 2 < sh.E.length := by have := d.2.1; omega
    have h1 := h.rng (d.1 / 2) hlt
    rw [dPhi_div]
    refine ⟨?_, (hcorr _ hlt).1 d.2.2⟩
    unfold dPhi
    omega
  let Ψf : {d : ℕ // d < 2 * sh.E.length ∧ d / 2 ∈ Dh} →
      {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D'} := fun d => ⟨dPhi ι d.1, hmem d⟩
  have hbij : Function.Bijective Ψf := by
    constructor
    · intro d d' hdd
      have h1 : dPhi ι d.1 = dPhi ι d'.1 := congrArg Subtype.val hdd
      have h2 : ι (d.1 / 2) = ι (d'.1 / 2) := by
        have := congrArg (· / 2) h1
        simpa [dPhi_div] using this
      have h3 : d.1 % 2 = d'.1 % 2 := by
        have := congrArg (· % 2) h1
        simpa [dPhi_mod] using this
      have h4 := h.inj _ _ (by have := d.2.1; omega) (by have := d'.2.1; omega) h2
      apply Subtype.ext
      omega
    · intro y
      obtain ⟨a, ha, hia⟩ := hsurj (y.1 / 2) (by have := y.2.1; omega) y.2.2
      have haD : a ∈ Dh := (hcorr a ha).2 (by rw [hia]; exact y.2.2)
      refine ⟨⟨2 * a + y.1 % 2, by omega, by rw [show (2 * a + y.1 % 2) / 2 = a by omega]; exact haD⟩, ?_⟩
      apply Subtype.ext
      show dPhi ι (2 * a + y.1 % 2) = y.1
      unfold dPhi
      rw [show (2 * a + y.1 % 2) / 2 = a by omega, hia]
      omega
  let Ψ := Equiv.ofBijective Ψf hbij
  have hval : ∀ x : Fin N, ((K.e.trans Ψ) x).1 = dPhi ι (K.e x).1 := fun x => rfl
  refine ⟨⟨K.e.trans Ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [hval, hval, K.edgeInv, dPhi_xor]
  · intro x
    rw [hval, hval]
    obtain ⟨m, hm, e1, mn⟩ := K.rot x
    have hd := (K.e x).2.1
    obtain ⟨M', hM, hMr, hMmin⟩ := rot_transfer hsh h hcorr hsurj m hm (K.e x).1 (K.e (M.rot x)).1 hd e1 mn
    exact ⟨M', hM, hMr, hMmin⟩
  · intro x
    rw [K.missing x, hval, dPhi_div]
    have hd := (K.e x).2.1
    have ha : (K.e x).1 / 2 < sh.E.length := by omega
    have h1 := KState.E_getElem?_missing (s := sh) hd
    have h2 := KState.E_getElem?_missing (s := s) (d := 2 * ι ((K.e x).1 / 2))
      (by have := (h.rng _ ha).1; omega)
    rw [show 2 * ι ((K.e x).1 / 2) / 2 = ι ((K.e x).1 / 2) by omega] at h2
    simp only [Set.mem_empty_iff_false, false_or]
    rw [h1, h2, h.flag _ ha]
  · intro x
    rw [K.tail x, hval, dPhi_mod]
  · rw [hval, K.outer]

/-- **Counting.**  If restrictions to `D` exist at all late stages with one fixed map `M`, then every existing
edge of `D` lies in one stage. -/
theorem ksubDM_bound {ζ : ℕ → Step} {D : Set ℕ} {o N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (hex : ∀ e ∈ D, ∃ K, e < (stageN ζ K).E.length)
    (h : ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) D ∅ o M)) :
    ∃ k1, ∀ e ∈ D, e < (stageN ζ k1).E.length := by
  classical
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 h
  let T : ℕ → Finset ℕ := fun k =>
    (Finset.range (2 * (stageN ζ k).E.length)).filter (fun d => d / 2 ∈ D)
  have hcard : ∀ k, k0 ≤ k → (T k).card = N := by
    intro k hk
    obtain ⟨K⟩ := hk0 k hk
    have h1 := Nat.card_congr K.e
    have h2 : Nat.card {d : ℕ // d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ D} = (T k).card := by
      have : {d : ℕ | d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ D} = ↑(T k) := by
        ext d; simp [T]
      rw [show {d : ℕ // d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ D} =
        ↥{d : ℕ | d < 2 * (stageN ζ k).E.length ∧ d / 2 ∈ D} from rfl, Nat.card_coe_set_eq, this,
        Set.ncard_coe_finset]
    rw [← h2, ← h1]
    simp
  have hsub : ∀ a b, a ≤ b → T a ⊆ T b := by
    intro a b hab d hd
    simp only [T, Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact ⟨by have := stageN_E_mono ζ hab; omega, hd.2⟩
  refine ⟨k0, fun e he => ?_⟩
  obtain ⟨K, hK⟩ := hex e he
  have hK' : e < (stageN ζ (max K k0)).E.length :=
    lt_of_lt_of_le hK (stageN_E_mono ζ (le_max_left _ _))
  have heq : T k0 = T (max K k0) :=
    Finset.eq_of_subset_of_card_le (hsub _ _ (le_max_right _ _))
      (by rw [hcard _ (le_max_right _ _), hcard _ le_rfl])
  have hmem : 2 * e ∈ T (max K k0) := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rwa [Nat.mul_div_cancel_left _ (by norm_num)]⟩
  rw [← heq] at hmem
  simp only [T, Finset.mem_filter, Finset.mem_range] at hmem
  omega

/-- A restriction of a stage without missing edges has the vacuous outer-face condition. -/
theorem missingOuter_of_noMissing {s : KState} (hs : Good s) (D : Set ℕ) (o : ℕ)
    (hoS : o < 2 * s.E.length ∧ o / 2 ∈ D)
    (hnm : ∀ e, e < s.E.length → (s.edge e).missing = false) :
    MissingOuterS (kmap s hs) (dartSet s D) (dartSet_edgeInv hs D) ⟨o, hoS.1⟩ hoS.2 := by
  intro d _ hmiss
  exfalso
  have h1 : (s.E[d.1 / 2]?).map ERec.missing = some (s.edge (d.1 / 2)).missing :=
    KState.E_getElem?_missing d.2
  have h2 : (s.E[d.1 / 2]?).map ERec.missing = some true := hmiss
  rw [h1, hnm _ (by have := d.2; omega)] at h2
  simp at h2

theorem canonEdges_finite {ζ : ℕ → Step} {Dh : Set ℕ} (hfin : Dh.Finite) : (canonEdges ζ Dh).Finite := by
  have h1 : {i | lamId (Zhat ζ) i ∈ Dh}.Finite :=
    Set.Finite.preimage (fun a _ b _ h => KState.lamId_inj _ h) hfin
  exact (h1.image (fun i => lamId ζ (jdict ζ i))).subset (by rintro e ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)

theorem finite_of_canonEdges_finite {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {Dh : Set ℕ} (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat ζ) e)
    (hfin : (canonEdges ζ Dh).Finite) : Dh.Finite := by
  have h1 : {i | lamId ζ (jdict ζ i) ∈ canonEdges ζ Dh}.Finite :=
    Set.Finite.preimage (fun a _ b _ h => canon_jdict_inj hL hR (KState.lamId_inj _ h)) hfin
  refine (h1.image (fun i => lamId (Zhat ζ) i)).subset ?_
  intro e he
  obtain ⟨i, rfl⟩ := hact e he
  exact ⟨i, ⟨i, he, rfl⟩, rfl⟩

/-- **A cut time of `Ẑ` and the matching stage of `ζ`.** -/
theorem cutMatch {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (hg : BeadGood (Zhat ζ)) (Dh : Set ℕ)
    {k m : ℕ} (hnk : nS ζ k = m) (hc : IsCut (Zhat ζ) m) :
    ∃ (ι : ℕ → ℕ) (D : Set ℕ), StageMatch (stageN ζ k) (stageN (Zhat ζ) m) D ι ∧
      (∀ i ≤ m, ι (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i)) ∧
      (∀ a, a < (stageN (Zhat ζ) m).E.length → (a ∈ Dh ↔ ι a ∈ canonEdges ζ Dh)) ∧
      (∀ e, e < (stageN ζ k).E.length → e ∈ canonEdges ζ Dh →
        ∃ a, a < (stageN (Zhat ζ) m).E.length ∧ ι a = e) ∧
      (∀ e, e < (stageN (Zhat ζ) m).E.length → ((stageN (Zhat ζ) m).edge e).missing = false) := by
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR k
  rw [hnk] at hd
  have hC' : ∀ i ≤ m, ι (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i) := fun i hi => hC i (hnk ▸ hi)
  have hsm := stageMatch_of_dict (good_stageN ζ k) (good_stageN (Zhat ζ) m) hd
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hg.1 hc.1
  have hlam : ∀ a, a < (stageN (Zhat ζ) m).E.length → ∃ i ≤ m, lamId (Zhat ζ) i = a :=
    fun a ha => present_is_lam (Zhat ζ) m a ha (hpres a ha).1
  refine ⟨ι, _, hsm, hC', ?_, ?_, fun e he => (hpres e he).1⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := hlam a ha
    rw [hC' i hi]
    constructor
    · intro h; exact ⟨i, h, rfl⟩
    · rintro ⟨i', hi'D, hi'⟩
      have h1 := KState.lamId_inj ζ hi'
      have h2 := canon_jdict_inj hL hR h1
      rw [← h2]; exact hi'D
  · rintro e he ⟨i', -, rfl⟩
    exact hsm.surj _ he (canon_lam_S1c hL hR i')

variable {ζ : ℕ → Step}

/-- Direction (hat to half): late `KSubDM`s of the quadrant give late `KSubDM`s of the half plane. -/
theorem ksubDM_late_of_hat (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hg : BeadGood (Zhat ζ)) (Dh : Set ℕ) (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat ζ) e)
    {i0 : ℕ} {b : ℕ} (hb : b < 2) {N : ℕ} {M : DirectedMapWithMissing (Fin N)}
    (h2 : ∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat ζ) m) Dh ∅ (2 * lamId (Zhat ζ) i0 + b) M)) :
    ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) (canonEdges ζ Dh) ∅ (2 * lamId ζ (jdict ζ i0) + b) M) := by
  have hexh : ∀ e ∈ Dh, ∃ K, e < (stageN (Zhat ζ) K).E.length := by
    intro e he; obtain ⟨i, rfl⟩ := hact e he; exact ⟨i, KState.lamId_lt _ i⟩
  obtain ⟨m1, hm1⟩ := ksubDM_bound hexh h2
  have hDhfin : Dh.Finite := (Set.finite_lt_nat (stageN (Zhat ζ) m1).E.length).subset hm1
  have hDfin := canonEdges_finite (ζ := ζ) hDhfin
  have hexD : ∀ e ∈ canonEdges ζ Dh, ∃ K, e < (stageN ζ K).E.length := by
    rintro e ⟨i, -, rfl⟩; exact ⟨jdict ζ i, KState.lamId_lt _ _⟩
  obtain ⟨k0, hDlt, hfl⟩ := flags_stable_of_finite ζ hDfin hexD
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 h2
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (max M0 i0) (nS ζ k0))
  have hM0m : M0 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hi0m : i0 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  obtain ⟨k, hk, hnk⟩ := timeChange_surj (nS_mono ζ) (nS_step ζ) (nS_unbounded hL hR) k0 m
    ((le_max_right _ _).trans hm)
  obtain ⟨ι, D, hsm, hC, hcorr, hsurj, -⟩ := cutMatch hL hR hg Dh hnk hc
  obtain ⟨K⟩ := hM0 m hM0m
  obtain ⟨K'⟩ := ksubDM_transfer_sub (good_stageN (Zhat ζ) m) hsm hcorr hsurj K
  rw [dPhi_dart ι _ b hb, hC i0 hi0m] at K'
  have hDk : ∀ e ∈ canonEdges ζ Dh, e < (stageN ζ k).E.length := fun e he =>
    lt_of_lt_of_le (hDlt e he) (stageN_E_mono ζ hk)
  refine eventually_atTop.2 ⟨k, fun k' hk' => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  exact ksub_persist (good_stageN ζ k) (firstRet_stageN ζ k j) (stageN_E_mono ζ (Nat.le_add_right k j)) hDk
    (fun e he => by rw [hfl (k + j) (by omega) e he, hfl k hk e he]) K'

/-- Direction (half to hat): late `KSubDM`s of the half plane give a late `KSubDM` of the quadrant for an
isomorphic map. -/
theorem ksubDM_late_to_hat (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hg : BeadGood (Zhat ζ)) (Dh : Set ℕ) (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat ζ) e)
    {i0 : ℕ} (he0 : lamId (Zhat ζ) i0 ∈ Dh) {b : ℕ} (hb : b < 2) {N : ℕ}
    {M : DirectedMapWithMissing (Fin N)} (hM : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic)
    (h1 : ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) (canonEdges ζ Dh) ∅ (2 * lamId ζ (jdict ζ i0) + b) M)) :
    ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (hM' : M'.toCombinatorialMap.IsPlanar ∧ M'.IsAcyclic),
      (∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat ζ) m) Dh ∅ (2 * lamId (Zhat ζ) i0 + b) M')) ∧
      MapWM.mk M' hM' = MapWM.mk M hM := by
  have hexh : ∀ e ∈ Dh, ∃ K, e < (stageN (Zhat ζ) K).E.length := by
    intro e he; obtain ⟨i, rfl⟩ := hact e he; exact ⟨i, KState.lamId_lt _ i⟩
  have hexD : ∀ e ∈ canonEdges ζ Dh, ∃ K, e < (stageN ζ K).E.length := by
    rintro e ⟨i, -, rfl⟩; exact ⟨jdict ζ i, KState.lamId_lt _ _⟩
  obtain ⟨k1, hk1⟩ := ksubDM_bound hexD h1
  have hDfin : (canonEdges ζ Dh).Finite := (Set.finite_lt_nat (stageN ζ k1).E.length).subset hk1
  have hDhfin : Dh.Finite := finite_of_canonEdges_finite hL hR hact hDfin
  obtain ⟨m0, hDhlt, hflh⟩ := flags_stable_of_finite (Zhat ζ) hDhfin hexh
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 h1
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (max m0 i0) (nS ζ K0))
  have hm0m : m0 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hi0m : i0 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  obtain ⟨k, hk, hnk⟩ := timeChange_surj (nS_mono ζ) (nS_step ζ) (nS_unbounded hL hR) K0 m
    ((le_max_right _ _).trans hm)
  obtain ⟨ι, D, hsm, hC, hcorr, hsurj, hnm⟩ := cutMatch hL hR hg Dh hnk hc
  have hoS : 2 * lamId (Zhat ζ) i0 + b < 2 * (stageN (Zhat ζ) m).E.length ∧
      (2 * lamId (Zhat ζ) i0 + b) / 2 ∈ Dh := by
    refine ⟨by have := lamId_lt_ext (Zhat ζ) hi0m; omega, ?_⟩
    rw [show (2 * lamId (Zhat ζ) i0 + b) / 2 = lamId (Zhat ζ) i0 by omega]
    exact he0
  have hout := missingOuter_of_noMissing (good_stageN (Zhat ζ) m) Dh _ hoS hnm
  obtain ⟨KH⟩ := stageRestr_ksub (good_stageN (Zhat ζ) m) Dh _ hoS hout
  obtain ⟨KT⟩ := ksubDM_transfer_sub (good_stageN (Zhat ζ) m) hsm hcorr hsurj KH
  rw [dPhi_dart ι _ b hb, hC i0 hi0m] at KT
  obtain ⟨KM⟩ := hK0 k hk
  obtain ⟨d⟩ := BeadLink.ksubDM_diso KM KT
  have hM0 : (stageRestr (good_stageN (Zhat ζ) m) Dh _ hoS hout).toCombinatorialMap.IsPlanar ∧
      (stageRestr (good_stageN (Zhat ζ) m) Dh _ hoS hout).IsAcyclic :=
    ⟨isPlanar_of_diso d hM.1, isAcyclic_of_diso d hM.2⟩
  refine ⟨_, _, hM0, ?_, (mapWM_mk_eq hM hM0 d).symm⟩
  refine eventually_atTop.2 ⟨m, fun m' hm' => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm'
  exact ksub_persist (good_stageN (Zhat ζ) m) (firstRet_stageN (Zhat ζ) m j)
    (stageN_E_mono (Zhat ζ) (Nat.le_add_right m j))
    (fun e he => lt_of_lt_of_le (hDhlt e he) (stageN_E_mono (Zhat ζ) hm0m))
    (fun e he => by rw [hflh (m + j) (by omega) e he, hflh m hm0m e he]) KH

/-- **The class comparison.** -/
theorem ofRel_ksubDM_hat_canon (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hg : BeadGood (Zhat ζ)) (Dh : Set ℕ) (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat ζ) e)
    {i0 : ℕ} (he0 : lamId (Zhat ζ) i0 ∈ Dh) {b : ℕ} (hb : b < 2) :
    MapWM.ofRel (fun _ M => ∀ᶠ k in atTop, Nonempty (KSubDM (stageN ζ k) (canonEdges ζ Dh) ∅
        (2 * lamId ζ (jdict ζ i0) + b) M)) =
    MapWM.ofRel (fun _ M => ∀ᶠ m in atTop, Nonempty (KSubDM (stageN (Zhat ζ) m) Dh ∅
        (2 * lamId (Zhat ζ) i0 + b) M)) := by
  apply MapWM_ofRel_congr
  intro c
  constructor
  · rintro ⟨N, M, hM, h1, rfl⟩
    obtain ⟨N', M', hM', h2, he⟩ := ksubDM_late_to_hat hL hR hg Dh hact he0 hb hM h1
    exact ⟨N', M', hM', h2, he⟩
  · rintro ⟨N, M, hM, h2, rfl⟩
    exact ⟨N, M, hM, ksubDM_late_of_hat hL hR hg Dh hact hb h2, rfl⟩

end BipolarBusemann.Internal.Section4

end
