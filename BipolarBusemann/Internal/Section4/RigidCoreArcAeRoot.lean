module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeBasic

/-!
# Rigidity core (packet RIGID-CORE), round 2, part 2: the root anchors (sector argument)

For an infinite geodesic `pm` from a boundary vertex `x` without a face on both sides (J1), at a stage `K`
where `x` is frozen and carries at most one outer dart (`OuterOne`):

* `root_anchor_right`: the first return of the rotation to the closed right side of `pm` from the root dart
  `2 * pm 0` is the reverse of the outer dart `c` ending at `x`;
* `root_anchor_left`: the first return to the closed left side of `pm` from the outer dart `w` starting at `x`
  is the root dart `2 * pm 0`.

Proof (sector argument): the darts strictly between are not outer (outer uniqueness), so the wedge faces
between consecutive darts are recorded faces; starting from the face on the left (resp. right) of `pm 0` they
are all left (resp. right) faces of `pm`, being adjacent across edges off `pm`; an edge of the other closed
side in the sector would have a face on both sides of `pm`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- The faces on the two sides of a dart are adjacent across its edge. -/
theorem adj_of_darts {ζ : ℕ → Step} {K d f f' : ℕ} {P : Set ℕ}
    (h1 : faceIdOfDart (stageN ζ K) d = some f) (h2 : faceIdOfDart (stageN ζ K) (d ^^^ 1) = some f')
    (he : d / 2 ∉ P) : FaceAdjHalf ζ P f f' ∨ FaceAdjHalf ζ P f' f := by
  have s1 := sliceFaceSide_of_stage_dart h1
  have s2 := sliceFaceSide_of_stage_dart h2
  rw [xor1_div] at s2
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · rw [xor1_even] at s2
    have e1 : ¬ (2 * c % 2 = 1) := by omega
    have e2 : (2 * c + 1) % 2 = 1 := by omega
    simp only [e1, e2, decide_false, decide_true] at s1 s2
    exact Or.inl ⟨_, he, s1, s2⟩
  · rw [xor1_odd] at s2
    have e1 : ¬ (2 * c % 2 = 1) := by omega
    have e2 : (2 * c + 1) % 2 = 1 := by omega
    simp only [e1, e2, decide_false, decide_true] at s1 s2
    exact Or.inr ⟨_, he, s2, s1⟩

/-- The face on the side of the dart `d`, if any, lies in `S`. -/
def SideIn (ζ : ℕ → Step) (S : Set ℕ) (d : ℕ) : Prop :=
  ∀ a, faceSideHalf ζ (d / 2) (decide (d % 2 = 1)) = some a → a ∈ S

theorem sideIn_of_faceId {ζ : ℕ → Step} {K d f : ℕ} {S : Set ℕ}
    (h : faceIdOfDart (stageN ζ K) d = some f) (hf : f ∈ S) : SideIn ζ S d := by
  intro a ha
  rw [sliceFaceSide_of_stage_dart h] at ha
  rw [← Option.some.inj ha]; exact hf

theorem sideIn_of_none {ζ : ℕ → Step} {d : ℕ} {S : Set ℕ} (hodd : d % 2 = 1)
    (h : faceSideHalf ζ (d / 2) true = none) : SideIn ζ S d := by
  intro a ha
  simp only [hodd, decide_true] at ha
  rw [h] at ha
  exact absurd ha (by simp)

theorem sides_of_sideIn {ζ : ℕ → Step} {d : ℕ} {S : Set ℕ} (h1 : SideIn ζ S d)
    (h2 : SideIn ζ S (d ^^^ 1)) : ∀ (σ : Bool) (a : ℕ), faceSideHalf ζ (d / 2) σ = some a → a ∈ S := by
  unfold SideIn at h1 h2
  rw [xor1_div] at h2
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · rw [xor1_even] at h2
    have e1 : ¬ (2 * c % 2 = 1) := by omega
    have e2 : (2 * c + 1) % 2 = 1 := by omega
    simp only [e1, e2, decide_false, decide_true] at h1 h2
    intro σ a ha
    cases σ
    · exact h1 a ha
    · exact h2 a ha
  · rw [xor1_odd] at h2
    have e1 : ¬ (2 * c % 2 = 1) := by omega
    have e2 : (2 * c + 1) % 2 = 1 := by omega
    simp only [e1, e2, decide_false, decide_true] at h1 h2
    intro σ a ha
    cases σ
    · exact h2 a ha
    · exact h1 a ha

theorem rc_leftFaces_of_adj {ζ : ℕ → Step} {P : Set ℕ} {f f' : ℕ} (hf : f ∈ LeftFacesHalf ζ P)
    (h : FaceAdjHalf ζ P f f' ∨ FaceAdjHalf ζ P f' f) : f' ∈ LeftFacesHalf ζ P := by
  obtain ⟨e0, he0, f0, hf0, hr⟩ := hf
  exact ⟨e0, he0, f0, hf0, hr.tail h⟩

theorem rc_rightFaces_of_adj {ζ : ℕ → Step} {P : Set ℕ} {f f' : ℕ} (hf : f ∈ RightFacesHalf ζ P)
    (h : FaceAdjHalf ζ P f f' ∨ FaceAdjHalf ζ P f' f) : f' ∈ RightFacesHalf ζ P := by
  obtain ⟨e0, he0, f0, hf0, hr⟩ := hf
  exact ⟨e0, he0, f0, hf0, hr.tail h⟩

theorem en_xor_one_eq_vt (s : KState) (d : ℕ) : s.en (d ^^^ 1) = s.vt d := by
  have := vt_xor_one_eq_en s (d ^^^ 1)
  rw [xor1_xor1] at this
  exact this.symm

/-- The least positive return time of a rotation orbit to a dart of the same cycle. -/
theorem exists_min_pow {N : ℕ} (σ : Equiv.Perm (Fin N)) {a b : Fin N} (h : σ.SameCycle a b) :
    ∃ n, 0 < n ∧ (σ ^ n) a = b ∧ ∀ j, 0 < j → j < n → (σ ^ j) a ≠ b := by
  classical
  have hex : ∃ n, 0 < n ∧ (σ ^ n) a = b := by
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
      rw [pow_orderOf_eq_one]
      simpa using hi
    · exact ⟨i, hpos, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj hjn hb => Nat.find_min hex hjn ⟨hj, hb⟩⟩

/-- **The root anchor, right side.** -/
theorem root_anchor_right {X : XDPKind} {ζ : ℕ → Step} {x K : ℕ} {pm : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x pm)
    (hJ : RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) = ∅)
    (h0 : pm 0 < (stageN ζ K).E.length) (hO : OuterOne ζ K x) {c : ℕ}
    (hc : c ∈ (stageN ζ K).outerCycle) (hcen : (stageN ζ K).en c = x)
    (hcD : c / 2 ∈ SideEdgesHalf ζ (Set.range pm) false) :
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) false) (2 * pm 0) (c ^^^ 1) := by
  have hs := good_stageN ζ K
  have hclt : c < 2 * (stageN ζ K).E.length :=
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hc
  set R := (kmapCM (stageN ζ K) hs).rot with hR
  set A0 : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm 0, by omega⟩ with hA0
  set T : Fin (2 * (stageN ζ K).E.length) := ⟨c ^^^ 1, xor1_lt hclt⟩ with hT
  have hvA : (stageN ζ K).vt A0.1 = x := by
    have h1 := edgeEnd_tail_eq ζ h0
    rw [hp.1] at h1
    rw [hA0, vt_fwd]; exact (Option.some.inj h1).symm
  have hvT : (stageN ζ K).vt T.1 = x := by rw [hT, vt_xor_one_eq_en]; exact hcen
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A0).1 = x := fun j => (vt_rot_pow hs A0 j).trans hvA
  obtain ⟨n, hn0, hnT, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff).1 (hvA.trans hvT.symm))
  -- an outer dart of the sector is followed by `T`
  have hout : ∀ j, ((R ^ j) A0).1 ∈ (stageN ζ K).outerCycle → (R ^ (j + 1)) A0 = T := by
    intro j hj
    have h1 := rot_of_outer_next hs hc hclt ((R ^ j) A0).2
      (fun g hg hvg => hO.2 g hg _ hj (hvg.trans hcen) (hvj j))
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Fin.ext h1
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A0 ≠ A0 := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A0 = T := by
      have h2 : (R ^ n) A0 = (R ^ (n - j)) ((R ^ j) A0) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) A0).1 / 2 ∉ Set.range pm := by
    rintro j hj hjn ⟨t, ht⟩
    have := geod_dart_at_start hp ((R ^ j) A0).2 ht.symm (hvj j)
    exact hneA j hj hjn (Fin.ext this)
  -- the wedge faces are left faces
  have hQ : ∀ j, j < n → ((R ^ j) A0).1 ∉ (stageN ζ K).outerCycle →
      ∃ f, faceIdOfDart (stageN ζ K) ((R ^ j) A0).1 = some f ∧ f ∈ LeftFacesHalf ζ (Set.range pm) := by
    intro j
    induction j with
    | zero =>
      intro _ ho
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ 0) A0).2 ho
      refine ⟨f, hf, pm 0, ⟨0, rfl⟩, f, ?_, ReflTransGen.refl⟩
      have := sliceFaceSide_of_stage_dart hf
      have e1 : ((R ^ 0) A0).1 = 2 * pm 0 := rfl
      rw [e1] at this
      have e2 : ¬ (2 * pm 0 % 2 = 1) := by omega
      simpa [e2] using this
    | succ j ih =>
      intro hj ho
      have hoE : ((R ^ j) A0).1 ∉ (stageN ζ K).outerCycle := fun hh =>
        hmin (j + 1) (by omega) hj (hout j hh)
      obtain ⟨fj, hfj, hfjL⟩ := ih (by omega) hoE
      obtain ⟨f', hf'⟩ := faceId_of_not_outer ((R ^ (j + 1)) A0).2 ho
      have h2 := faceId_rot_xor ((R ^ j) A0) hoE
      rw [hfj] at h2
      have e : R ((R ^ j) A0) = (R ^ (j + 1)) A0 := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← hR, e] at h2
      exact ⟨f', hf', rc_leftFaces_of_adj hfjL
        (adj_of_darts hf' h2 (hnP (j + 1) (by omega) hj)).symm⟩
  refine ⟨n, hn0, ?_, T.2, by rw [xor1_div]; exact hcD, ?_⟩
  · rw [rotIter_eq_pow_bh3 hs n A0, ← hR, hnT]
  · intro j hj hjn z hz hzD
    rw [rotIter_eq_pow_bh3 hs j A0, ← hR] at hz
    have hzE : z = ((R ^ j) A0).1 := (Option.some.inj hz).symm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hoE : ((R ^ i) A0).1 ∉ (stageN ζ K).outerCycle := fun hh =>
      hmin (i + 1) (by omega) hjn (hout i hh)
    obtain ⟨fi, hfi, hfiL⟩ := hQ i (by omega) hoE
    have h2 := faceId_rot_xor ((R ^ i) A0) hoE
    rw [hfi] at h2
    have e : R ((R ^ i) A0) = (R ^ (i + 1)) A0 := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [← hR, e] at h2
    have hS2 : SideIn ζ (LeftFacesHalf ζ (Set.range pm)) (((R ^ (i + 1)) A0).1 ^^^ 1) :=
      sideIn_of_faceId h2 hfiL
    have hS1 : SideIn ζ (LeftFacesHalf ζ (Set.range pm)) ((R ^ (i + 1)) A0).1 := by
      by_cases ho : ((R ^ (i + 1)) A0).1 ∈ (stageN ζ K).outerCycle
      · obtain ⟨hodd, hnone⟩ := outer_frozen_odd hO.1 ho (Or.inl (hvj (i + 1)))
        exact sideIn_of_none hodd hnone
      · obtain ⟨f', hf', hf'L⟩ := hQ (i + 1) hjn ho
        exact sideIn_of_faceId hf' hf'L
    have hsides := sides_of_sideIn hS1 hS2
    rw [hzE] at hzD
    rcases hzD.2 with hP | ⟨f, hf, hside | hside⟩
    · exact hnP (i + 1) hj hjn hP
    · simp only [Bool.false_eq_true, ite_false] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hf, hsides _ _ hside⟩
      rw [hJ] at this; exact this
    · simp only [Bool.false_eq_true, ite_false] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hf, hsides _ _ hside⟩
      rw [hJ] at this; exact this

/-- **The root anchor, left side.** -/
theorem root_anchor_left {X : XDPKind} {ζ : ℕ → Step} {x K : ℕ} {pm : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x pm)
    (hJ : RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) = ∅)
    (h0 : pm 0 < (stageN ζ K).E.length) (hO : OuterOne ζ K x) {w : ℕ}
    (hw : w ∈ (stageN ζ K).outerCycle) (hwv : (stageN ζ K).vt w = x) :
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) w (2 * pm 0) := by
  have hs := good_stageN ζ K
  have hwlt : w < 2 * (stageN ζ K).E.length :=
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hw
  set R := (kmapCM (stageN ζ K) hs).rot with hR
  set A0 : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm 0, by omega⟩ with hA0
  set W : Fin (2 * (stageN ζ K).E.length) := ⟨w, hwlt⟩ with hW
  have hvA : (stageN ζ K).vt A0.1 = x := by
    have h1 := edgeEnd_tail_eq ζ h0
    rw [hp.1] at h1
    rw [hA0, vt_fwd]; exact (Option.some.inj h1).symm
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) W).1 = x := fun j => (vt_rot_pow hs W j).trans hwv
  obtain ⟨n, hn0, hnA, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff (x := W) (y := A0)).1 (hwv.trans hvA.symm))
  have hneW : ∀ j, 0 < j → j < n → (R ^ j) W ≠ W := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) W = A0 := by
      have h2 : (R ^ n) W = (R ^ (n - j)) ((R ^ j) W) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnA, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hno : ∀ j, 0 < j → j < n → ((R ^ j) W).1 ∉ (stageN ζ K).outerCycle := by
    intro j hj hjn ho
    exact hneW j hj hjn (Fin.ext (hO.2 _ ho w hw (hvj j) hwv))
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) W).1 / 2 ∉ Set.range pm := by
    rintro j hj hjn ⟨t, ht⟩
    have := geod_dart_at_start hp ((R ^ j) W).2 ht.symm (hvj j)
    exact hmin j hj hjn (Fin.ext this)
  have hstep : ∀ j, R ((R ^ j) W) = (R ^ (j + 1)) W := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  -- the wedge faces are right faces, backwards from the root dart
  have hQ : ∀ i, i + 1 < n → ∃ f, faceIdOfDart (stageN ζ K) ((R ^ (n - 1 - i)) W).1 = some f ∧
      f ∈ RightFacesHalf ζ (Set.range pm) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have ho := hno (n - 1) (by omega) (by omega)
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ (n - 1)) W).2 ho
      have h2 := faceId_rot_xor ((R ^ (n - 1)) W) ho
      rw [hf, ← hR, hstep, show n - 1 + 1 = n by omega, hnA] at h2
      refine ⟨f, hf, pm 0, ⟨0, rfl⟩, f, ?_, ReflTransGen.refl⟩
      have := sliceFaceSide_of_stage_dart h2
      rw [xor1_div] at this
      have e1 : A0.1 = 2 * pm 0 := rfl
      rw [e1, xor1_even] at this
      have e2 : (2 * pm 0 + 1) % 2 = 1 := by omega
      have e3 : 2 * pm 0 / 2 = pm 0 := by omega
      simpa [e2, e3] using this
    | succ i ih =>
      intro hi
      obtain ⟨f', hf', hf'R⟩ := ih (by omega)
      have ho := hno (n - 1 - (i + 1)) (by omega) (by omega)
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ (n - 1 - (i + 1))) W).2 ho
      have h2 := faceId_rot_xor ((R ^ (n - 1 - (i + 1))) W) ho
      rw [hf, ← hR, hstep, show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at h2
      exact ⟨f, hf, rc_rightFaces_of_adj hf'R
        (adj_of_darts hf' h2 (hnP (n - 1 - i) (by omega) (by omega)))⟩
  refine ⟨n, hn0, ?_, A0.2, ?_, ?_⟩
  · rw [rotIter_eq_pow_bh3 hs n W, ← hR, hnA]
  · rw [show (2 * pm 0) / 2 = pm 0 by omega]; exact Or.inl ⟨0, rfl⟩
  · intro j hj hjn z hz hzD
    rw [rotIter_eq_pow_bh3 hs j W, ← hR] at hz
    have hzE : z = ((R ^ j) W).1 := (Option.some.inj hz).symm
    obtain ⟨f', hf', hf'R⟩ := hQ (n - 1 - j) (by omega)
    rw [show n - 1 - (n - 1 - j) = j by omega] at hf'
    have hS1 : SideIn ζ (RightFacesHalf ζ (Set.range pm)) ((R ^ j) W).1 := sideIn_of_faceId hf' hf'R
    have hS2 : SideIn ζ (RightFacesHalf ζ (Set.range pm)) (((R ^ j) W).1 ^^^ 1) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · -- the reverse of `R W` is the outer dart before `w`
        have h1 := phi_xor_eq_rot_inv hs ((R ^ (0 + 1)) W)
        have e : R⁻¹ ((R ^ (0 + 1)) W) = W := by simp
        rw [← hR, e] at h1
        have hmem : (((R ^ (0 + 1)) W).1 ^^^ 1) ∈ (stageN ζ K).outerCycle := by
          have hsc : (phiOf hs).SameCycle W ⟨((R ^ (0 + 1)) W).1 ^^^ 1, xor1_lt ((R ^ (0 + 1)) W).2⟩ := by
            have := (Equiv.Perm.sameCycle_apply_right (f := phiOf hs)
              (x := ⟨((R ^ (0 + 1)) W).1 ^^^ 1, xor1_lt ((R ^ (0 + 1)) W).2⟩)
              (y := ⟨((R ^ (0 + 1)) W).1 ^^^ 1, xor1_lt ((R ^ (0 + 1)) W).2⟩)).2
              (Equiv.Perm.SameCycle.refl _ _)
            rw [h1] at this
            exact this.symm
          exact CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) hw hsc
        obtain ⟨hodd, hnone⟩ := outer_frozen_odd hO.1 hmem
          (Or.inr ((en_xor_one_eq_vt _ _).trans (hvj (0 + 1))))
        exact sideIn_of_none hodd hnone
      · have ho := hno i hi (by omega)
        obtain ⟨f, hf, hfR⟩ := hQ (n - 1 - i) (by omega)
        rw [show n - 1 - (n - 1 - i) = i by omega] at hf
        have h2 := faceId_rot_xor ((R ^ i) W) ho
        rw [hf, ← hR, hstep] at h2
        exact sideIn_of_faceId h2 hfR
    have hsides := sides_of_sideIn hS1 hS2
    rw [hzE] at hzD
    rcases hzD.2 with hP | ⟨f, hf, hside | hside⟩
    · exact hnP j hj hjn hP
    · simp only [ite_true] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hsides _ _ hside, hf⟩
      rw [hJ] at this; exact this
    · simp only [ite_true] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hsides _ _ hside, hf⟩
      rw [hJ] at this; exact this

end BipolarBusemann.Internal.Section4

end
