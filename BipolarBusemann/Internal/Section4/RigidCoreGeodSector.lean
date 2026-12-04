module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArcAeRoot

/-!
# Rigidity core (packet RIGID-CORE), round 2, geodesic part 1: sectors along a geodesic

* `outer_unique_of_frozen`: at most one outer dart of a stage starts at a frozen vertex;
* `sector_free`: **the two-seed sector lemma.**  At a frozen vertex `v`, for a rotation sector from the dart
  `A` to the dart `T` whose inner darts are off the path `P`, if the faces at the two ends of the sector lie
  in a set `S` of faces closed under adjacency across the edges off `P`, then every face next to an inner dart
  of the sector lies in `S` (the external corner, if it is in the sector, splits it into two chains, one from
  each seed);
* `geod_dart_at_vertex`: the darts of the edges of an infinite geodesic at the head of its `t`-th edge;
* `pm_sector_right`, `pm_sector_left`: along a geodesic `pm` without a face on both sides (J1), the first return
  to the closed right side from `2 * pm (t + 1)` is the reverse of `2 * pm t`, and the first return to the
  closed left side from the reverse of `2 * pm t` is `2 * pm (t + 1)`: the geodesic is an arc of the outer
  face of each of its closed sides.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- At most one outer dart of a stage starts at a frozen vertex. -/
theorem outer_unique_of_frozen {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {K v : ℕ}
    (hfz : p41Fz (stageN ζ K) v) :
    ∀ g ∈ (stageN ζ K).outerCycle, ∀ g' ∈ (stageN ζ K).outerCycle,
      (stageN ζ K).vt g = v → (stageN ζ K).vt g' = v → g = g' := by
  -- the start of an outer dart at a frozen vertex: an eastern or a western boundary vertex
  have key : ∀ g ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt g = v →
      (∃ i, g = 2 * lamId ζ (eta ζ i) + 1 ∧ v = endId ζ (eta ζ (i + 1)) false) ∨
      (∃ p, ∃ h : p < (stageN ζ K).LL.reverse.length, g = 2 * (stageN ζ K).LL.reverse[p] + 1 ∧
        westVtx ζ p = some v) := by
    intro g hg hv
    rcases mem_outerCycle_iff.mp hg with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [vt_fwd] at hv
      exact absurd (Or.inl ⟨b, hb, Or.inl hv⟩) hfz.2
    · rw [vt_fwd] at hv
      exact absurd (Or.inr (Or.inl ⟨b, hb, Or.inl hv⟩)) hfz.2
    · left
      rw [vt_bwd] at hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hent := lrEntry_eq ζ hi
      rw [lrEntry_eta hR i] at hent
      have hb' : (stageN ζ K).LR[i] = lamId ζ (eta ζ i) := (Option.some.inj hent).symm
      obtain ⟨-, -, h3⟩ := t17_edge hR i
      have helt : lamId ζ (eta ζ i) < (stageN ζ K).E.length := by
        rw [← hb']; exact (good_stageN ζ K).inv.wf.lt _ (by simp [List.getElem_mem hi])
      have hhead := Option.some.inj ((edgeEnd_head_eq ζ helt).symm.trans h3)
      rw [hb', hhead] at hv
      exact ⟨i, by rw [hb'], hv.symm⟩
    · right
      have hb' : b ∈ (stageN ζ K).LL.reverse := List.mem_reverse.mpr hb
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hb'
      have := ll_dart_vt (ζ := ζ) (K := K) hp
      rw [hv] at this
      exact ⟨p, hp, rfl, this⟩
  intro g hg g' hg' hv hv'
  rcases key g hg hv with ⟨i, rfl, hvi⟩ | ⟨p, hp, rfl, hvp⟩
  · rcases key g' hg' hv' with ⟨i', rfl, hvi'⟩ | ⟨p', hp', rfl, hvp'⟩
    · have hii : i = i' := by
        rcases lt_trichotomy i i' with h | h | h
        · exact absurd (hvi.symm.trans hvi')
            (endId_ne_eta hR (show 0 < i' + 1 by omega) (eta_lt_of_lt hR (by omega)))
        · exact h
        · exact absurd (hvi'.symm.trans hvi)
            (endId_ne_eta hR (show 0 < i + 1 by omega) (eta_lt_of_lt hR (by omega)))
      rw [hii]
    · exfalso
      have hx := t17_xk_nat hR (i + 1)
      rw [Nat.cast_add, Nat.cast_one, ← hvi] at hx
      exact westVtx_ne_east hR i hx hvp'
  · rcases key g' hg' hv' with ⟨i', rfl, hvi'⟩ | ⟨p', hp', rfl, hvp'⟩
    · exfalso
      have hx := t17_xk_nat hR (i' + 1)
      rw [Nat.cast_add, Nat.cast_one, ← hvi'] at hx
      exact westVtx_ne_east hR i' hx hvp
    · have hpp : p = p' := westVtx_inj hvp hvp'
      subst hpp
      rfl

/-- **The two-seed sector lemma.** -/
theorem sector_free {ζ : ℕ → Step} {K v : ℕ} {S P : Set ℕ}
    (hadj : ∀ f f', f ∈ S → (FaceAdjHalf ζ P f f' ∨ FaceAdjHalf ζ P f' f) → f' ∈ S)
    (hfz : p41Fz (stageN ζ K) v)
    (hU : ∀ g ∈ (stageN ζ K).outerCycle, ∀ g' ∈ (stageN ζ K).outerCycle,
      (stageN ζ K).vt g = v → (stageN ζ K).vt g' = v → g = g')
    (A T : Fin (2 * (stageN ζ K).E.length)) (hvA : (stageN ζ K).vt A.1 = v) {n : ℕ}
    (hnT : ((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ n) A = T)
    (hmin : ∀ j, 0 < j → j < n → ((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j) A ≠ T)
    (hnP : ∀ j, 0 < j → j < n →
      (((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j) A).1 / 2 ∉ P)
    (seedA : ∀ f, faceIdOfDart (stageN ζ K) A.1 = some f → f ∈ S)
    (seedT : ∀ f, faceIdOfDart (stageN ζ K) (T.1 ^^^ 1) = some f → f ∈ S) :
    ∀ j, 0 < j → j < n → ∀ (σ : Bool) (a : ℕ),
      faceSideHalf ζ ((((kmapCM (stageN ζ K) (good_stageN ζ K)).rot ^ j) A).1 / 2) σ = some a →
        a ∈ S := by
  have hs := good_stageN ζ K
  set R := (kmapCM (stageN ζ K) hs).rot with hR
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = v := fun j => (vt_rot_pow hs A j).trans hvA
  have hstep : ∀ j, R ((R ^ j) A) = (R ^ (j + 1)) A := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hdist : ∀ i i', i < i' → i' < n → (R ^ i) A ≠ (R ^ i') A := by
    intro i i' hii hi'n hEq
    have h1 : (R ^ i') A = (R ^ i) ((R ^ (i' - i)) A) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
    rw [h1] at hEq
    have h2 : A = (R ^ (i' - i)) A := (R ^ i).injective hEq
    have h3 : (R ^ (n - (i' - i))) A = T := by
      have h4 : (R ^ n) A = (R ^ (n - (i' - i))) ((R ^ (i' - i)) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h4, ← h2]
    exact hmin _ (by omega) (by omega) h3
  have hFwd : ∀ j, j < n → (∀ i ≤ j, ((R ^ i) A).1 ∉ (stageN ζ K).outerCycle) →
      ∃ f, faceIdOfDart (stageN ζ K) ((R ^ j) A).1 = some f ∧ f ∈ S := by
    intro j
    induction j with
    | zero =>
      intro _ hno
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ 0) A).2 (hno 0 le_rfl)
      exact ⟨f, hf, seedA f hf⟩
    | succ j ih =>
      intro hj hno
      obtain ⟨fj, hfj, hfjS⟩ := ih (by omega) (fun i hi => hno i (by omega))
      obtain ⟨f', hf'⟩ := faceId_of_not_outer ((R ^ (j + 1)) A).2 (hno (j + 1) le_rfl)
      have h2 := faceId_rot_xor ((R ^ j) A) (hno j (by omega))
      rw [hfj, ← hR, hstep] at h2
      exact ⟨f', hf', hadj _ _ hfjS (adj_of_darts hf' h2 (hnP (j + 1) (by omega) hj)).symm⟩
  have hBwd : ∀ i, i < n → (∀ l, n - 1 - i ≤ l → l < n → ((R ^ l) A).1 ∉ (stageN ζ K).outerCycle) →
      ∃ f, faceIdOfDart (stageN ζ K) ((R ^ (n - 1 - i)) A).1 = some f ∧ f ∈ S := by
    intro i
    induction i with
    | zero =>
      intro hi hno
      have ho := hno (n - 1) (by omega) (by omega)
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ (n - 1)) A).2 ho
      have h2 := faceId_rot_xor ((R ^ (n - 1)) A) ho
      rw [hf, ← hR, hstep, show n - 1 + 1 = n by omega, hnT] at h2
      exact ⟨f, hf, seedT f h2⟩
    | succ i ih =>
      intro hi hno
      obtain ⟨f', hf', hf'S⟩ := ih (by omega) (fun l hl hln => hno l (by omega) hln)
      have ho := hno (n - 1 - (i + 1)) le_rfl (by omega)
      obtain ⟨f, hf⟩ := faceId_of_not_outer ((R ^ (n - 1 - (i + 1))) A).2 ho
      have h2 := faceId_rot_xor ((R ^ (n - 1 - (i + 1))) A) ho
      rw [hf, ← hR, hstep, show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at h2
      exact ⟨f, hf, hadj _ _ hf'S (adj_of_darts hf' h2 (hnP (n - 1 - i) (by omega) (by omega)))⟩
  have hG : ∀ j, j < n → SideIn ζ S ((R ^ j) A).1 ∧ SideIn ζ S (((R ^ (j + 1)) A).1 ^^^ 1) := by
    intro j hj
    by_cases ho : ((R ^ j) A).1 ∈ (stageN ζ K).outerCycle
    · obtain ⟨hodd, hnone⟩ := outer_frozen_odd hfz ho (Or.inl (hvj j))
      refine ⟨sideIn_of_none hodd hnone, ?_⟩
      have h1 := phi_xor_eq_rot_inv hs ((R ^ (j + 1)) A)
      have e : R⁻¹ ((R ^ (j + 1)) A) = (R ^ j) A := by rw [← hstep]; simp
      rw [← hR, e] at h1
      have hmem : (((R ^ (j + 1)) A).1 ^^^ 1) ∈ (stageN ζ K).outerCycle := by
        have hsc : (phiOf hs).SameCycle ((R ^ j) A)
            ⟨((R ^ (j + 1)) A).1 ^^^ 1, xor1_lt ((R ^ (j + 1)) A).2⟩ := by
          have := (Equiv.Perm.sameCycle_apply_right (f := phiOf hs)
            (x := ⟨((R ^ (j + 1)) A).1 ^^^ 1, xor1_lt ((R ^ (j + 1)) A).2⟩)
            (y := ⟨((R ^ (j + 1)) A).1 ^^^ 1, xor1_lt ((R ^ (j + 1)) A).2⟩)).2
            (Equiv.Perm.SameCycle.refl _ _)
          rw [h1] at this
          exact this.symm
        exact CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) ho hsc
      obtain ⟨hodd', hnone'⟩ := outer_frozen_odd hfz hmem
        (Or.inr ((en_xor_one_eq_vt _ _).trans (hvj (j + 1))))
      exact sideIn_of_none hodd' hnone'
    · have hf : ∃ f, faceIdOfDart (stageN ζ K) ((R ^ j) A).1 = some f ∧ f ∈ S := by
        by_cases hall : ∀ i ≤ j, ((R ^ i) A).1 ∉ (stageN ζ K).outerCycle
        · exact hFwd j hj hall
        · push Not at hall
          obtain ⟨a, haj, hao⟩ := hall
          have haj' : a < j := lt_of_le_of_ne haj (fun h => ho (h ▸ hao))
          have := hBwd (n - 1 - j) (by omega) (fun l hl hln hlo =>
            hdist a l (by omega) hln (Fin.ext (hU _ hao _ hlo (hvj a) (hvj l))))
          rwa [show n - 1 - (n - 1 - j) = j by omega] at this
      obtain ⟨f, hff, hfS⟩ := hf
      have h2 := faceId_rot_xor ((R ^ j) A) ho
      rw [hff, ← hR, hstep] at h2
      exact ⟨sideIn_of_faceId hff hfS, sideIn_of_faceId h2 hfS⟩
  intro j hj hjn
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact sides_of_sideIn (hG (i + 1) hjn).1 (hG i (by omega)).2

/-- The darts of the edges of an infinite geodesic at the head of its `t`-th edge. -/
theorem geod_dart_at_vertex {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {K E s t : ℕ} (hE : E < 2 * (stageN ζ K).E.length)
    (ht : p t < (stageN ζ K).E.length) (hEs : E / 2 = p s)
    (hv : (stageN ζ K).vt E = ((stageN ζ K).edge (p t)).head) :
    E = 2 * p (t + 1) ∨ E = 2 * p t + 1 := by
  have he : p s < (stageN ζ K).E.length := by omega
  have hht := edgeEnd_head_eq ζ ht
  rcases Nat.even_or_odd' E with ⟨c, rfl | rfl⟩
  · have hc : c = p s := by omega
    subst hc
    rw [vt_fwd] at hv
    have h1 := edgeEnd_tail_eq ζ he
    rw [hv, ← hht] at h1
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [hp.1] at h1
      exact absurd h1.symm (isInfGeodesic_head_ne_start hp t)
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [← (hp.2.1 s').2, hht] at h1
      have := isInfGeodesic_head_injective hp h1 hht
      left; rw [this]
  · have hc : c = p s := by omega
    subst hc
    rw [vt_bwd] at hv
    have h1 := edgeEnd_head_eq ζ he
    rw [hv] at h1
    have := isInfGeodesic_head_injective hp h1 hht
    right; rw [this]

/-- **The geodesic on the outer face of its closed right side.** -/
theorem pm_sector_right {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {x K t : ℕ}
    {pm : ℕ → ℕ} (hp : IsInfGeodesic X ζ x pm)
    (hJ : RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) = ∅)
    (ht : pm t < (stageN ζ K).E.length) (ht1 : pm (t + 1) < (stageN ζ K).E.length)
    (hfz : p41Fz (stageN ζ K) ((stageN ζ K).edge (pm t)).head) :
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) false) (2 * pm (t + 1))
      (2 * pm t ^^^ 1) := by
  have hs := good_stageN ζ K
  rw [xor1_even]
  set R := (kmapCM (stageN ζ K) hs).rot with hRd
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm (t + 1), by omega⟩ with hA
  set T : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm t + 1, by omega⟩ with hT
  have hvT : (stageN ζ K).vt T.1 = ((stageN ζ K).edge (pm t)).head := by rw [hT, vt_bwd]
  have hvA : (stageN ζ K).vt A.1 = ((stageN ζ K).edge (pm t)).head := by
    have h1 := (hp.2.1 t).2
    rw [edgeEnd_head_eq ζ ht, edgeEnd_tail_eq ζ ht1] at h1
    rw [hA, vt_fwd]; exact (Option.some.inj h1).symm
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = ((stageN ζ K).edge (pm t)).head :=
    fun j => (vt_rot_pow hs A j).trans hvA
  obtain ⟨n, hn0, hnT, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff (x := A) (y := T)).1 (hvA.trans hvT.symm))
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A ≠ A := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A = T := by
      have h2 : (R ^ n) A = (R ^ (n - j)) ((R ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) A).1 / 2 ∉ Set.range pm := by
    rintro j hj hjn ⟨s, hs'⟩
    rcases geod_dart_at_vertex hp ((R ^ j) A).2 ht hs'.symm (hvj j) with h | h
    · exact hneA j hj hjn (Fin.ext h)
    · exact hmin j hj hjn (Fin.ext h)
  have hsides := sector_free (S := LeftFacesHalf ζ (Set.range pm)) (P := Set.range pm)
    (fun f f' hf h => rc_leftFaces_of_adj hf h) hfz (outer_unique_of_frozen hR hfz) A T hvA hnT hmin hnP
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      have e2 : ¬ (2 * pm (t + 1) % 2 = 1) := by omega
      have e3 : 2 * pm (t + 1) / 2 = pm (t + 1) := by omega
      rw [hA] at this
      simp only [e2, e3, decide_false] at this
      exact ⟨pm (t + 1), ⟨t + 1, rfl⟩, f, this, ReflTransGen.refl⟩)
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      rw [hT, xor1_odd] at this
      have e2 : ¬ (2 * pm t % 2 = 1) := by omega
      have e3 : 2 * pm t / 2 = pm t := by omega
      simp only [e2, e3, decide_false] at this
      exact ⟨pm t, ⟨t, rfl⟩, f, this, ReflTransGen.refl⟩)
  refine ⟨n, hn0, ?_, T.2, ?_, ?_⟩
  · rw [rotIter_eq_pow_bh3 hs n A, ← hRd, hnT]
  · rw [show (2 * pm t + 1) / 2 = pm t by omega]; exact Or.inl ⟨t, rfl⟩
  · intro j hj hjn z hz hzD
    rw [rotIter_eq_pow_bh3 hs j A, ← hRd] at hz
    have hzE : z = ((R ^ j) A).1 := (Option.some.inj hz).symm
    rw [hzE] at hzD
    rcases hzD.2 with hP | ⟨f, hf, hside | hside⟩
    · exact hnP j hj hjn hP
    · simp only [Bool.false_eq_true, ite_false] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hf, hsides j hj hjn _ _ hside⟩
      rw [hJ] at this; exact this
    · simp only [Bool.false_eq_true, ite_false] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hf, hsides j hj hjn _ _ hside⟩
      rw [hJ] at this; exact this

/-- **The geodesic on the outer face of its closed left side.** -/
theorem pm_sector_left {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {x K t : ℕ}
    {pm : ℕ → ℕ} (hp : IsInfGeodesic X ζ x pm)
    (hJ : RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) = ∅)
    (ht : pm t < (stageN ζ K).E.length) (ht1 : pm (t + 1) < (stageN ζ K).E.length)
    (hfz : p41Fz (stageN ζ K) ((stageN ζ K).edge (pm t)).head) :
    StageNext (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) true) (2 * pm t ^^^ 1)
      (2 * pm (t + 1)) := by
  have hs := good_stageN ζ K
  rw [xor1_even]
  set R := (kmapCM (stageN ζ K) hs).rot with hRd
  set T : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm (t + 1), by omega⟩ with hT
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨2 * pm t + 1, by omega⟩ with hA
  have hvA : (stageN ζ K).vt A.1 = ((stageN ζ K).edge (pm t)).head := by rw [hA, vt_bwd]
  have hvT : (stageN ζ K).vt T.1 = ((stageN ζ K).edge (pm t)).head := by
    have h1 := (hp.2.1 t).2
    rw [edgeEnd_head_eq ζ ht, edgeEnd_tail_eq ζ ht1] at h1
    rw [hT, vt_fwd]; exact (Option.some.inj h1).symm
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = ((stageN ζ K).edge (pm t)).head :=
    fun j => (vt_rot_pow hs A j).trans hvA
  obtain ⟨n, hn0, hnT, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff (x := A) (y := T)).1 (hvA.trans hvT.symm))
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A ≠ A := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A = T := by
      have h2 : (R ^ n) A = (R ^ (n - j)) ((R ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) A).1 / 2 ∉ Set.range pm := by
    rintro j hj hjn ⟨s, hs'⟩
    rcases geod_dart_at_vertex hp ((R ^ j) A).2 ht hs'.symm (hvj j) with h | h
    · exact hmin j hj hjn (Fin.ext h)
    · exact hneA j hj hjn (Fin.ext h)
  have hsides := sector_free (S := RightFacesHalf ζ (Set.range pm)) (P := Set.range pm)
    (fun f f' hf h => rc_rightFaces_of_adj hf h) hfz (outer_unique_of_frozen hR hfz) A T hvA hnT hmin hnP
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      have e2 : (2 * pm t + 1) % 2 = 1 := by omega
      have e3 : (2 * pm t + 1) / 2 = pm t := by omega
      rw [hA] at this
      simp only [e2, e3, decide_true] at this
      exact ⟨pm t, ⟨t, rfl⟩, f, this, ReflTransGen.refl⟩)
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      rw [hT, xor1_even] at this
      have e2 : (2 * pm (t + 1) + 1) % 2 = 1 := by omega
      have e3 : (2 * pm (t + 1) + 1) / 2 = pm (t + 1) := by omega
      simp only [e2, e3, decide_true] at this
      exact ⟨pm (t + 1), ⟨t + 1, rfl⟩, f, this, ReflTransGen.refl⟩)
  refine ⟨n, hn0, ?_, T.2, ?_, ?_⟩
  · rw [rotIter_eq_pow_bh3 hs n A, ← hRd, hnT]
  · rw [show (2 * pm (t + 1)) / 2 = pm (t + 1) by omega]; exact Or.inl ⟨t + 1, rfl⟩
  · intro j hj hjn z hz hzD
    rw [rotIter_eq_pow_bh3 hs j A, ← hRd] at hz
    have hzE : z = ((R ^ j) A).1 := (Option.some.inj hz).symm
    rw [hzE] at hzD
    rcases hzD.2 with hP | ⟨f, hf, hside | hside⟩
    · exact hnP j hj hjn hP
    · simp only [ite_true] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hsides j hj hjn _ _ hside, hf⟩
      rw [hJ] at this; exact this
    · simp only [ite_true] at hf
      have : f ∈ RightFacesHalf ζ (Set.range pm) ∩ LeftFacesHalf ζ (Set.range pm) :=
        ⟨hsides j hj hjn _ _ hside, hf⟩
      rw [hJ] at this; exact this

end BipolarBusemann.Internal.Section4

end
