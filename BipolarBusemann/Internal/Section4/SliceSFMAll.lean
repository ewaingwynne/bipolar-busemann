module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRestrCond

/-!
# Slice structure (packet SS), round 3: the separating colouring, uniformly over the region

`slice_stage_outer_all` is `slice_stage_outer` (`SliceRegionFinOuter`) with one colouring `h` for all the faces
of the region at once: the region is finite (`slice_region_finite`), so the seeds and chains of all its faces are
seen in one late stage.  (The proof is that of `slice_stage_outer`; only the choice of the stage changes.)
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

open Classical in
/-- **The separating colouring of a late stage, uniformly over the (finite) region.** -/
theorem slice_stage_outer_all {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t)
    (hfin : (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)).Finite) (m : ℕ) :
    ∀ᶠ K in atTop, ∀ Pre B Post : List ℕ, (stageN ζ K).outerCycle = Pre ++ B ++ Post →
      Walk (stageN ζ K) x' B x → B ≠ [] →
      (∀ d ∈ B, (stageN ζ K).vt d = x' ∨ ¬ HasOut ζ ((stageN ζ K).vt d)) →
      ∃ h : ℕ → ZMod 2,
      (∀ d < 2 * (stageN ζ K).E.length, h d + h (d ^^^ 1) =
        if (∃ t < θ.1, p t = d / 2) ∨ (∃ t < θ.2, q t = d / 2) then 1 else 0) ∧
      (∀ D D' : Fin (2 * (stageN ζ K).E.length), D.1 ∉ (stageN ζ K).outerCycle →
        (phiOf (good_stageN ζ K)).SameCycle D D' → h D.1 = h D'.1) ∧
      (∀ D D' : Fin (2 * (stageN ζ K).E.length), D.1 ∈ (stageN ζ K).outerCycle →
        D'.1 ∈ (stageN ζ K).outerCycle →
        h D.1 + (if D.1 ∈ B then 1 else 0) = h D'.1 + (if D'.1 ∈ B then 1 else 0)) ∧
      (∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
        ∀ d, faceIdOfDart (stageN ζ K) d = some f → h d = 1) ∧
      ∀ j ≤ m, h (2 * p (θ.1 + j)) = 0 ∧ h (2 * p (θ.1 + j) + 1) = 0 := by
  have hseed : ∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
      ∃ s₁ f₁ s₂ f₂, faceSideHalf ζ (p s₁) true = some f₁ ∧
        ReflTransGen (fun x y => FaceAdjHalf ζ (Set.range p) x y ∨ FaceAdjHalf ζ (Set.range p) y x) f₁ f ∧
        faceSideHalf ζ (q s₂) false = some f₂ ∧
        ReflTransGen (fun x y => FaceAdjHalf ζ (Set.range q) x y ∨ FaceAdjHalf ζ (Set.range q) y x) f₂ f := by
    rintro f ⟨⟨e₁, ⟨s₁, rfl⟩, f₁, hf₁, hr₁⟩, ⟨e₂, ⟨s₂, rfl⟩, f₂, hf₂, hr₂⟩⟩
    exact ⟨s₁, f₁, s₂, f₂, hf₁, hr₁, hf₂, hr₂⟩
  choose! S1 F1 S2 F2 hsd using hseed
  have hev := (Filter.eventually_all_finite hfin).2 (fun f hf =>
    (chain_color (hsd f hf).2.1).and ((chain_color (hsd f hf).2.2.2).and
      ((sliceFaceSide_eventually (hsd f hf).1).and (sliceFaceSide_eventually (hsd f hf).2.2.1))))
  filter_upwards [geod_stage_data hR hx hp (max (hfin.toFinset.sup S1) (θ.1 + m)),
    geod_stage_data hR hx' hq (max (hfin.toFinset.sup S2) (θ.2 + m)), hev] with K hKp hKq hevK
  intro Pre B Post hO hwB hneB hvtB
  have hs := good_stageN ζ K
  obtain ⟨np, vp, hmp, hnp, hvp, hvp0, hstp, hinjp, -⟩ := hKp
  obtain ⟨nq, vq, hmq, hnq, hvq, hvq0, hstq, hinjq, dy, hdy, hvy⟩ := hKq
  have hltp : ∀ i < np, p i < (stageN ζ K).E.length := fun i hi => (hstp i hi).1
  have hltq : ∀ i < nq, q i < (stageN ζ K).E.length := fun i hi => (hstq i hi).1
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hpq : ∀ j, p (θ.1 + j) = q (θ.2 + j) := fun j => by
    have := hθ j; rwa [Nat.add_comm j, Nat.add_comm j] at this
  -- the two exits are at the same edge of the common tail
  have hJ : np - θ.1 = nq - θ.2 := by
    have h1 : θ.1 < np := by have := le_max_right (hfin.toFinset.sup S1) (θ.1 + m); omega
    have h1' : θ.2 < nq := by have := le_max_right (hfin.toFinset.sup S2) (θ.2 + m); omega
    have a : ¬ (θ.2 + (np - θ.1) < nq) := fun hh => by
      have := hltq _ hh
      rw [← hpq, show θ.1 + (np - θ.1) = np by omega] at this; omega
    have b : ¬ (θ.1 + (nq - θ.2) < np) := fun hh => by
      have := hltp _ hh
      rw [hpq, show θ.2 + (nq - θ.2) = nq by omega] at this; omega
    omega
  have hθp : θ.1 < np := by have := le_max_right (hfin.toFinset.sup S1) (θ.1 + m); omega
  have hθq : θ.2 < nq := by have := le_max_right (hfin.toFinset.sup S2) (θ.2 + m); omega
  -- the common exit vertex
  have hy : vp np = vq nq := by
    have e1 : p np = q nq := by
      have := hpq (np - θ.1)
      rwa [show θ.1 + (np - θ.1) = np by omega, show θ.2 + (np - θ.1) = nq by omega] at this
    have := hvp np
    rw [e1, hvq nq] at this
    exact (Option.some.inj this).symm
  have hdyB : dy ∉ B := by
    intro hmem
    rcases hvtB dy hmem with h1 | h1
    · rw [hvy, ← hvq0] at h1
      have := hinjq _ _ h1; omega
    · apply h1
      obtain ⟨k', hk'⟩ := (hq.2.1 nq).1
      have := edgeEnd_lamId ζ k' false
      rw [hk', hvq nq] at this
      rw [hvy]
      exact ⟨k', (Option.some.inj this).symm⟩
  obtain ⟨c, hc⟩ := hs.closed _ (outerCycle_mem_cycles _)
  have hnd := outerCycle_nodup hs
  -- the two arcs
  have harcs : ∃ (L1p Ap L2p : List ℕ) (ap bp : ℕ) (L1q Aq L2q : List ℕ) (aq bq : ℕ),
      (stageN ζ K).outerCycle = L1p ++ Ap ++ L2p ∧ Walk (stageN ζ K) ap Ap bp ∧
      ((ap = vp 0 ∧ bp = vp np) ∨ (ap = vp np ∧ bp = vp 0)) ∧
      (stageN ζ K).outerCycle = L1q ++ Aq ++ L2q ∧ Walk (stageN ζ K) aq Aq bq ∧
      ((aq = vq 0 ∧ bq = vq nq) ∨ (aq = vq nq ∧ bq = vq 0)) ∧
      ∀ d, ((if d ∈ Ap then 1 else 0 : ZMod 2) + (if d ∈ Aq then 1 else 0)) = if d ∈ B then 1 else 0 := by
    have hdyO : dy ∈ Pre ++ B ++ Post := hO ▸ hdy
    rw [hO] at hc hnd
    rcases List.mem_append.mp hdyO with hPB | hPost
    · rcases List.mem_append.mp hPB with hPre | hB
      · obtain ⟨P1, P2, hP⟩ := List.append_of_mem hPre
        have hre : Pre ++ B ++ Post = P1 ++ ((dy :: P2) ++ (B ++ Post)) := by rw [hP]; simp
        rw [hre] at hc hnd
        obtain ⟨u, -, h1⟩ := Walk.append_iff.mp hc
        obtain ⟨w1, hA, h2⟩ := Walk.append_iff.mp h1
        obtain ⟨w2, hB', -⟩ := Walk.append_iff.mp h2
        obtain ⟨e1, e2⟩ := walk_ends_unique hwB hB' hneB; subst e1; subst e2
        have hu : u = vq nq := by rw [← hA.vt_head, hvy]
        subst hu
        have hdis : ∀ d, d ∈ dy :: P2 → d ∉ B := by
          intro d hd hdB
          have h3 := (List.nodup_append.mp hnd).2.1
          have h4 := (List.nodup_append.mp h3).2.2
          exact h4 d hd d (List.mem_append_left _ hdB) rfl
        refine ⟨P1, dy :: P2 ++ B, Post, vq nq, x, P1, dy :: P2, B ++ Post, vq nq, x',
          by rw [hO, hP]; simp, hA.append hwB, Or.inr ⟨hy.symm, hvp0.symm⟩,
          by rw [hO, hP]; simp, hA, Or.inr ⟨rfl, hvq0.symm⟩, fun d => ?_⟩
        by_cases hd : d ∈ dy :: P2
        · have hdB := hdis d hd
          rw [ite_eq_left (List.mem_append_left _ hd), ite_eq_left hd, ite_eq_right hdB]
          decide
        · by_cases hdB : d ∈ B
          · rw [ite_eq_left (List.mem_append_right _ hdB), ite_eq_right hd, ite_eq_left hdB, add_zero]
          · rw [ite_eq_right (fun hh => (List.mem_append.mp hh).elim hd hdB), ite_eq_right hd,
              ite_eq_right hdB, add_zero]
      · exact absurd hB hdyB
    · obtain ⟨Q1, Q2, hQ⟩ := List.append_of_mem hPost
      have hre : Pre ++ B ++ Post = Pre ++ (B ++ (Q1 ++ dy :: Q2)) := by rw [hQ]; simp
      rw [hre] at hc hnd
      obtain ⟨w1, -, h1⟩ := Walk.append_iff.mp hc
      obtain ⟨w2, hB', h2⟩ := Walk.append_iff.mp h1
      obtain ⟨u, hQ1, h3⟩ := Walk.append_iff.mp h2
      obtain ⟨e1, e2⟩ := walk_ends_unique hwB hB' hneB; subst e1; subst e2
      have hu : u = vq nq := by rw [← h3.vt_head, hvy]
      subst hu
      have hdis : ∀ d, d ∈ B → d ∉ Q1 := by
        intro d hdB hd
        have h4 := (List.nodup_append.mp hnd).2.1
        have h5 := (List.nodup_append.mp h4).2.2
        exact h5 d hdB d (List.mem_append_left _ hd) rfl
      refine ⟨Pre ++ B, Q1, dy :: Q2, x, vq nq, Pre, B ++ Q1, dy :: Q2, x', vq nq,
        by rw [hO, hQ]; simp, hQ1, Or.inl ⟨hvp0.symm, hy.symm⟩,
        by rw [hO, hQ]; simp, hwB.append hQ1, Or.inl ⟨hvq0.symm, rfl⟩, fun d => ?_⟩
      by_cases hdB : d ∈ B
      · have hd := hdis d hdB
        rw [ite_eq_right hd, ite_eq_left (List.mem_append_left _ hdB), ite_eq_left hdB, zero_add]
      · by_cases hd : d ∈ Q1
        · rw [ite_eq_left hd, ite_eq_left (List.mem_append_right _ hd), ite_eq_right hdB]
          decide
        · rw [ite_eq_right hd, ite_eq_right (fun hh => (List.mem_append.mp hh).elim hdB hd),
            ite_eq_right hdB, add_zero]
  obtain ⟨L1p, Ap, L2p, ap, bp, L1q, Aq, L2q, aq, bq, hOp, hwp, habp, hOq, hwq, habq, hmemAB'⟩ := harcs
  have hmemAB : ∀ d, d ∈ (stageN ζ K).outerCycle →
      ((if d ∈ Ap then 1 else 0 : ZMod 2) + (if d ∈ Aq then 1 else 0)) = if d ∈ B then 1 else 0 :=
    fun d _ => hmemAB' d
  obtain ⟨gp, hP1p, hArcp, hP2p, hP3p⟩ := stage_path_coloring_of_arc hs p vp np hstp
    (fun i _ j _ hij => hinjp i j hij) hOp hwp habp
  obtain ⟨gq, hP1q, hArcq, hP2q, hP3q⟩ := stage_path_coloring_of_arc hs q vq nq hstq
    (fun i _ j _ hij => hinjq i j hij) hOq hwq habq
  have hcolp : ∀ i < np, gp (2 * p i) = gp (2 * p 0) ∧ gp (2 * p i + 1) = gp (2 * p 0) + 1 := by
    have hleft : ∀ i < np, gp (2 * p i) = gp (2 * p 0) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [hP3p i hi, ih (by omega)]
    intro i hi
    refine ⟨hleft i hi, ?_⟩
    have h1 := hP1p (2 * p i) (by have := hltp i hi; omega)
    rw [xor1_even, show 2 * p i / 2 = p i by omega,
      ite_eq_left (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩), hleft i hi] at h1
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h1 - (gp (2 * p 0)) * h2
  have hcolq : ∀ i < nq, gq (2 * q i) = gq (2 * q 0) ∧ gq (2 * q i + 1) = gq (2 * q 0) + 1 := by
    have hleft : ∀ i < nq, gq (2 * q i) = gq (2 * q 0) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [hP3q i hi, ih (by omega)]
    intro i hi
    refine ⟨hleft i hi, ?_⟩
    have h1 := hP1q (2 * q i) (by have := hltq i hi; omega)
    rw [xor1_even, show 2 * q i / 2 = q i by omega,
      ite_eq_left (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩), hleft i hi] at h1
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h1 - (gq (2 * q 0)) * h2
  have colP : StageCol (stageN ζ K) (good_stageN ζ K) (Set.range p) gp := by
    refine ⟨fun d hd hdP => ?_, hP2p⟩
    have h1 := hP1p d hd
    rw [ite_eq_right (fun hh => hdP (by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hh; exact ⟨j, hj⟩))] at h1
    exact (rcm_two_add_eq h1).symm
  have colQ : StageCol (stageN ζ K) (good_stageN ζ K) (Set.range q) gq := by
    refine ⟨fun d hd hdP => ?_, hP2q⟩
    have h1 := hP1q d hd
    rw [ite_eq_right (fun hh => hdP (by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hh; exact ⟨j, hj⟩))] at h1
    exact (rcm_two_add_eq h1).symm
  refine ⟨fun d => gp d + gq d + gp (2 * p 0) + gq (2 * q 0), fun d hd => ?_, fun D D' hD hDD => ?_,
    fun D D' hD hD' => ?_, fun f hf d hd => ?_, fun j hj => ?_⟩
  · have e1 := hP1p d hd
    have e2 := hP1q d hd
    have hmemp : d / 2 ∈ (Finset.range np).image p ↔
        (∃ t < θ.1, p t = d / 2) ∨ (∃ j < np - θ.1, p (θ.1 + j) = d / 2) := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_or_ge i θ.1 with h | h
        · exact Or.inl ⟨i, h, he⟩
        · exact Or.inr ⟨i - θ.1, by omega, by rw [show θ.1 + (i - θ.1) = i by omega]; exact he⟩
      · rintro (⟨t, ht, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨t, by omega, he⟩
        · exact ⟨θ.1 + j, by omega, he⟩
    have hmemq : d / 2 ∈ (Finset.range nq).image q ↔
        (∃ t < θ.2, q t = d / 2) ∨ (∃ j < np - θ.1, p (θ.1 + j) = d / 2) := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩
        rcases Nat.lt_or_ge i θ.2 with h | h
        · exact Or.inl ⟨i, h, he⟩
        · exact Or.inr ⟨i - θ.2, by omega, by
            rw [hpq, show θ.2 + (i - θ.2) = i by omega]; exact he⟩
      · rintro (⟨t, ht, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨t, by omega, he⟩
        · exact ⟨θ.2 + j, by omega, by rw [← hpq]; exact he⟩
    have key := zmod2_ind_cancel (A1 := ∃ t < θ.1, p t = d / 2) (A2 := ∃ t < θ.2, q t = d / 2)
      (T := ∃ j < np - θ.1, p (θ.1 + j) = d / 2)
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨j, -, he'⟩⟩
        have := isInfGeodesic_injective hp (he.trans he'.symm); omega)
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨j, -, he'⟩⟩
        exact hd2 _ t ht (he'.trans he.symm))
      (by
        rintro ⟨⟨t, ht, he⟩, ⟨t', ht', he'⟩⟩
        exact hd1 t t' ht (he.trans he'.symm))
    rw [if_congr hmemp rfl rfl] at e1
    rw [if_congr hmemq rfl rfl] at e2
    rw [← key]
    linear_combination e1 + e2 + (gp (2 * p 0) + gq (2 * q 0)) * h2
  · simp only [hP2p D D' hD hDD, hP2q D D' hD hDD]
  · have sc := phiOf_sameCycle_of_mem_outer hs hD hD'
    have e1 := hArcp D D' sc
    have e2 := hArcq D D' sc
    have m1 := hmemAB D.1 hD
    have m2 := hmemAB D'.1 hD'
    change gp D.1 + gq D.1 + gp (2 * p 0) + gq (2 * q 0) + (if D.1 ∈ B then 1 else 0) =
      gp D'.1 + gq D'.1 + gp (2 * p 0) + gq (2 * q 0) + (if D'.1 ∈ B then 1 else 0)
    linear_combination e1 + e2 - m1 + m2
  · obtain ⟨hc₁, hc₂, hs₁, hs₂⟩ := hevK f hf
    simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at hs₁ hs₂
    have e1 := hc₁ gp colP _ d hs₁ hd
    have e2 := hc₂ gq colQ _ d hs₂ hd
    have b1 : S1 f ≤ hfin.toFinset.sup S1 := Finset.le_sup (f := S1) (hfin.mem_toFinset.mpr hf)
    have b2 : S2 f ≤ hfin.toFinset.sup S2 := Finset.le_sup (f := S2) (hfin.mem_toFinset.mpr hf)
    change gp d + gq d + gp (2 * p 0) + gq (2 * q 0) = 1
    rw [← e1, ← e2,
      (hcolp (S1 f) (by have := le_max_left (hfin.toFinset.sup S1) (θ.1 + m); omega)).2,
      (hcolq (S2 f) (by have := le_max_left (hfin.toFinset.sup S2) (θ.2 + m); omega)).1]
    linear_combination (gp (2 * p 0) + gq (2 * q 0)) * h2
  · have a1 := hcolp (θ.1 + j) (by have := le_max_right (hfin.toFinset.sup S1) (θ.1 + m); omega)
    have a2 := hcolq (θ.2 + j) (by have := le_max_right (hfin.toFinset.sup S2) (θ.2 + m); omega)
    rw [← hpq] at a2
    constructor
    · change gp (2 * p (θ.1 + j)) + gq (2 * p (θ.1 + j)) + gp (2 * p 0) + gq (2 * q 0) = 0
      rw [a1.1, a2.1]
      linear_combination (gp (2 * p 0) + gq (2 * q 0)) * h2
    · change gp (2 * p (θ.1 + j) + 1) + gq (2 * p (θ.1 + j) + 1) + gp (2 * p 0) + gq (2 * q 0) = 0
      rw [a1.2, a2.2]
      linear_combination (gp (2 * p 0) + gq (2 * q 0) + 1) * h2


end BipolarBusemann.Internal.Section4

end
