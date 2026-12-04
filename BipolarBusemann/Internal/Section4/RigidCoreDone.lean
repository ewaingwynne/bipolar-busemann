module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Pref
public import BipolarBusemann.Internal.Section4.RigidCoreFinal

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 8: the geodesic core and `slices_determined`

* `arc_claim_side`: the outer arcs of a slice on a side correspond (`arcR_claim`, `arcL_claim`);
* `geod_transport`: **the q-most geodesic from a boundary vertex of a side is transported by every
  `RestrPartIso` of the side**, up to the index at which it has merged with `P_m` (reusable form);
* `segGeodCoreOn_good5`: the geodesic core on `SliceGood5`;
* `slices_determined`: **the slices are determined by the sides** (uniform form, chain47-interface §4).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- The outer arcs of a slice on a side correspond under the partial isomorphisms of the side. -/
theorem arc_claim_side {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (hg : SliceGood3 left X ζ)
    (hg' : SliceGood3 left X ζ') (ha : ArcFacts left X ζ) (ha' : ArcFacts left X ζ') (side : Bool)
    {m m' k k' : ℤ} {pm pm' p q p' q' : ℕ → ℕ} {θ θ' : ℕ × ℕ}
    (hkk : if side then ∃ d : ℕ, k = m - d ∧ k' = m' - d
      else ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
    (hpm : qGeod left X ζ m = some pm) (hpm' : qGeod left X ζ' m' = some pm')
    (hp : qGeod left X ζ (k - 1) = some p) (hq : qGeod left X ζ k = some q)
    (hθ : coalescence? p q = some θ) (hp' : qGeod left X ζ' (k' - 1) = some p')
    (hq' : qGeod left X ζ' k' = some q') (hθ' : coalescence? p' q' = some θ') :
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
        (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
      ∀ (x1 x1' x2 x2' : ℕ) (B B' : List ℕ) (hc hc' : ℕ → ZMod 2),
        SliceLate X ζ p q θ x1 x1' K B hc → SliceLate X ζ' p' q' θ' x2 x2' K' B' hc' →
        B' = B.map f := by
  cases side
  · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m + 1 + d ∧ k' = m' + 1 + d)
    exact arcR_claim hg hg' ha ha' hpm hpm' d k k' hd hd' p q θ p' q' θ' hp hq hθ hp' hq' hθ'
  · obtain ⟨d, hd, hd'⟩ := (by simpa using hkk : ∃ d : ℕ, k = m - d ∧ k' = m' - d)
    exact arcL_claim hg hg' ha ha' hpm hpm' d k k' hd hd' p q θ p' q' θ' hp hq hθ hp' hq' hθ'

/-- **The geodesic transport.**  For `P = P_j`, `P' = P'_{j'}` at corresponding positions on a side of `P_m`,
`P'_{m'}` (either `j = m`, or the slices `j`, `j + 1` are on the side), merging with `P_m`, `P'_{m'}` by
`P (t + a) = pm (t + b)`, `P' (t + a') = pm' (t + b')`, and `N > b, b'`: every partial isomorphism of the side
of large radius, between late stages, maps `2 * P s` to `2 * P' s` for `s < a + (N - b) = a' + (N - b')`. -/
theorem geod_transport {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step} (hg : SliceGood5 left X ζ)
    (hg' : SliceGood5 left X ζ') (side : Bool) {m m' j j' : ℤ} {pm pm' P P' : ℕ → ℕ}
    (hpm : qGeod left X ζ m = some pm) (hpm' : qGeod left X ζ' m' = some pm')
    (hP : qGeod left X ζ j = some P) (hP' : qGeod left X ζ' j' = some P')
    (hjj : (j = m ∧ j' = m') ∨
      ((if side then ∃ d : ℕ, j = m - d ∧ j' = m' - d
        else ∃ d : ℕ, j = m + 1 + d ∧ j' = m' + 1 + d) ∧
       (if side then ∃ d : ℕ, j + 1 = m - d ∧ j' + 1 = m' - d
        else ∃ d : ℕ, j + 1 = m + 1 + d ∧ j' + 1 = m' + 1 + d)))
    {a b a' b' N : ℕ} (hab : ∀ t, P (t + a) = pm (t + b)) (hab' : ∀ t, P' (t + a') = pm' (t + b'))
    (hN : b < N) (hN' : b' < N) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ᶠ K in atTop, ∀ᶠ K' in atTop, ∀ f : ℕ → ℕ,
      RestrPartIso R (stageN ζ K) (stageN ζ' K') (SideEdgesHalf ζ (Set.range pm) side) ∅
        (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm 0) (2 * pm' 0) f →
      a + (N - b) = a' + (N - b') ∧
      ∀ s < a + (N - b), SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅
        (2 * pm 0) R (2 * P s) ∧ f (2 * P s) = 2 * P' s := by
  have hg3 := hg.1.1
  have hg3' := hg'.1.1
  have hgS := hg.1.1.1.1
  have hgS' := hg'.1.1.1.1
  obtain ⟨x, hx, hQ⟩ := qGeod_isQMost hP
  obtain ⟨x', hx', hQ'⟩ := qGeod_isQMost hP'
  have GF := hg.2.2.2 j P x hP hx
  have GF' := hg'.2.2.2 j' P' x' hP' hx'
  rcases hjj with ⟨rfl, rfl⟩ | ⟨hk1, hk2⟩
  · -- `P = P_m`
    obtain rfl : P = pm := Option.some.inj (hP.symm.trans hpm)
    obtain rfl : P' = pm' := Option.some.inj (hP'.symm.trans hpm')
    have hab0 : a = b := by
      have := isInfGeodesic_injective GF.1 (hab 0); omega
    have hab0' : a' = b' := by
      have := isInfGeodesic_injective GF'.1 (hab' 0); omega
    refine ⟨N + 1, fun R hR => ?_⟩
    filter_upwards [pm_prefix_transport hg.2.1 hg'.2.1 side hpm hpm' N] with K hK
    filter_upwards [hK] with K' hK' f hf
    refine ⟨by omega, fun s hs' => ?_⟩
    obtain ⟨h1, h2⟩ := hK' R f hR hf s (by omega)
    exact ⟨sideReachId_mono h1 (by omega), h2⟩
  · obtain ⟨hmk1, hmk1'⟩ := side_index_le hk1
    obtain ⟨hmk2, hmk2'⟩ := side_index_le hk2
    -- the slices `j` and `j + 1`
    obtain ⟨p1, q1, θ1, hp1, hq1, hθ1, -⟩ := sliceG_unfold hgS j
    obtain ⟨p1', q1', θ1', hp1', hq1', hθ1', -⟩ := sliceG_unfold hgS' j'
    obtain rfl : q1 = P := Option.some.inj (hq1.symm.trans hP)
    obtain rfl : q1' = P' := Option.some.inj (hq1'.symm.trans hP')
    obtain ⟨p2, q2, θ2, hp2, hq2, hθ2, -⟩ := sliceG_unfold hgS (j + 1)
    obtain ⟨p2', q2', θ2', hp2', hq2', hθ2', -⟩ := sliceG_unfold hgS' (j' + 1)
    have hPj : qGeod left X ζ (j + 1 - 1) = some q1 := by
      rw [show j + 1 - 1 = j by ring]; exact hP
    have hPj' : qGeod left X ζ' (j' + 1 - 1) = some q1' := by
      rw [show j' + 1 - 1 = j' by ring]; exact hP'
    obtain rfl : p2 = q1 := Option.some.inj (hp2.symm.trans hPj)
    obtain rfl : p2' = q1' := Option.some.inj (hp2'.symm.trans hPj')
    obtain ⟨Ra, hRa⟩ := arc_claim_side hg3 hg3' hg.1.2 hg'.1.2 side hk1 hpm hpm' hp1 hq1 hθ1 hp1' hq1'
      hθ1'
    obtain ⟨Rb, hRb⟩ := arc_claim_side hg3 hg3' hg.1.2 hg'.1.2 side hk2 hpm hpm' hp2 hq2 hθ2 hp2' hq2'
      hθ2'
    obtain ⟨r1, hr1⟩ := arc_reach hg3 hpm hp1 hq1 hθ1 hmk1
    obtain ⟨r2, hr2⟩ := arc_reach hg3 hpm hp2 hq2 hθ2 hmk2
    obtain ⟨y1, y1', hfr1⟩ := hg3.2 j p1 p2 θ1 hp1 hq1 hθ1
    obtain ⟨y2, y2', hfr2⟩ := hg3.2 (j + 1) p2 q2 θ2 hp2 hq2 hθ2
    obtain ⟨z1, z1', hfr1'⟩ := hg3'.2 j' p1' p2' θ1' hp1' hq1' hθ1'
    obtain ⟨z2, z2', hfr2'⟩ := hg3'.2 (j' + 1) p2' q2' θ2' hp2' hq2' hθ2'
    -- the geodesics lie in the side
    have hD : ∀ s, p2 s ∈ SideEdgesHalf ζ (Set.range pm) side := by
      intro s
      cases side
      · exact hgS.2.2.2.2.1 m j pm p2 hpm hP
          (by simp only [Bool.false_eq_true, ite_false] at hmk1; omega) ⟨s, rfl⟩
      · exact hgS.2.2.2.2.2 m j pm p2 hpm hP (by simpa using hmk1) ⟨s, rfl⟩
    have hD' : ∀ s, p2' s ∈ SideEdgesHalf ζ' (Set.range pm') side := by
      intro s
      cases side
      · exact hgS'.2.2.2.2.1 m' j' pm' p2' hpm' hP'
          (by simp only [Bool.false_eq_true, ite_false] at hmk1'; omega) ⟨s, rfl⟩
      · exact hgS'.2.2.2.2.2 m' j' pm' p2' hpm' hP' (by simpa using hmk1') ⟨s, rfl⟩
    have hPi : p2 (a + (N - b)) = pm N := by
      have := hab (N - b)
      rwa [show N - b + a = a + (N - b) by omega, show N - b + b = N by omega] at this
    have hPi' : p2' (a' + (N - b')) = pm' N := by
      have := hab' (N - b')
      rwa [show N - b' + a' = a' + (N - b') by omega, show N - b' + b' = N by omega] at this
    have hall := (Filter.eventually_all_finite (Set.finite_Iic (a + (N - b)))).2 (fun t _ => GF.2 t)
    have hall' := (Filter.eventually_all_finite (Set.finite_Iic (a' + (N - b')))).2
      (fun t _ => GF'.2 t)
    refine ⟨max (max Ra Rb) (max (max (r1 + 1) (r2 + 1)) (N + (a + (N - b)) + (a' + (N - b')) + 2)),
      fun R hR => ?_⟩
    filter_upwards [pm_prefix_transport hg.2.1 hg'.2.1 side hpm hpm' N, hRa R (by omega),
      hRb R (by omega), hr1, hr2, hfr1, hfr2, hall] with K hpmK haK hbK hr1K hr2K hfr1K hfr2K hallK
    filter_upwards [hpmK, haK, hbK, hfr1', hfr2', hall'] with K' hpmK' haK' hbK' hfr1K' hfr2K' hallK'
      f hf
    obtain ⟨g, hgi, hgf, hfg⟩ := restrPartIso_symm hf
    have hs := restrSpec_of_restrPartIso hf
    have hpmf := hpmK' R f (by omega) hf
    obtain ⟨B1, hc1, L1, -⟩ := hfr1K
    obtain ⟨B1', hc1', L1', -⟩ := hfr1K'
    obtain ⟨B2, hc2, L2, -⟩ := hfr2K
    obtain ⟨B2', hc2', L2', -⟩ := hfr2K'
    have e1 : B1' = B1.map f := haK' f hf _ _ _ _ B1 B1' hc1 hc1' L1 L1'
    have e2 : B2' = B2.map f := hbK' f hf _ _ _ _ B2 B2' hc2 hc2' L2 L2'
    subst e1 e2
    -- the start vertices
    have ey1 : y1' = x := Option.some.inj (L1.hq.1.symm.trans hQ.1.1)
    have ey2 : y2 = x := Option.some.inj (L2.hp.1.symm.trans hQ.1.1)
    have ez1 : z1' = x' := Option.some.inj (L1'.hq.1.symm.trans hQ'.1.1)
    have ez2 : z2 = x' := Option.some.inj (L2'.hp.1.symm.trans hQ'.1.1)
    have hpos1 : 0 < B1.length := List.length_pos_iff.mpr L1.F.ne
    have hne2 : B2 ≠ [] := L2.F.ne
    have hw : B1[0] ∈ (stageN ζ K).outerCycle := L1.F.sub _ (List.getElem_mem _)
    have hwv := (walk_head_vt L1.F.walk hpos1).trans ey1
    have hwR := sideReachId_mono (hr1K _ _ _ _ L1 _ (List.getElem_mem hpos1)).1
      (show r1 + 1 ≤ R by omega)
    have hw' : f B1[0] ∈ (stageN ζ' K').outerCycle :=
      L1'.F.sub _ (List.mem_map_of_mem (List.getElem_mem hpos1))
    have hwv' : (stageN ζ' K').vt (f B1[0]) = x' := by
      have := walk_head_vt L1'.F.walk (by simpa using hpos1)
      rw [List.getElem_map] at this
      exact this.trans ez1
    have hcm : B2.getLast hne2 ∈ B2 := List.getLast_mem _
    have hc : B2.getLast hne2 ∈ (stageN ζ K).outerCycle := L2.F.sub _ hcm
    have hcen := (walk_last_en L2.F.walk hne2).trans ey2
    have hcR := hr2K _ _ _ _ L2 _ hcm
    have hc' : f (B2.getLast hne2) ∈ (stageN ζ' K').outerCycle :=
      L2'.F.sub _ (List.mem_map_of_mem hcm)
    have hcen' : (stageN ζ' K').en (f (B2.getLast hne2)) = x' := by
      have := walk_last_en L2'.F.walk (by simpa using hne2)
      rw [List.getLast_map] at this
      exact this.trans ez2
    have hv0 : SideReachId (stageN ζ K) (SideEdgesHalf ζ (Set.range pm) side) ∅ (2 * pm 0) N
        (2 * p2 (a + (N - b))) := by rw [hPi]; exact (hpmf N le_rfl).1
    have hfv0 : f (2 * p2 (a + (N - b))) = 2 * p2' (a' + (N - b')) := by
      rw [hPi, hPi']; exact (hpmf N le_rfl).2
    have hv0' : SideReachId (stageN ζ' K') (SideEdgesHalf ζ' (Set.range pm') side) ∅ (2 * pm' 0) N
        (2 * p2' (a' + (N - b'))) := by
      rw [← hfv0]
      exact restrPartIso_maps_reach (restrPartIso_mono (R₀ := N) (by omega) hf) hv0
    obtain ⟨h1, h2, h3⟩ := prefix_core hf hgi hgf hfg GF.1 GF'.1 hD hD' (i := a + (N - b))
      (i' := a' + (N - b')) (R0 := N) (by omega) (by omega) (by omega) (by omega)
      (fun s hs' => (hallK s hs').1) (fun s hs' => (hallK s (le_of_lt hs')).2.1)
      (fun s hs' => (hallK' s hs').1) (fun s hs' => (hallK' s (le_of_lt hs')).2.1) hv0 hfv0 hv0'
      (fun t ht => (hallK t (le_of_lt ht)).2.2) (fun t ht => (hallK' t (le_of_lt ht)).2.2)
      hc hcen ⟨sideReachId_mono hcR.1 (by omega), sideReachId_mono hcR.2 (by omega)⟩ hc' hcen'
      hw hwv hwR hw' hwv'
    exact ⟨h1, fun s hs' => ⟨h3 s hs', h2 s hs'⟩⟩

end BipolarBusemann.Internal.Section4

end
