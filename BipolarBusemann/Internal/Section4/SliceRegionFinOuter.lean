module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionFinBdy

/-!
# Slice structure (packet SS), finiteness, part 3: the separating colouring on the outer cycle

* `geod_stage_data`: the prefix of an infinite geodesic from `x_k` inside a late stage (exit index, vertices, the
  exit vertex on the outer cycle).
* `slice_stage_outer`: `slice_stage_separation` with the values on the outer cycle.  For every arc `B` of the
  outer cycle from `x_k` to `x_{k-1}` whose darts start at `x_k` or at vertices without outgoing edge, the two
  geodesic colourings can be taken with arcs that differ exactly by `B` (both end at the same dart of the common
  exit vertex), so the sum `h` satisfies: `h + [· ∈ B]` is constant on the outer cycle.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

theorem walk_ends_unique {s : KState} {a b a' b' : ℕ} {l : List ℕ} (h : Walk s a l b) (h' : Walk s a' l b')
    (hl : l ≠ []) : a = a' ∧ b = b' := by
  refine ⟨?_, by rw [← h.end_last hl, ← h'.end_last hl]⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => rw [← h.vt_head, ← h'.vt_head]

/-- **The prefix of a geodesic inside a late stage.** -/
theorem geod_stage_data {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {x : ℕ}
    {q : ℕ → ℕ} (hx : xk ζ k = some x) (hq : IsInfGeodesic X ζ x q) (m : ℕ) :
    ∀ᶠ K in atTop, ∃ (n : ℕ) (v : ℕ → ℕ), m < n ∧ (stageN ζ K).E.length ≤ q n ∧
      (∀ i, edgeEnd ζ (q i) false = some (v i)) ∧ v 0 = x ∧
      (∀ i < n, q i < (stageN ζ K).E.length ∧ ((stageN ζ K).edge (q i)).tail = v i ∧
        ((stageN ζ K).edge (q i)).head = v (i + 1)) ∧
      (∀ i j, v i = v j → i = j) ∧
      ∃ dy ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt dy = v n := by
  classical
  obtain ⟨K₁, hK₁⟩ := sliceGeod_stage_prefix hq m
  filter_upwards [xk_outer_eventually hR hx, eventually_ge_atTop K₁] with K hxo hK
  have hs := good_stageN ζ K
  have hpre : ∀ i ≤ m, q i < (stageN ζ K).E.length := fun i hi =>
    lt_of_lt_of_le (hK₁ i hi) (stageN_E_mono ζ hK)
  -- the exit index
  have hex : ∃ n, (stageN ζ K).E.length ≤ q n := by
    by_contra hno
    push Not at hno
    have hinf := Set.infinite_range_of_injective (isInfGeodesic_injective hq)
    exact hinf ((Set.finite_lt_nat (stageN ζ K).E.length).subset (by rintro e ⟨i, rfl⟩; exact hno i))
  have hn : (stageN ζ K).E.length ≤ q (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, q i < (stageN ζ K).E.length := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmn : m < Nat.find hex := by
    by_contra hh
    have := hpre (Nat.find hex) (by omega); omega
  -- the vertices
  have hvex : ∀ i, ∃ u, edgeEnd ζ (q i) false = some u := fun i => by
    obtain ⟨u, -, hu, -, -⟩ := hq.2.2 i i le_rfl; exact ⟨u, hu⟩
  choose v hv using hvex
  have hstage : ∀ i < Nat.find hex, q i < (stageN ζ K).E.length ∧
      ((stageN ζ K).edge (q i)).tail = v i ∧ ((stageN ζ K).edge (q i)).head = v (i + 1) := by
    intro i hi
    refine ⟨hlt i hi, ?_, ?_⟩
    · exact Option.some.inj ((edgeEnd_tail_eq ζ (hlt i hi)).symm.trans (hv i))
    · exact Option.some.inj ((edgeEnd_head_eq ζ (hlt i hi)).symm.trans (((hq.2.1 i).2).trans (hv (i + 1))))
  have hinj : ∀ i ≤ Nat.find hex, ∀ j ≤ Nat.find hex, v i = v j → i = j := by
    intro i _ j _ hij
    exact isInfGeodesic_tail_injective hq (by rw [hv i, hv j, hij])
  have hv0 : v 0 = x := Option.some.inj ((hv 0).symm.trans hq.1)
  have hy : ∃ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = v (Nat.find hex) := by
    refine outer_of_new_edge (hv _) hn ?_
    obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 := hstage n' (by omega)
    rw [hn', ← h1.2.2]
    exact (hs.inv.wf.edge_lt h1.1).2
  exact ⟨Nat.find hex, v, hmn, hn, hv, hv0, hstage,
    fun i j hij => isInfGeodesic_tail_injective hq (by rw [hv i, hv j, hij]), hy⟩

open Classical in
/-- **The separating colouring of a late stage, with its values on the outer cycle.** -/
theorem slice_stage_outer {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) {f : ℕ}
    (hf : f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (m : ℕ) :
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
      (∀ d, faceIdOfDart (stageN ζ K) d = some f → h d = 1) ∧
      ∀ j ≤ m, h (2 * p (θ.1 + j)) = 0 ∧ h (2 * p (θ.1 + j) + 1) = 0 := by
  obtain ⟨⟨e₁, ⟨s₁, rfl⟩, f₁, hf₁, hr₁⟩, ⟨e₂, ⟨s₂, rfl⟩, f₂, hf₂, hr₂⟩⟩ := hf
  filter_upwards [geod_stage_data hR hx hp (max s₁ (θ.1 + m)),
    geod_stage_data hR hx' hq (max s₂ (θ.2 + m)), chain_color hr₁, chain_color hr₂,
    sliceFaceSide_eventually hf₁, sliceFaceSide_eventually hf₂] with K hKp hKq hc₁ hc₂ hs₁ hs₂
  intro Pre B Post hO hwB hneB hvtB
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at hs₁ hs₂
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
    have h1 : θ.1 < np := by have := le_max_right s₁ (θ.1 + m); omega
    have h1' : θ.2 < nq := by have := le_max_right s₂ (θ.2 + m); omega
    have a : ¬ (θ.2 + (np - θ.1) < nq) := fun hh => by
      have := hltq _ hh
      rw [← hpq, show θ.1 + (np - θ.1) = np by omega] at this; omega
    have b : ¬ (θ.1 + (nq - θ.2) < np) := fun hh => by
      have := hltp _ hh
      rw [hpq, show θ.2 + (nq - θ.2) = nq by omega] at this; omega
    omega
  have hθp : θ.1 < np := by have := le_max_right s₁ (θ.1 + m); omega
  have hθq : θ.2 < nq := by have := le_max_right s₂ (θ.2 + m); omega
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
    fun D D' hD hD' => ?_, fun d hd => ?_, fun j hj => ?_⟩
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
  · have e1 := hc₁ gp colP _ d hs₁ hd
    have e2 := hc₂ gq colQ _ d hs₂ hd
    change gp d + gq d + gp (2 * p 0) + gq (2 * q 0) = 1
    rw [← e1, ← e2, (hcolp s₁ (by have := le_max_left s₁ (θ.1 + m); omega)).2,
      (hcolq s₂ (by have := le_max_left s₂ (θ.2 + m); omega)).1]
    linear_combination (gp (2 * p 0) + gq (2 * q 0)) * h2
  · have a1 := hcolp (θ.1 + j) (by have := le_max_right s₁ (θ.1 + m); omega)
    have a2 := hcolq (θ.2 + j) (by have := le_max_right s₂ (θ.2 + m); omega)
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
