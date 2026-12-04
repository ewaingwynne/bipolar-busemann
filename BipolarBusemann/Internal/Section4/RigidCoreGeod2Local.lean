module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeod2Run
public import BipolarBusemann.Internal.Infinite.LocalOut

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 3: the local rule of the q-most geodesics

`NoSec s A T E`: every rotation chain of the stage from the dart `A` to the dart `E` passes through `T` (the
dart `E` is not strictly inside the sector from `A` to `T`).

* `local_rule_true`: let `P` be the **leftmost** geodesic from `x` (frozen definition) and `π` an infinite
  geodesic from `x` that agrees with `P` on the first `t` edges and differs at the `t`-th.  Then, at a late
  stage, the dart `2 * π t` is not strictly inside the sector on the left of `P` at the tail `u` of `P t`:
  the sector from `2 * P t` to the reverse of `2 * P (t - 1)` (to the forward dart of the outer edge at `x` if
  `t = 0`).
* `local_rule_false`: the mirror statement for the **rightmost** geodesic.

Proof: the faces next to the darts strictly inside the sector are left faces of `P` (`sector_free`); the edge
`π t` lies in the closed region between `P` and the barrier; it is not an edge of `P`; a face between `P` and
the barrier is a right face of `P` (J1 excludes it); and if `π t` is an edge of the barrier, it is the
rightmost outgoing edge at `u`, which is not inside the sector (`rightRun_not_sector`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- Every rotation chain from `A` to `E` passes through `T`. -/
def NoSec (s : KState) (A T E : ℕ) : Prop :=
  ∀ l, 0 < l → s.rotIter? l A = some E → ∃ l', 0 < l' ∧ l' ≤ l ∧ s.rotIter? l' A = some T

theorem betweenFaces_false_subset (ζ : ℕ → Step) (P B : Set ℕ) :
    BetweenFacesHalf ζ P B false ⊆ RightFacesHalf ζ P := by
  rintro f ⟨e, he, -, f₀, hf₀, hr⟩
  have hmono : ∀ a b, (FaceAdjHalf ζ (P ∪ B) a b ∨ FaceAdjHalf ζ (P ∪ B) b a) →
      (FaceAdjHalf ζ P a b ∨ FaceAdjHalf ζ P b a) := by
    intro a b h
    rcases h with ⟨e', he', h1, h2⟩ | ⟨e', he', h1, h2⟩
    · exact Or.inl ⟨e', fun h => he' (Or.inl h), h1, h2⟩
    · exact Or.inr ⟨e', fun h => he' (Or.inl h), h1, h2⟩
  exact ⟨e, he, f₀, by simpa using hf₀, Relation.ReflTransGen.mono hmono _ _ hr⟩

theorem betweenFaces_true_subset (ζ : ℕ → Step) (P B : Set ℕ) :
    BetweenFacesHalf ζ P B true ⊆ LeftFacesHalf ζ P := by
  rintro f ⟨e, he, -, f₀, hf₀, hr⟩
  have hmono : ∀ a b, (FaceAdjHalf ζ (P ∪ B) a b ∨ FaceAdjHalf ζ (P ∪ B) b a) →
      (FaceAdjHalf ζ P a b ∨ FaceAdjHalf ζ P b a) := by
    intro a b h
    rcases h with ⟨e', he', h1, h2⟩ | ⟨e', he', h1, h2⟩
    · exact Or.inl ⟨e', fun h => he' (Or.inl h), h1, h2⟩
    · exact Or.inr ⟨e', fun h => he' (Or.inl h), h1, h2⟩
  exact ⟨e, he, f₀, by simpa using hf₀, Relation.ReflTransGen.mono hmono _ _ hr⟩

theorem rightPath_rightOut {ζ : ℕ → Step} : ∀ (n x e : ℕ), rightPathHalf ζ n x = some e →
    ∃ u, rightOutHalf ζ u = some e := by
  intro n
  induction n with
  | zero => intro x e h; exact ⟨x, h⟩
  | succ n ih =>
    intro x e h
    simp only [rightPathHalf] at h
    obtain ⟨e1, -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    exact ih w e h3

theorem leftPath_leftOut {ζ : ℕ → Step} : ∀ (n x e : ℕ), leftPathHalf ζ n x = some e →
    ∃ u, leftOutHalf ζ u = some e := by
  intro n
  induction n with
  | zero => intro x e h; exact ⟨x, h⟩
  | succ n ih =>
    intro x e h
    simp only [leftPathHalf] at h
    obtain ⟨e1, -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    exact ih w e h3

/-- The rightmost outgoing edge of a stage: its forward dart is the unique rightmost present forward dart. -/
theorem rightOut_stage_spec {s : KState} {u e : ℕ} (h : s.rightOut u = some e) :
    2 * e < 2 * s.E.length ∧ s.vt (2 * e) = u ∧
      ∀ d, d < 2 * s.E.length → s.presentFwd d = true → s.vt d = u → s.isRightOut d = true →
        d = 2 * e := by
  unfold KState.rightOut at h
  split at h
  · rename_i d hd
    have he : d / 2 = e := Option.some.inj h
    have hmem : d ∈ (s.outDarts u).filter s.isRightOut := by rw [hd]; simp
    obtain ⟨hmo, -⟩ := List.mem_filter.mp hmem
    unfold KState.outDarts at hmo
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hmo
    have hlt : d < 2 * s.E.length := List.mem_range.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hpar := ((presentFwd_iff hlt).1 hc.1).1
    have hd2 : d = 2 * e := by omega
    have hv : s.vt d = u := by
      have := dartVtx_eq (s := s) hlt
      rw [hc.2] at this
      exact (Option.some.inj this).symm
    refine ⟨by omega, by rw [← hd2]; exact hv, fun d' hd' hp' hv' hr' => ?_⟩
    have hm' : d' ∈ (s.outDarts u).filter s.isRightOut := by
      refine List.mem_filter.mpr ⟨?_, hr'⟩
      unfold KState.outDarts
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hd', ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hp', by rw [dartVtx_eq hd', hv']⟩
    rw [hd] at hm'
    rw [List.mem_singleton.mp hm', hd2]
  · exact absurd h (by simp)

/-- The leftmost outgoing edge of a stage. -/
theorem leftOut_stage_spec {s : KState} {u e : ℕ} (h : s.leftOut u = some e) :
    2 * e < 2 * s.E.length ∧ s.vt (2 * e) = u ∧
      ∀ d, d < 2 * s.E.length → s.presentFwd d = true → s.vt d = u → s.isLeftOut d = true →
        d = 2 * e := by
  unfold KState.leftOut at h
  split at h
  · rename_i d hd
    have he : d / 2 = e := Option.some.inj h
    have hmem : d ∈ (s.outDarts u).filter s.isLeftOut := by rw [hd]; simp
    obtain ⟨hmo, -⟩ := List.mem_filter.mp hmem
    unfold KState.outDarts at hmo
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hmo
    have hlt : d < 2 * s.E.length := List.mem_range.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hpar := ((presentFwd_iff hlt).1 hc.1).1
    have hd2 : d = 2 * e := by omega
    have hv : s.vt d = u := by
      have := dartVtx_eq (s := s) hlt
      rw [hc.2] at this
      exact (Option.some.inj this).symm
    refine ⟨by omega, by rw [← hd2]; exact hv, fun d' hd' hp' hv' hr' => ?_⟩
    have hm' : d' ∈ (s.outDarts u).filter s.isLeftOut := by
      refine List.mem_filter.mpr ⟨?_, hr'⟩
      unfold KState.outDarts
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hd', ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hp', by rw [dartVtx_eq hd', hv']⟩
    rw [hd] at hm'
    rw [List.mem_singleton.mp hm', hd2]
  · exact absurd h (by simp)

/-- The tail of an edge that is eventually the rightmost outgoing edge at `u` is `u`. -/
theorem rightOutHalf_tail {ζ : ℕ → Step} {u e : ℕ} (h : rightOutHalf ζ u = some e) :
    edgeEnd ζ e false = some u := by
  unfold rightOutHalf at h
  obtain ⟨k, hk⟩ := (evLim_some_ev h).exists
  obtain ⟨hlt, hv, -⟩ := rightOut_stage_spec hk
  rw [edgeEnd_tail_eq ζ (show e < (stageN ζ k).E.length by omega), ← hv, vt_fwd]

theorem leftOutHalf_tail {ζ : ℕ → Step} {u e : ℕ} (h : leftOutHalf ζ u = some e) :
    edgeEnd ζ e false = some u := by
  unfold leftOutHalf at h
  obtain ⟨k, hk⟩ := (evLim_some_ev h).exists
  obtain ⟨hlt, hv, -⟩ := leftOut_stage_spec hk
  rw [edgeEnd_tail_eq ζ (show e < (stageN ζ k).E.length by omega), ← hv, vt_fwd]

/-- The tails of the `t`-th edges of two geodesics from `x` that agree before `t`. -/
theorem tail_eq_of_agree {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {P π : ℕ → ℕ}
    (hP : IsInfGeodesic X ζ x P) (hπ : IsInfGeodesic X ζ x π) {t : ℕ} (hag : ∀ s < t, π s = P s) :
    edgeEnd ζ (π t) false = edgeEnd ζ (P t) false := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hπ.1, hP.1]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [← (hπ.2.1 s).2, ← (hP.2.1 s).2, hag s (by omega)]

/-- **The local rule of the leftmost geodesic.** -/
theorem local_rule_true {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {x : ℕ}
    {P : ℕ → ℕ} (hQ : IsQMostGeodesic true X ζ x P)
    (hJ : RightFacesHalf ζ (Set.range P) ∩ LeftFacesHalf ζ (Set.range P) = ∅) {K t : ℕ}
    (hPt : P t < (stageN ζ K).E.length) (hPm : ((stageN ζ K).edge (P t)).missing = false)
    (hPt1 : 0 < t → P (t - 1) < (stageN ζ K).E.length)
    (hfz : p41Fz (stageN ζ K) ((stageN ζ K).vt (2 * P t)))
    (hro : ∀ e0, rightOutHalf ζ ((stageN ζ K).vt (2 * P t)) = some e0 →
      (stageN ζ K).rightOut ((stageN ζ K).vt (2 * P t)) = some e0)
    {π : ℕ → ℕ} (hπ : IsInfGeodesic X ζ x π) (hag : ∀ s < t, π s = P s) (hne : π t ≠ P t)
    (hπt : π t < (stageN ζ K).E.length) {T : ℕ}
    (hT : (t = 0 ∧ ∃ c ∈ (stageN ζ K).outerCycle, (stageN ζ K).en c = x ∧ T = c ^^^ 1) ∨
      (0 < t ∧ T = 2 * P (t - 1) + 1)) :
    NoSec (stageN ζ K) (2 * P t) T (2 * π t) := by
  have hs := good_stageN ζ K
  have hP := hQ.1
  set u := (stageN ζ K).vt (2 * P t) with hu
  have htailP : edgeEnd ζ (P t) false = some u := by rw [edgeEnd_tail_eq ζ hPt, hu, vt_fwd]
  have hvd : (stageN ζ K).vt (2 * π t) = u := by
    have h1 := tail_eq_of_agree hP hπ hag
    rw [htailP, edgeEnd_tail_eq ζ hπt] at h1
    rw [vt_fwd]; exact Option.some.inj h1
  have hTlt : T < 2 * (stageN ζ K).E.length := by
    rcases hT with ⟨-, c, hc, -, rfl⟩ | ⟨ht, rfl⟩
    · exact xor1_lt (CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hc)
    · have := hPt1 ht; omega
  have hvT : (stageN ζ K).vt T = u := by
    rcases hT with ⟨rfl, c, hc, hcen, rfl⟩ | ⟨ht, rfl⟩
    · rw [vt_xor_one_eq_en, hcen]
      have h1 := htailP
      rw [hP.1] at h1
      exact Option.some.inj h1
    · have h1 := (hP.2.1 (t - 1)).2
      rw [show t - 1 + 1 = t by omega, htailP, edgeEnd_head_eq ζ (hPt1 ht)] at h1
      rw [vt_bwd]; exact Option.some.inj h1
  set R := (kmapCM (stageN ζ K) hs).rot with hRd
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨2 * P t, by omega⟩ with hA
  set Tf : Fin (2 * (stageN ζ K).E.length) := ⟨T, hTlt⟩ with hTf
  intro l hl hrot
  by_contra hno
  push Not at hno
  rw [rotIter_eq_pow_bh3 hs l A, ← hRd] at hrot
  have hdl : ((R ^ l) A).1 = 2 * π t := Option.some.inj hrot
  obtain ⟨n, hn0, hnT, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff (x := A) (y := Tf)).1 hvT.symm)
  have hln : l < n := by
    by_contra hge
    refine hno n hn0 (by omega) ?_
    rw [rotIter_eq_pow_bh3 hs n A, ← hRd, hnT]
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = u := fun j => vt_rot_pow hs A j
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A ≠ A := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A = Tf := by
      have h2 : (R ^ n) A = (R ^ (n - j)) ((R ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  -- a dart of an edge of `P` at `u` is `A` or `T`
  have hPdart : ∀ E, E < 2 * (stageN ζ K).E.length → (stageN ζ K).vt E = u →
      E / 2 ∈ Set.range P → E = 2 * P t ∨ (0 < t ∧ E = 2 * P (t - 1) + 1) := by
    rintro E hE hvE ⟨s, hs'⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · left
      have h1 := htailP
      rw [hP.1] at h1
      exact geod_dart_at_start hP hE hs'.symm (hvE.trans (Option.some.inj h1).symm)
    · have h1 := (hP.2.1 (t - 1)).2
      rw [show t - 1 + 1 = t by omega, htailP, edgeEnd_head_eq ζ (hPt1 ht)] at h1
      rcases geod_dart_at_vertex hP hE (hPt1 ht) hs'.symm (hvE.trans (Option.some.inj h1).symm)
        with h | h
      · left; rw [h, show t - 1 + 1 = t by omega]
      · exact Or.inr ⟨ht, h⟩
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) A).1 / 2 ∉ Set.range P := by
    intro j hj hjn hmem
    rcases hPdart _ ((R ^ j) A).2 (hvj j) hmem with h | ⟨ht, h⟩
    · exact hneA j hj hjn (Fin.ext h)
    · rcases hT with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · omega
      · exact hmin j hj hjn (Fin.ext h)
  have hsides := sector_free (S := LeftFacesHalf ζ (Set.range P)) (P := Set.range P)
    (fun f f' hf h => rc_leftFaces_of_adj hf h) hfz (outer_unique_of_frozen hR hfz) A Tf rfl hnT
    hmin hnP
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      have e2 : ¬ (2 * P t % 2 = 1) := by omega
      have e3 : 2 * P t / 2 = P t := by omega
      rw [hA] at this
      simp only [e2, e3, decide_false] at this
      exact ⟨P t, ⟨t, rfl⟩, f, this, ReflTransGen.refl⟩)
    (fun f hf => by
      rcases hT with ⟨-, c, hc, -, rfl⟩ | ⟨ht, rfl⟩
      · rw [hTf, xor1_xor1] at hf
        exact absurd hc (faceId_dart hs hf).2
      · have := sliceFaceSide_of_stage_dart hf
        rw [hTf, xor1_odd] at this
        have e2 : ¬ (2 * P (t - 1) % 2 = 1) := by omega
        have e3 : 2 * P (t - 1) / 2 = P (t - 1) := by omega
        simp only [e2, e3, decide_false] at this
        exact ⟨P (t - 1), ⟨t - 1, rfl⟩, f, this, ReflTransGen.refl⟩)
  have hsd := hsides l hl hln
  rw [hdl, show 2 * π t / 2 = π t by omega] at hsd
  have hb := hQ.2 π hπ t
  simp only [ite_true, Bool.not_true] at hb
  rcases hb with hPm' | hB | ⟨f, hf, hside⟩
  · rcases hPdart (2 * π t) (by omega) hvd (by rw [show 2 * π t / 2 = π t by omega]; exact hPm')
      with h | ⟨-, h⟩
    · exact hne (by omega)
    · omega
  · obtain ⟨nn, hnn⟩ := hB
    obtain ⟨u', hu'⟩ := rightPath_rightOut nn x (π t) hnn
    have h1 := rightOutHalf_tail hu'
    rw [edgeEnd_tail_eq ζ hπt] at h1
    have huu : u' = u := by
      rw [← hvd, vt_fwd]; exact (Option.some.inj h1).symm
    rw [huu] at hu'
    obtain ⟨-, -, huniq⟩ := rightOut_stage_spec (hro _ hu')
    have hpA : (stageN ζ K).presentFwd A.1 = true :=
      (presentFwd_iff A.2).2 ⟨(by omega : 2 * P t % 2 = 0), by
        show ((stageN ζ K).edge (2 * P t / 2)).missing = false
        rw [show 2 * P t / 2 = P t by omega]; exact hPm⟩
    have hpT : (stageN ζ K).presentFwd Tf.1 = true → (stageN ζ K).isRightOut Tf.1 = true := by
      intro hp
      rcases hT with ⟨-, c, hc, -, rfl⟩ | ⟨ht, rfl⟩
      · unfold KState.isRightOut
        rw [hp]
        simp [hTf, xor1_xor1, hc]
      · have : (2 * P (t - 1) + 1) % 2 = 0 := ((presentFwd_iff Tf.2).1 hp).1
        omega
    obtain ⟨d0, hv0, hp0, hr0, hns⟩ := rightRun_not_sector hs A Tf hn0 hnT hmin hpA hpT
    have hd0 := huniq d0.1 d0.2 hp0 hv0 hr0
    exact hns l hl hln (Fin.ext (hdl.trans hd0.symm))
  · have hfR := betweenFaces_false_subset ζ _ _ hf
    have hfL : f ∈ LeftFacesHalf ζ (Set.range P) := by
      rcases hside with h | h
      · exact hsd _ _ h
      · exact hsd _ _ h
    have : f ∈ RightFacesHalf ζ (Set.range P) ∩ LeftFacesHalf ζ (Set.range P) := ⟨hfR, hfL⟩
    rw [hJ] at this
    exact this

/-- **The local rule of the rightmost geodesic.** -/
theorem local_rule_false {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {x : ℕ}
    {P : ℕ → ℕ} (hQ : IsQMostGeodesic false X ζ x P)
    (hJ : RightFacesHalf ζ (Set.range P) ∩ LeftFacesHalf ζ (Set.range P) = ∅) {K t : ℕ}
    (hPt : P t < (stageN ζ K).E.length) (hPm : ((stageN ζ K).edge (P t)).missing = false)
    (hPt1 : 0 < t → P (t - 1) < (stageN ζ K).E.length)
    (hfz : p41Fz (stageN ζ K) ((stageN ζ K).vt (2 * P t)))
    (hlo : ∀ e0, leftOutHalf ζ ((stageN ζ K).vt (2 * P t)) = some e0 →
      (stageN ζ K).leftOut ((stageN ζ K).vt (2 * P t)) = some e0)
    {π : ℕ → ℕ} (hπ : IsInfGeodesic X ζ x π) (hag : ∀ s < t, π s = P s) (hne : π t ≠ P t)
    (hπt : π t < (stageN ζ K).E.length) {A0 : ℕ}
    (hA0 : (t = 0 ∧ A0 ∈ (stageN ζ K).outerCycle ∧ (stageN ζ K).vt A0 = x) ∨
      (0 < t ∧ A0 = 2 * P (t - 1) + 1)) :
    NoSec (stageN ζ K) A0 (2 * P t) (2 * π t) := by
  have hs := good_stageN ζ K
  have hP := hQ.1
  set u := (stageN ζ K).vt (2 * P t) with hu
  have htailP : edgeEnd ζ (P t) false = some u := by rw [edgeEnd_tail_eq ζ hPt, hu, vt_fwd]
  have hvd : (stageN ζ K).vt (2 * π t) = u := by
    have h1 := tail_eq_of_agree hP hπ hag
    rw [htailP, edgeEnd_tail_eq ζ hπt] at h1
    rw [vt_fwd]; exact Option.some.inj h1
  have hAlt : A0 < 2 * (stageN ζ K).E.length := by
    rcases hA0 with ⟨-, hc, -⟩ | ⟨ht, rfl⟩
    · exact CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hc
    · have := hPt1 ht; omega
  have hvA : (stageN ζ K).vt A0 = u := by
    rcases hA0 with ⟨rfl, -, hv⟩ | ⟨ht, rfl⟩
    · have h1 := htailP
      rw [hP.1] at h1
      rw [hv]; exact Option.some.inj h1
    · have h1 := (hP.2.1 (t - 1)).2
      rw [show t - 1 + 1 = t by omega, htailP, edgeEnd_head_eq ζ (hPt1 ht)] at h1
      rw [vt_bwd]; exact Option.some.inj h1
  have hAodd : A0 % 2 = 1 := by
    rcases hA0 with ⟨-, hc, hv⟩ | ⟨ht, rfl⟩
    · exact (outer_frozen_odd hfz hc (Or.inl hvA)).1
    · omega
  set R := (kmapCM (stageN ζ K) hs).rot with hRd
  set A : Fin (2 * (stageN ζ K).E.length) := ⟨A0, hAlt⟩ with hA
  set Tf : Fin (2 * (stageN ζ K).E.length) := ⟨2 * P t, by omega⟩ with hTf
  intro l hl hrot
  by_contra hno
  push Not at hno
  rw [rotIter_eq_pow_bh3 hs l A, ← hRd] at hrot
  have hdl : ((R ^ l) A).1 = 2 * π t := Option.some.inj hrot
  obtain ⟨n, hn0, hnT, hmin⟩ := exists_min_pow R ((hs.vt_eq_iff (x := A) (y := Tf)).1 hvA)
  have hln : l < n := by
    by_contra hge
    refine hno n hn0 (by omega) ?_
    rw [rotIter_eq_pow_bh3 hs n A, ← hRd, hnT]
  have hvj : ∀ j, (stageN ζ K).vt ((R ^ j) A).1 = u := fun j => (vt_rot_pow hs A j).trans hvA
  have hneA : ∀ j, 0 < j → j < n → (R ^ j) A ≠ A := by
    intro j hj hjn hEq
    have h1 : (R ^ (n - j)) A = Tf := by
      have h2 : (R ^ n) A = (R ^ (n - j)) ((R ^ j) A) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [← hnT, h2, hEq]
    exact hmin (n - j) (by omega) (by omega) h1
  have hPdart : ∀ E, E < 2 * (stageN ζ K).E.length → (stageN ζ K).vt E = u →
      E / 2 ∈ Set.range P → E = 2 * P t ∨ (0 < t ∧ E = 2 * P (t - 1) + 1) := by
    rintro E hE hvE ⟨s, hs'⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · left
      have h1 := htailP
      rw [hP.1] at h1
      exact geod_dart_at_start hP hE hs'.symm (hvE.trans (Option.some.inj h1).symm)
    · have h1 := (hP.2.1 (t - 1)).2
      rw [show t - 1 + 1 = t by omega, htailP, edgeEnd_head_eq ζ (hPt1 ht)] at h1
      rcases geod_dart_at_vertex hP hE (hPt1 ht) hs'.symm (hvE.trans (Option.some.inj h1).symm)
        with h | h
      · left; rw [h, show t - 1 + 1 = t by omega]
      · exact Or.inr ⟨ht, h⟩
  have hnP : ∀ j, 0 < j → j < n → ((R ^ j) A).1 / 2 ∉ Set.range P := by
    intro j hj hjn hmem
    rcases hPdart _ ((R ^ j) A).2 (hvj j) hmem with h | ⟨ht, h⟩
    · exact hmin j hj hjn (Fin.ext h)
    · rcases hA0 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · omega
      · exact hneA j hj hjn (Fin.ext h)
  have hsides := sector_free (S := RightFacesHalf ζ (Set.range P)) (P := Set.range P)
    (fun f f' hf h => rc_rightFaces_of_adj hf h) hfz (outer_unique_of_frozen hR hfz) A Tf hvA hnT
    hmin hnP
    (fun f hf => by
      rcases hA0 with ⟨-, hc, -⟩ | ⟨ht, rfl⟩
      · exact absurd hc (faceId_dart hs hf).2
      · have := sliceFaceSide_of_stage_dart hf
        have e2 : (2 * P (t - 1) + 1) % 2 = 1 := by omega
        have e3 : (2 * P (t - 1) + 1) / 2 = P (t - 1) := by omega
        rw [hA] at this
        simp only [e2, e3, decide_true] at this
        exact ⟨P (t - 1), ⟨t - 1, rfl⟩, f, this, ReflTransGen.refl⟩)
    (fun f hf => by
      have := sliceFaceSide_of_stage_dart hf
      rw [hTf, xor1_even] at this
      have e2 : (2 * P t + 1) % 2 = 1 := by omega
      have e3 : (2 * P t + 1) / 2 = P t := by omega
      simp only [e2, e3, decide_true] at this
      exact ⟨P t, ⟨t, rfl⟩, f, this, ReflTransGen.refl⟩)
  have hsd := hsides l hl hln
  rw [hdl, show 2 * π t / 2 = π t by omega] at hsd
  have hb := hQ.2 π hπ t
  simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hb
  rcases hb with hPm' | hB | ⟨f, hf, hside⟩
  · rcases hPdart (2 * π t) (by omega) hvd (by rw [show 2 * π t / 2 = π t by omega]; exact hPm')
      with h | ⟨-, h⟩
    · exact hne (by omega)
    · omega
  · obtain ⟨nn, hnn⟩ := hB
    obtain ⟨u', hu'⟩ := leftPath_leftOut nn x (π t) hnn
    have h1 := leftOutHalf_tail hu'
    rw [edgeEnd_tail_eq ζ hπt] at h1
    have huu : u' = u := by
      rw [← hvd, vt_fwd]; exact (Option.some.inj h1).symm
    rw [huu] at hu'
    obtain ⟨-, -, huniq⟩ := leftOut_stage_spec (hlo _ hu')
    have hpT : (stageN ζ K).presentFwd Tf.1 = true :=
      (presentFwd_iff Tf.2).2 ⟨(by omega : 2 * P t % 2 = 0), by
        show ((stageN ζ K).edge (2 * P t / 2)).missing = false
        rw [show 2 * P t / 2 = P t by omega]; exact hPm⟩
    have hpA : (stageN ζ K).presentFwd A.1 = false := by
      cases hh : (stageN ζ K).presentFwd A.1 with
      | false => rfl
      | true =>
        have : A0 % 2 = 0 := ((presentFwd_iff A.2).1 hh).1
        omega
    obtain ⟨d0, hv0, hp0, hr0, hns⟩ := leftRun_not_sector hs A Tf hnT hmin hpT hpA
    have hd0 := huniq d0.1 d0.2 hp0 hv0 hr0
    exact hns l hl hln (Fin.ext (hdl.trans hd0.symm))
  · have hfL := betweenFaces_true_subset ζ _ _ hf
    have hfR : f ∈ RightFacesHalf ζ (Set.range P) := by
      rcases hside with h | h
      · exact hsd _ _ h
      · exact hsd _ _ h
    have : f ∈ RightFacesHalf ζ (Set.range P) ∩ LeftFacesHalf ζ (Set.range P) := ⟨hfR, hfL⟩
    rw [hJ] at this
    exact this

end BipolarBusemann.Internal.Section4

end
