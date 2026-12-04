module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRigidGood

/-!
# The finite model of the slice region (SFM), part 1: the colouring vanishes on the common tail

`slice_frame_tail`, `sliceLate_eventually_tail`, `ae_sliceLate_tail`: the statements `slice_frame`,
`sliceLate_eventually`, `ae_sliceLate` with one more clause: the colouring of the frame is `0` on both darts of
every edge of the common tail lying in the stage.  (Tail edges of small index: `slice_stage_outer_all`; the others
are edges created after the stage `K0`, whose faces are created after `K0`, `stage_new_face_color`.)  The proofs
are those of the original statements.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.CutGlue

open Classical in
/-- **Every late stage carries a frame whose colouring vanishes on both sides of every edge of the common
tail.** -/
theorem slice_frame_tail {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) :
    ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2), SliceFrame ζ p q θ x x' K B hc ∧
      (0 < k → B = [2 * lamId ζ (eta ζ (k - 1).toNat) + 1]) ∧
      (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN ζ K).LL, d = 2 * e + 1) ∧
      (∀ a, p (θ.1 + a) < (stageN ζ K).E.length →
        hc (2 * p (θ.1 + a)) = 0 ∧ hc (2 * p (θ.1 + a) + 1) = 0) := by
  have hfin := slice_region_finite hR hx hx' hp hq hθ hd1 hd2
  obtain ⟨Kb, hKb⟩ := slice_bottom_arc2 hR hx hx'
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hp θ.1
  obtain ⟨Kq, hKq⟩ := sliceGeod_stage_prefix hq θ.2
  set K0 := max Kb (max Kp Kq) with hK0
  have hexj : ∃ j, ∀ a, j ≤ a → (stageN ζ K0).E.length ≤ p (θ.1 + a) := by
    have hinj : Function.Injective (fun j => p (θ.1 + j)) := fun a b hab => by
      have := isInfGeodesic_injective hp hab; omega
    have hfinS : {a | p (θ.1 + a) < (stageN ζ K0).E.length}.Finite :=
      (Set.finite_lt_nat (stageN ζ K0).E.length).preimage hinj.injOn
    obtain ⟨b, hb⟩ := hfinS.bddAbove
    refine ⟨b + 1, fun a ha => ?_⟩
    by_contra hh
    have := hb (show a ∈ {a | p (θ.1 + a) < (stageN ζ K0).E.length} from not_le.mp hh)
    omega
  obtain ⟨j, hjall⟩ := hexj
  have hj := hjall j le_rfl
  obtain ⟨K1, hK1⟩ := sliceGeod_stage_prefix hp (θ.1 + j)
  filter_upwards [slice_stage_outer_all hR hx hx' hp hq hθ hd1 hd2 hfin j,
    eventually_ge_atTop (max K0 K1)] with K hK hKge
  have hKK0 : K0 ≤ K := by omega
  obtain ⟨Pre, B, Post, hO, hwB, hneB, holdB, hvtB, henB, henB', hEast, hWest⟩ := hKb K (by omega)
  obtain ⟨h, hP1, hPface, hPout, hPf, hPtail⟩ := hK Pre B Post hO hwB hneB hvtB
  have hs := good_stageN ζ K
  have hBsub : ∀ d ∈ B, d ∈ (stageN ζ K).outerCycle := fun d hd => by rw [hO]; simp [hd]
  have hBnd : B.Nodup := by
    have := outerCycle_nodup hs
    rw [hO] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  have hB0 : ∀ d ∈ B, d / 2 < (stageN ζ K0).E.length := fun d hd =>
    lt_of_lt_of_le (holdB d hd) (stageN_E_mono ζ (by omega))
  have hseg : ∀ e ∈ {e | (∃ t < θ.1, p t = e) ∨ (∃ t < θ.2, q t = e)},
      e < (stageN ζ K0).E.length := by
    rintro e (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact lt_of_lt_of_le (hKp i (by omega)) (stageN_E_mono ζ (by omega))
    · exact lt_of_lt_of_le (hKq i (by omega)) (stageN_E_mono ζ (by omega))
  have hcol : StageCol (stageN ζ K) hs {e | (∃ t < θ.1, p t = e) ∨ (∃ t < θ.2, q t = e)} h := by
    refine ⟨fun d hd hdP => ?_, hPface⟩
    have h1 := hP1 d hd
    have hdP' : ¬ ((∃ t < θ.1, p t = d / 2) ∨ (∃ t < θ.2, q t = d / 2)) := hdP
    rw [ite_eq_right hdP'] at h1
    exact (rcm_two_add_eq h1).symm
  have ho0 := active_dart_mem hs
  have ho0lt : 2 * (stageN ζ K).active < 2 * (stageN ζ K).E.length :=
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) ho0
  have hout : ∀ d ∈ (stageN ζ K).outerCycle, h d + (if d ∈ B then 1 else 0) =
      h (2 * (stageN ζ K).active) + (if 2 * (stageN ζ K).active ∈ B then 1 else 0) := by
    intro d hd
    have hdlt := CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hd
    exact hPout ⟨d, hdlt⟩ ⟨_, ho0lt⟩ hd ho0
  have hTI := stage_new_face_color hseg hB0 hcol hout
  have hjlt : p (θ.1 + j) < (stageN ζ K).E.length :=
    lt_of_lt_of_le (hK1 _ le_rfl) (stageN_E_mono ζ (by omega))
  have hc0 : h (2 * (stageN ζ K).active) + (if 2 * (stageN ζ K).active ∈ B then 1 else 0) = 0 := by
    refine Eq.trans ?_ (hPtail j le_rfl).1
    by_cases ho : 2 * p (θ.1 + j) ∈ (stageN ζ K).outerCycle
    · have := hout _ ho
      rw [ite_eq_right (fun hh => by
        have := hB0 _ hh
        rw [show 2 * p (θ.1 + j) / 2 = p (θ.1 + j) by omega] at this; omega), add_zero] at this
      exact this.symm
    · obtain ⟨t', x'', y'', ht', hz', hmem⟩ := dart_face_origin (by omega) ho
      have hleft : p (θ.1 + j) ∈ (newFace (stageN ζ t') x'' y'').1 := by
        rcases mem_faceCycle.mp hmem with ⟨a, ha, he⟩ | ⟨b, -, he⟩
        · rw [show p (θ.1 + j) = a by omega]; exact ha
        · omega
      have hlt' := newFace_left_lt hz' hleft
      have hlen' := len_face hz'
      have ht0 : K0 ≤ t' := by
        by_contra hh
        have := stageN_E_mono ζ (show t' + 1 ≤ K0 by omega); omega
      exact (hTI t' ht0 ht' x'' y'' hz' _ (faceId_newFace_stage hz' (by omega) hmem)).symm
  refine ⟨B, fun d => h d + (if d ∈ B then 1 else 0), ⟨hBsub, hwB, hneB, hBnd, hvtB, henB, henB',
    fun d hd => ?_, fun D D' hDD => ?_, fun d hd => ?_, fun f hf d hd => ?_, ?_⟩, hEast, hWest, ?_⟩
  · have := hP1 d hd
    linear_combination this
  · by_cases hD : D.1 ∈ (stageN ζ K).outerCycle
    · have hD' : D'.1 ∈ (stageN ζ K).outerCycle :=
        CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) hD hDD
      exact hPout D D' hD hD'
    · have hD' : D'.1 ∉ (stageN ζ K).outerCycle := fun hh =>
        hD (CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) hh hDD.symm)
      change h D.1 + (if D.1 ∈ B then 1 else 0) = h D'.1 + (if D'.1 ∈ B then 1 else 0)
      rw [ite_eq_right (fun hh => hD (hBsub _ hh)), ite_eq_right (fun hh => hD' (hBsub _ hh)),
        add_zero, add_zero]
      exact hPface D D' hD hDD
  · change h d + (if d ∈ B then 1 else 0) = 0
    rw [hout d hd, hc0]
  · have hno := (faceId_dart hs hd).2
    change h d + (if d ∈ B then 1 else 0) = 1
    rw [ite_eq_right (fun hh => hno (hBsub _ hh)), add_zero]
    exact hPf f hf d hd
  · change h (2 * p θ.1) + (if 2 * p θ.1 ∈ B then 1 else 0) = 0
    by_cases hB : 2 * p θ.1 ∈ B
    · rw [hout _ (hBsub _ hB), hc0]
    · rw [ite_eq_right hB, add_zero]
      have := (hPtail 0 (Nat.zero_le _)).1
      simpa using this
  · intro a ha
    have hzero : ∀ δ, δ < 2 * (stageN ζ K).E.length → δ / 2 = p (θ.1 + a) →
        h δ + (if δ ∈ B then 1 else 0) = 0 := by
      intro δ hδ hδe
      by_cases ho : δ ∈ (stageN ζ K).outerCycle
      · rw [hout δ ho, hc0]
      · rw [ite_eq_right (fun hh => ho (hBsub _ hh)), add_zero]
        by_cases haj : a ≤ j
        · rcases Nat.even_or_odd' δ with ⟨c, hc' | hc'⟩
          · have := (hPtail a haj).1
            rw [hc', show c = p (θ.1 + a) by omega]; exact this
          · have := (hPtail a haj).2
            rw [hc', show c = p (θ.1 + a) by omega]; exact this
        · have hnew := hjall a (by omega)
          obtain ⟨t', x'', y'', ht', hz', hmem⟩ := dart_face_origin hδ ho
          have hlt := (good_stageN ζ (t' + 1)).inv.wf.face_lt (newFace_mem hz')
          have helt : δ / 2 < (stageN ζ (t' + 1)).E.length := by
            rcases mem_faceCycle.mp hmem with ⟨a', ha', he⟩ | ⟨b', hb', he⟩
            · rw [he, show 2 * a' / 2 = a' by omega]; exact hlt a' (List.mem_append_left _ ha')
            · rw [he, show (2 * b' + 1) / 2 = b' by omega]; exact hlt b' (List.mem_append_right _ hb')
          have ht0 : K0 ≤ t' := by
            by_contra hh
            have := stageN_E_mono ζ (show t' + 1 ≤ K0 by omega); omega
          have := hTI t' ht0 ht' x'' y'' hz' _ (faceId_newFace_stage hz' (by omega) hmem)
          rw [this, hc0]
    exact ⟨hzero _ (by omega) (by omega), hzero _ (by omega) (by omega)⟩

/-- **Every late stage satisfies `SliceLate`, with a colouring vanishing on the common tail.** -/
theorem sliceLate_eventually_tail {X : XDPKind} {ξ : ℤ → Step} (hreg : PlaneReg ξ)
    (hG : ZlGoodSeq (shiftSeq ξ 0)) {k : ℤ} {x x' : ℕ} {p q : ℕ → ℕ}
    (hx : xk (shiftSeq ξ 0) (k - 1) = some x) (hx' : xk (shiftSeq ξ 0) k = some x')
    (hp : IsInfGeodesic X (shiftSeq ξ 0) x p) (hq : IsInfGeodesic X (shiftSeq ξ 0) x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) (hpos : 1 ≤ θ.1)
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t)
    (hV1 : ∀ s t, s < θ.1 → t < θ.2 →
      edgeEnd (shiftSeq ξ 0) (p s) false ≠ edgeEnd (shiftSeq ξ 0) (q t) false)
    (hDk : ∃ k₀, ∀ e ∈ sliceDSet (shiftSeq ξ 0) p q θ (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
      LeftFacesHalf (shiftSeq ξ 0) (Set.range q)), e < (stageN (shiftSeq ξ 0) k₀).E.length) :
    ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
      SliceLate X (shiftSeq ξ 0) p q θ x x' K B hc ∧
      (0 < k → B = [2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1]) ∧
      (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN (shiftSeq ξ 0) K).LL, d = 2 * e + 1) ∧
      (∀ a, p (θ.1 + a) < (stageN (shiftSeq ξ 0) K).E.length →
        hc (2 * p (θ.1 + a)) = 0 ∧ hc (2 * p (θ.1 + a) + 1) = 0) := by
  have hR := hR_of_oscZ hreg.osc
  obtain ⟨hLz, hRz⟩ := hG
  have hfin := slice_region_finite hR hx hx' hp hq hθ hd1 hd2
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hp θ.1
  obtain ⟨Kq, hKq⟩ := sliceGeod_stage_prefix hq θ.2
  obtain ⟨Kpp, hKpp⟩ := seg_present_stage hp θ.1
  obtain ⟨Kqp, hKqp⟩ := seg_present_stage hq θ.2
  obtain ⟨k₀, hk₀⟩ := hDk
  have hHD : ∀ᶠ K in atTop, ∀ f ∈ RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩
      LeftFacesHalf (shiftSeq ξ 0) (Set.range q), ∀ e σ, faceSideHalf (shiftSeq ξ 0) e σ = some f →
      faceIdOfDart (stageN (shiftSeq ξ 0) K) (2 * e + if σ then 1 else 0) = some f := by
    refine (Filter.eventually_all_finite hfin).2 (fun f _ => ?_)
    obtain ⟨T, hT⟩ := faceId_eventually_all (ζ := shiftSeq ξ 0) f
    filter_upwards [eventually_ge_atTop T] with K hK using hT K hK
  have hU : ∀ᶠ K in atTop, 0 < k → ∀ d ∈ (stageN (shiftSeq ξ 0) K).outerCycle,
      (stageN (shiftSeq ξ 0) K).vt d = x' →
      d = 2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1 := by
    by_cases hk : 0 < k
    · have hx'' : xk (shiftSeq ξ 0) (((k - 1).toNat : ℤ) + 1) = some x' := by
        rw [show (((k - 1).toNat : ℤ) + 1) = k by omega]; exact hx'
      filter_upwards [east_outer_unique hLz hRz hR (k - 1).toNat hx''] with K hK _ using hK
    · exact Eventually.of_forall fun K hk' => absurd hk' hk
  filter_upwards [slice_frame_tail hR hx hx' hp hq hθ hd1 hd2, hHD, hU,
    eventually_ge_atTop (max (max Kp Kq) (max (max Kpp Kqp) k₀))] with K hF hHDK hUK hKge
  obtain ⟨B, hc, F, hEast, hWest, htail⟩ := hF
  have hBodd : ∀ d ∈ B, d % 2 = 1 := by
    intro d hd
    rcases lt_or_ge 0 k with hk | hk
    · rw [hEast hk] at hd
      rw [List.mem_singleton.mp hd]; omega
    · obtain ⟨e, -, rfl⟩ := hWest hk d hd; omega
  have hpK : ∀ i ≤ θ.1, p i < (stageN (shiftSeq ξ 0) K).E.length := fun i hi =>
    lt_of_lt_of_le (hKp i hi) (stageN_E_mono _ (by omega))
  have hqK : ∀ i ≤ θ.2, q i < (stageN (shiftSeq ξ 0) K).E.length := fun i hi =>
    lt_of_lt_of_le (hKq i hi) (stageN_E_mono _ (by omega))
  refine ⟨B, hc, ⟨hp, hq, hθ, hpos, hd1, hV1, hpK, hqK, F, ?_, ?_, hHDK,
    fun t ht => hKpp K (by omega) t (by omega), fun t ht => hKqp K (by omega) t (by omega),
    fun e he => lt_of_lt_of_le (hk₀ e he) (stageN_E_mono _ (by omega))⟩, hEast, hWest, htail⟩
  · intro d hd hd'
    have h1 := hBodd d hd
    have h2 := hBodd _ hd'
    rcases Nat.even_or_odd' d with ⟨c, hc' | hc'⟩
    · omega
    · rw [hc', xor1_odd] at h2; omega
  · intro hθ2
    have hk : 0 < k := by
      by_contra hk
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
      have := theta_snd_pos_west hreg i hx' hp hq hθ hpos
      omega
    refine slice_left_link hp hq hθ hpos hd1 hV1 hpK hqK F hBodd hθ2 (fun d hd hv => ?_)
    rw [hEast hk, hUK hk d hd hv]
    simp

/-- **Almost surely, every late stage satisfies `SliceLate` with a colouring vanishing on the common tail**, for the q-most geodesics from `x_{k-1}`, `x_k`. -/
theorem ae_sliceLate_tail (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      coalescence? p q = some θ → ∃ x x' : ℕ, ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2),
        SliceLate X (shiftSeq ξ 0) p q θ x x' K B hc ∧
        (0 < k → B = [2 * lamId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (k - 1).toNat) + 1]) ∧
        (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN (shiftSeq ξ 0) K).LL, d = 2 * e + 1) ∧
        (∀ a, p (θ.1 + a) < (stageN (shiftSeq ξ 0) K).E.length →
          hc (2 * p (θ.1 + a)) = 0 ∧ hc (2 * p (θ.1 + a) + 1) = 0) := by
  filter_upwards [ae_planeReg W, ae_goodSeq_all W, ae_segments_edge_disjoint W X left,
    ae_segments_vertex_disjoint W X left, ae_root_mem_sliceDSet W X left, ae_sliceRestr_stage W X left]
    with ξ hreg hG hdis hV hroot hst k p q θ hp hq hθ
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨hd1, hd2⟩ := hdis k p q θ hp hq hθ
  obtain ⟨-, -, k₀, hk₀, -⟩ := hst k p q θ hp hq hθ
  exact ⟨x, x', sliceLate_eventually_tail hreg (hG 0) hx hx' hpq.1 hqq.1 (coalescence_spec hθ).1
    (hroot k p q θ hp hq hθ).1 hd1 hd2 (hV k p q θ hp hq hθ).1 ⟨k₀, hk₀⟩⟩


end BipolarBusemann.Internal.Section4

end
