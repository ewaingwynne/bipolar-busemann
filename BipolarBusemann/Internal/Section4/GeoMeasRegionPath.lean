module

public import Mathlib
public import BipolarBusemann.Internal.Section4.GeoMeasRegionRightIn
public import BipolarBusemann.Internal.Section4.GeoMeasRegionPlane

/-!
# HREG-S2, part 6: the flagged path certificate (`stX`)

* `stRightIn_lt`: the times of the edges of the stage path below the tail of `λ_i` are smaller than `i`
  (`glue_head_tail_lt`); `stRightIn_drop`: the tail of the stage path is the stage path from the next vertex.
* `rightInPath_le_neg`: the times of the plane rightmost in-path to `x̄₁` decrease.
* `stage_stX_iff`: for `t ≤ 0`, `λ_t ∈ stX (m_{a,0})` iff `t` is on the plane rightmost in-path to `x̄₁`, for all
  sufficiently negative `a`.  If `t` is on the path this is S2d; if not, the first `N + 1` edges of the stage
  path are the plane ones (S2d) and the later ones are older than `t`.
* `ae_stage_path`: the certificate for `η = Ψ ξ` and `X = ι(β^L_{τ₁} ∪ β_{τ₁})`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

open MeasureTheory Filter KState Relation Internal.Section4 Internal.LocalLimit.Ball
  Internal.LocalLimit.Exhaust Internal.Quadrant

theorem rightIn_spec_head {s : KState} {v e : ℕ} (h : s.rightIn v = some e) :
    e < s.E.length ∧ (s.edge e).missing = false ∧ (s.edge e).head = v := by
  have h' : pickE ((s.inDarts v).filter s.isRightIn) = some e := h
  obtain ⟨d, hd, rfl⟩ := pickE_some h'
  obtain ⟨hin, -⟩ := List.mem_filter.1 hd
  obtain ⟨hlt, hp, hv⟩ := mem_inDarts.1 hin
  obtain ⟨hodd, hpres⟩ := (presentBwd_iff hlt).1 hp
  refine ⟨by omega, hpres, ?_⟩
  rw [← hv]
  unfold KState.vt
  simp [hodd]

theorem edge_tail_lamId (ζ : ℕ → Step) {i K : ℕ} (h : i ≤ K) :
    ((stageN ζ K).edge (lamId ζ i)).tail = endId ζ i false := by
  have := endId_eq_edge_ends ζ h false
  rw [if_neg (by simp)] at this
  exact this.symm

theorem edge_head_lamId (ζ : ℕ → Step) {i K : ℕ} (h : i ≤ K) :
    ((stageN ζ K).edge (lamId ζ i)).head = endId ζ i true := by
  have := endId_eq_edge_ends ζ h true
  rw [if_pos rfl] at this
  exact this.symm

/-- The edges of the stage path below the tail of `λ_i` are older than `λ_i`. -/
theorem stRightIn_lt {η : ℤ → Step} (hR : PlaneReg η) (a : ℤ) :
    ∀ (n i : ℕ), i ≤ (-a).toNat →
      ∀ e' ∈ stRightIn (stage η a (-a).toNat) n (endId (shiftSeq η a) i false),
        ∃ i' < i, e' = lamId (shiftSeq η a) i' := by
  intro n
  induction n with
  | zero => intro i _ e' he'; simp [stRightIn] at he'
  | succ n ih =>
    intro i hi e' he'
    cases hr : stSel (stage η a (-a).toNat) (endId (shiftSeq η a) i false) with
    | none => simp [stRightIn, hr] at he'
    | some e =>
      simp only [stRightIn, hr, List.mem_cons] at he'
      obtain ⟨hel, hep, heh, -, -⟩ := stSel_spec hr
      obtain ⟨i1, hi1, rfl⟩ := present_is_lam (shiftSeq η a) (-a).toNat e hel hep
      have hglue : Glue η (a + (i1 : ℤ), true) (a + (i : ℤ), false) := by
        refine ⟨a, le_min (by simp) (by simp), ?_⟩
        show endId (shiftSeq η a) (a + (i1 : ℤ) - a).toNat true =
          endId (shiftSeq η a) (a + (i : ℤ) - a).toNat false
        have e1 : (a + (i1 : ℤ) - a).toNat = i1 := by omega
        have e2 : (a + (i : ℤ) - a).toNat = i := by omega
        rw [e1, e2, ← edge_head_lamId (shiftSeq η a) hi1]
        exact heh
      have hlt := glue_head_tail_lt hR hglue
      rcases he' with rfl | he'
      · exact ⟨i1, by omega, rfl⟩
      · have htail : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) i1)).tail =
            endId (shiftSeq η a) i1 false := edge_tail_lamId (shiftSeq η a) hi1
        rw [htail] at he'
        obtain ⟨i', hi', rfl⟩ := ih i1 hi1 e' he'
        exact ⟨i', by omega, rfl⟩

/-- The tail of the stage path is the stage path from the next vertex. -/
theorem stRightIn_drop (s : KState) : ∀ (j n v e : ℕ), (stRightIn s n v)[j]? = some e →
    (stRightIn s n v).drop (j + 1) = stRightIn s (n - (j + 1)) (s.edge e).tail := by
  intro j
  induction j with
  | zero =>
    intro n v e h
    cases n with
    | zero => simp [stRightIn] at h
    | succ n =>
      cases hr : stSel s v with
      | none => simp [stRightIn, hr] at h
      | some e0 =>
        simp only [stRightIn, hr, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp [stRightIn, hr]
  | succ j ih =>
    intro n v e h
    cases n with
    | zero => simp [stRightIn] at h
    | succ n =>
      cases hr : stSel s v with
      | none => simp [stRightIn, hr] at h
      | some e0 =>
        simp only [stRightIn, hr, List.getElem?_cons_succ] at h
        have := ih n _ e h
        simp only [stRightIn, hr, List.drop_succ_cons]
        rw [this]
        congr 1
        omega

theorem rightInPathPlane_glue (ξ : ℤ → Step) (n : ℕ) {p q : ℤ × Bool} (h : Glue ξ p q) :
    rightInPathPlane ξ n p = rightInPathPlane ξ n q := by
  have h0 : rightInPlane ξ p.1 p.2 = rightInPlane ξ q.1 q.2 := planeLim_glue _ ξ h
  cases n with
  | zero => exact h0
  | succ n => simp only [rightInPathPlane, h0]

/-- The times of the plane rightmost in-path decrease. -/
theorem rightInPath_le_neg {η : ℤ → Step} (hR : PlaneReg η) {q : ℤ × Bool}
    (hle : ∀ t, rightInPathPlane η 0 q = some t → t ≤ 0) :
    ∀ (i : ℕ) (t : ℤ), rightInPathPlane η i q = some t → t ≤ -(i : ℤ) := by
  intro i
  induction i with
  | zero => intro t h; simpa using hle t h
  | succ i ih =>
    intro t h
    obtain ⟨p0, hp0, hq⟩ := rightInPath_head i q t h
    have := glue_head_tail_lt hR ((MirrorPlaneIso.quot_eq_iff_glue η _ _).1 hq)
    have := ih p0 hp0
    push_cast
    omega

/-- **The flagged path certificate** for one sequence. -/
theorem stage_stX_iff {η : ℤ → Step} (hR : PlaneReg η)
    (hex : ∀ i, ∃ t, rightInPathPlane η i (0, true) = some t)
    (hle : ∀ i t, rightInPathPlane η i (0, true) = some t →
      t ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t = some g) {t : ℤ} (ht : t ≤ 0) :
    ∀ᶠ a in atBot, (lamId (shiftSeq η a) (t - a).toNat ∈ stX (stage η a (-a).toNat) ↔
      ∃ i, rightInPathPlane η i (0, true) = some t) := by
  have hnotUR : ∀ a, a ≤ t → lamId (shiftSeq η a) (t - a).toNat ∉ (stage η a (-a).toNat).UR := by
    intro a ha hu
    have hm : ((stageN (shiftSeq η a) (-a).toNat).edge (lamId (shiftSeq η a) (t - a).toNat)).missing
        = true := (inv_stage η a _).wf.ur _ hu
    have hp := stageN_present (shiftSeq η a) (show (t - a).toNat ≤ (-a).toNat by omega)
      (lamId_lt _ _) (lamId_present _ _)
    rw [hp] at hm
    simp at hm
  by_cases hon : ∃ i, rightInPathPlane η i (0, true) = some t
  · obtain ⟨i, hi⟩ := hon
    filter_upwards [stage_rightIn_path_top hR hle hi] with a ha
    exact ⟨fun _ => ⟨i, hi⟩, fun _ => Or.inl (List.mem_of_getElem? ha)⟩
  · obtain ⟨tN, htN⟩ := hex ((-t).toNat + 1)
    have hlt : tN < t := by
      have := rightInPath_le_neg hR (fun t h => (hle 0 t h).1) _ tN htN
      push_cast at this
      omega
    have hall : ∀ᶠ a in atBot, ∀ i ∈ Finset.range ((-t).toNat + 2), ∀ ti,
        rightInPathPlane η i (0, true) = some ti →
        (stRightIn (stage η a (-a).toNat) (stage η a (-a).toNat).E.length
          ((stage η a (-a).toNat).edge (stage η a (-a).toNat).active).head)[i]? =
          some (lamId (shiftSeq η a) (ti - a).toNat) := by
      rw [Filter.eventually_all_finset]
      intro i _
      obtain ⟨ti, hti⟩ := hex i
      filter_upwards [stage_rightIn_path_top hR hle hti] with a ha ti' hti'
      rw [hti] at hti'
      cases hti'
      exact ha
    filter_upwards [hall, eventually_le_atBot tN] with a ha haN
    refine ⟨fun hmem => ?_, fun h => absurd h hon⟩
    exfalso
    rcases hmem with hmem | hmem
    · obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hmem
      by_cases hc : idx ≤ (-t).toNat + 1
      · obtain ⟨ti, hti⟩ := hex idx
        have h1 := ha idx (Finset.mem_range.2 (by omega)) ti hti
        rw [hidx] at h1
        have h2 := lamId_inj _ (Option.some.inj h1)
        have h3 : t = ti := by omega
        exact hon ⟨idx, h3 ▸ hti⟩
      · have hN := ha ((-t).toNat + 1) (Finset.mem_range.2 (by omega)) tN htN
        have hdrop := stRightIn_drop _ _ _ _ _ hN
        have hx : lamId (shiftSeq η a) (t - a).toNat ∈
            (stRightIn (stage η a (-a).toNat) (stage η a (-a).toNat).E.length
              ((stage η a (-a).toNat).edge (stage η a (-a).toNat).active).head).drop
              ((-t).toNat + 1 + 1) := by
          refine List.mem_of_getElem? (i := idx - ((-t).toNat + 1 + 1)) ?_
          rw [List.getElem?_drop]
          have e3 : (-t).toNat + 1 + 1 + (idx - ((-t).toNat + 1 + 1)) = idx := by omega
          rw [e3]; exact hidx
        have hKN : (tN - a).toNat ≤ (-a).toNat := by
          have := (hle _ tN htN).1
          omega
        have htail : ((stage η a (-a).toNat).edge (lamId (shiftSeq η a) (tN - a).toNat)).tail =
            endId (shiftSeq η a) (tN - a).toNat false := edge_tail_lamId (shiftSeq η a) hKN
        rw [hdrop, htail] at hx
        obtain ⟨i', hi', hl⟩ := stRightIn_lt hR a _ _ hKN _ hx
        have := lamId_inj _ hl
        omega
    · exact hnotUR a (by omega) hmem

/-- The plane rightmost in-path to `x̄₁` of the mirror: it exists, stays in the past, and is `betaRLSet`. -/
theorem mirror_rightInPath {ξ η : ℤ → Step} (hRξ : PlaneReg ξ) (hRη : PlaneReg η)
    (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I)
    (hJ : ∀ n : ℤ, Disjoint (LeftFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n))
      (RightFacesPlane ξ (betaLSet ξ n ∪ betaVSet ξ n)))
    (hτ : (tauK (shiftSeq ξ 0) 1).isSome) (hτ' : (tauK (shiftSeq η 0) 1).isSome) :
    (∀ i, ∃ t, rightInPathPlane η i (0, true) = some t) ∧
    (∀ i t, rightInPathPlane η i (0, true) = some t →
      t ≤ 0 ∧ ∃ g, g ≤ 0 ∧ faceRightOf η t = some g) ∧
    (∀ t, t ∈ betaRLSet η (I.tm (tau1Z ξ)) ↔ ∃ i, rightInPathPlane η i (0, true) = some t) := by
  obtain ⟨h1, -⟩ := geo_root hRξ.osc hRη.osc I hτ hτ'
  have hg : Glue η (I.tm (tau1Z ξ), false) (0, true) :=
    (MirrorPlaneIso.quot_eq_iff_glue η _ _).1 (leftOutPlane_vtx h1)
  have hpast := geo_past hRξ hRη I F hJ hτ hτ'
  have hset : ∀ t, t ∈ betaRLSet η (I.tm (tau1Z ξ)) ↔ ∃ i, rightInPathPlane η i (0, true) = some t := by
    intro t
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(k : ℕ) - 1, by rw [← rightInPathPlane_glue η _ hg]; exact hk⟩
    · rintro ⟨i, hi⟩
      refine ⟨Nat.succPNat i, ?_⟩
      rw [rightInPathPlane_glue η _ hg]
      simpa using hi
  have hcmp : GeoCmp η (I.tm (tau1Z ξ)) :=
    geoCmp_of_jordan hRη.osc hRη.exh hRη.acyc (I.tm (tau1Z ξ)) (rightIn_exists_of_mirror hRξ.osc I)
      (hRη.sub 0) (leftOutPlane_vtx h1) (jordan_mirror hRξ.exh I F (tau1Z ξ) (hJ _))
  refine ⟨fun i => ?_, fun i t hi => ⟨?_, ?_⟩, hset⟩
  · obtain ⟨t1, ht1⟩ := bdy_B4 ξ hRξ.osc (tau1Z ξ) (Nat.succPNat i)
    have := I.betaL_rightInPath (tau1Z ξ) (Nat.succPNat i)
    rw [ht1] at this
    refine ⟨I.tm t1, ?_⟩
    rw [← rightInPathPlane_glue η _ hg]
    simpa using this.symm
  · have hmem : t ∈ betaRLSet η (I.tm (tau1Z ξ)) := (hset t).2 ⟨i, hi⟩
    rw [← I.image_betaLSet] at hmem
    obtain ⟨t1, ht1, rfl⟩ := hmem
    rcases hpast t1 (Or.inl ht1) with h | h
    · exact h
    · exfalso
      have hV : I.tm t1 ∈ betaRVSet η (I.tm (tau1Z ξ)) := by
        rw [betaRVSet_eq_betaR hg]; exact h
      rw [← I.image_betaVSet, I.tm.injective.mem_set_image] at hV
      obtain ⟨k, hk⟩ := hV
      obtain ⟨m, rfl⟩ := exists_succPNat k
      have h2 := betaV_ge hRξ.osc hRξ.exh hRξ.acyc (hRξ.sub (tau1Z ξ)) m t1 hk
      have h3 := betaLSet_lt (hRξ.sub (tau1Z ξ)) ht1
      omega
  · have hmem : t ∈ betaRLSet η (I.tm (tau1Z ξ)) := (hset t).2 ⟨i, hi⟩
    obtain ⟨g, hg⟩ := faceRightOf_exists hRη.exh t
    have hgR := hcmp (rightFace_seed (Or.inl hmem) hg)
    rw [(hRη.sub 0).2.1] at hgR
    exact ⟨g, hgR.1, hg⟩

/-- **The flagged path certificate**, almost surely. -/
theorem ae_stage_path (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (I : MirrorPlaneIso ξ (Transport.Psi ξ)) (_ : Nonempty (MirrorFaceMap I))
      (t : ℤ), t ≤ 0 → ∀ᶠ a in atBot,
      (lamId (shiftSeq (Transport.Psi ξ) a) (t - a).toNat ∈ stX (stage (Transport.Psi ξ) a (-a).toNat) ↔
        t ∈ I.tm '' hatMissing' ξ (tau1Z ξ)) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_tauK_one_psi W,
    jordan_ae W] with ξ hR hR' hτ hτ' hJ I hF t ht
  obtain ⟨F⟩ := hF
  have h1 : (tauK (shiftSeq ξ 0) 1).isSome := by
    obtain ⟨n, hn⟩ := hτ 1
    rw [hn]; rfl
  obtain ⟨hex, hle, hset⟩ := mirror_rightInPath hR hR' I F hJ h1 hτ'
  have hX : t ∈ I.tm '' hatMissing' ξ (tau1Z ξ) ↔
      ∃ i, rightInPathPlane (Transport.Psi ξ) i (0, true) = some t := by
    rw [hatMissing', Set.image_union, I.image_betaLSet, I.image_betaVSet, ← hset]
    constructor
    · rintro (h | ⟨k, hk⟩)
      · exact h
      · exfalso
        obtain ⟨g1, -⟩ := geo_root hR.osc hR'.osc I h1 hτ'
        have hg : Glue (Transport.Psi ξ) (I.tm (tau1Z ξ), false) (0, true) :=
          (MirrorPlaneIso.quot_eq_iff_glue _ _ _).1 (leftOutPlane_vtx g1)
        rw [rightPathPlane_glue _ _ hg] at hk
        have := (hR'.sub 0).2.2.2.2.2 k t hk
        omega
    · exact fun h => Or.inl h
  filter_upwards [stage_stX_iff hR' hex hle ht] with a ha
  rw [ha, hX]

end BipolarBusemann

end
