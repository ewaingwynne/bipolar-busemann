module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceRegionFinOuter

/-!
# Slice structure (packet SS), finiteness, part 4: `ae_slice_region_finite`

* `stage_new_face_color`: the creation-time induction.  Let `h` be a dart function of the stage `K` that changes
  only across edges of a stage `K0 ≤ K`, is constant on recorded faces, and such that `h + [· ∈ B]` is constant
  `= c0` on the outer cycle for a set `B` of darts of edges of the stage `K0`.  Then `h = c0` on every face
  created after the stage `K0`: the left side of its new active edge is the outer cycle or a face created later.
* `slice_region_subset_old`: every face of the region `Right(p) ∩ Left(q)` is created before a fixed stage (a
  face created later has `h = c0` and `h = 1`, while a late edge of the common tail gives `c0 = 0`).
* `slice_region_finite`, `ae_slice_region_finite`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- A dart of the face recorded by a face step, at any later stage. -/
theorem faceId_newFace_stage {ζ : ℕ → Step} {t x y K d : ℕ} (hz : ζ t = Step.face x y) (hK : t + 1 ≤ K)
    (hd : d ∈ faceCycle (newFace (stageN ζ t) x y)) :
    faceIdOfDart (stageN ζ K) d = some (lamId ζ (t + 1)) := by
  have hrl' := (stage_faces_prefix ζ hK).subset (newFace_mem hz)
  obtain ⟨lam, T, hl, -⟩ := facesShape_stageN ζ K _ hrl'
  have hF := newFace_head hz
  rw [hl] at hF
  simp only [List.head?_cons, Option.some.injEq] at hF
  subst hF
  exact faceIdOfDart_eq (good_stageN ζ K) (facesShape_stageN ζ K) hrl' hl hd

/-- A non-outer dart of a stage lies on the face recorded by a face step before the stage. -/
theorem dart_face_origin {ζ : ℕ → Step} {K d : ℕ} (hd : d < 2 * (stageN ζ K).E.length)
    (ho : d ∉ (stageN ζ K).outerCycle) :
    ∃ t x y, t < K ∧ ζ t = Step.face x y ∧ d ∈ faceCycle (newFace (stageN ζ t) x y) := by
  obtain ⟨rl, hrl, hmem⟩ := Emb.face_dart (good_stageN ζ K) hd ho
  obtain ⟨t, x, y, ht, hz, rfl⟩ := face_origin ζ K rl hrl
  exact ⟨t, x, y, ht, hz, hmem⟩

/-- An edge on the left boundary of the face recorded at the step `t` is an edge of the stage `t + 1`, older
than the new active edge. -/
theorem newFace_left_lt {ζ : ℕ → Step} {t x y e : ℕ} (hz : ζ t = Step.face x y)
    (he : e ∈ (newFace (stageN ζ t) x y).1) :
    e < (stageN ζ t).E.length + KState.fm (stageN ζ t) x := by
  rcases newFace_left he with h | h
  · have hm : e ∈ (stageN ζ t).UL := List.mem_of_mem_drop h
    have := (good_stageN ζ t).inv.wf.lt e (by simp [hm])
    omega
  · exact h.2

open Classical in
/-- **The creation-time induction.** -/
theorem stage_new_face_color {ζ : ℕ → Step} {K0 K : ℕ} {P : Set ℕ} {B : List ℕ} {h : ℕ → ZMod 2} {c0 : ZMod 2}
    (hP : ∀ e ∈ P, e < (stageN ζ K0).E.length)
    (hB : ∀ d ∈ B, d / 2 < (stageN ζ K0).E.length)
    (hcol : StageCol (stageN ζ K) (good_stageN ζ K) P h)
    (hout : ∀ d ∈ (stageN ζ K).outerCycle, h d + (if d ∈ B then 1 else 0) = c0) :
    ∀ t, K0 ≤ t → t < K → ∀ x y, ζ t = Step.face x y →
      ∀ d, faceIdOfDart (stageN ζ K) d = some (lamId ζ (t + 1)) → h d = c0 := by
  have main : ∀ g t, t + g + 1 = K → K0 ≤ t → ∀ x y, ζ t = Step.face x y →
      ∀ d, faceIdOfDart (stageN ζ K) d = some (lamId ζ (t + 1)) → h d = c0 := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro t htg hK0 x y hz d hd
      have hsh := facesShape_stageN ζ K
      have hlamR : lamId ζ (t + 1) ∈ (newFace (stageN ζ t) x y).2 :=
        List.mem_of_mem_head? (newFace_head hz)
      obtain ⟨-, hge⟩ := newFace_cr hz hlamR
      have hlamlt : lamId ζ (t + 1) < (stageN ζ K).E.length :=
        lt_of_lt_of_le (lamId_lt ζ _) (stageN_E_mono ζ (by omega))
      have hK0t : (stageN ζ K0).E.length ≤ (stageN ζ t).E.length := stageN_E_mono ζ hK0
      have h1 : faceIdOfDart (stageN ζ K) (2 * lamId ζ (t + 1) + 1) = some (lamId ζ (t + 1)) :=
        faceId_newFace_stage hz (by omega) (mem_faceCycle.mpr (Or.inr ⟨_, hlamR, rfl⟩))
      rw [hcol.faceId hsh hd h1]
      have hfl := hcol.flip (2 * lamId ζ (t + 1)) (by omega) (by
        rw [show 2 * lamId ζ (t + 1) / 2 = lamId ζ (t + 1) by omega]
        intro hh; have := hP _ hh; omega)
      rw [xor1_even] at hfl
      rw [hfl]
      by_cases ho : 2 * lamId ζ (t + 1) ∈ (stageN ζ K).outerCycle
      · have := hout _ ho
        rw [ite_eq_right (fun hh => by
          have := hB _ hh
          rw [show 2 * lamId ζ (t + 1) / 2 = lamId ζ (t + 1) by omega] at this; omega), add_zero] at this
        exact this
      · obtain ⟨t', x', y', ht', hz', hmem⟩ := dart_face_origin (by omega) ho
        have hleft : lamId ζ (t + 1) ∈ (newFace (stageN ζ t') x' y').1 := by
          rcases mem_faceCycle.mp hmem with ⟨a, ha, he⟩ | ⟨b, -, he⟩
          · rw [show lamId ζ (t + 1) = a by omega]; exact ha
          · omega
        have hlt' := newFace_left_lt hz' hleft
        have hlen' := len_face hz'
        have htt : t < t' := by
          by_contra hh
          rcases Nat.lt_or_ge t' t with h3 | h3
          · have := stageN_E_mono ζ (show t' + 1 ≤ t by omega); omega
          · have : t' = t := by omega
            subst this
            rw [hz] at hz'
            obtain ⟨rfl, rfl⟩ := Step.face.inj hz'
            omega
        exact ih (K - t' - 1) (by omega) t' (by omega) (by omega) x' y' hz' _
          (faceId_newFace_stage hz' (by omega) hmem)
  intro t hK0 htK x y hz d hd
  exact main (K - t - 1) t (by omega) hK0 x y hz d hd

/-- A face on a side of a path is a face of some edge. -/
theorem sideFace_origin {ζ : ℕ → Step} {P : Set ℕ} {f : ℕ}
    (hf : f ∈ RightFacesHalf ζ P) : ∃ e s, faceSideHalf ζ e s = some f := by
  obtain ⟨e, -, f₀, hf₀, hr⟩ := hf
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hstep⟩
  · exact ⟨e, _, hf₀⟩
  · rcases hstep with ⟨e', -, -, h2⟩ | ⟨e', -, h1, -⟩
    · exact ⟨e', _, h2⟩
    · exact ⟨e', _, h1⟩

open Classical in
/-- **Every face of the slice region is created before a fixed stage.** -/
theorem slice_region_subset_old {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) :
    ∃ K0, ∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
      ∃ t < K0, f = lamId ζ (t + 1) := by
  obtain ⟨Kb, hKb⟩ := slice_bottom_arc hR hx hx'
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hp θ.1
  obtain ⟨Kq, hKq⟩ := sliceGeod_stage_prefix hq θ.2
  refine ⟨max Kb (max Kp Kq), fun f hf => ?_⟩
  set K0 := max Kb (max Kp Kq) with hK0
  obtain ⟨e, s, hes⟩ := sideFace_origin hf.1
  obtain ⟨t, x₀, y₀, hz, rfl, -⟩ := faceSide_origin ζ hes
  by_contra hcon
  have htK0 : K0 ≤ t := by
    by_contra hh
    exact hcon ⟨t, by omega, rfl⟩
  -- a late edge of the common tail
  have hexj : ∃ j, (stageN ζ K0).E.length ≤ p (θ.1 + j) := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun j => p (θ.1 + j)) := fun a b hab => by
      have := isInfGeodesic_injective hp hab; omega
    exact (Set.infinite_range_of_injective hinj)
      ((Set.finite_lt_nat (stageN ζ K0).E.length).subset (by rintro e ⟨i, rfl⟩; exact hno i))
  obtain ⟨j, hj⟩ := hexj
  obtain ⟨K1, hK1⟩ := sliceGeod_stage_prefix hp (θ.1 + j)
  obtain ⟨K, hK, hKge⟩ := ((slice_stage_outer hR hx hx' hp hq hθ hd1 hd2 hf j).and
    (eventually_ge_atTop (max (max K0 K1) (t + 1)))).exists
  have hKK0 : K0 ≤ K := by omega
  obtain ⟨Pre, B, Post, hO, hwB, hneB, holdB, hvtB⟩ := hKb K (by omega)
  obtain ⟨h, hP1, hPface, hPout, hPf, hPtail⟩ := hK Pre B Post hO hwB hneB hvtB
  have hs := good_stageN ζ K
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
  -- the constant on the outer cycle
  have ho0 := active_dart_mem hs
  have ho0lt : 2 * (stageN ζ K).active < 2 * (stageN ζ K).E.length :=
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) ho0
  have hout : ∀ d ∈ (stageN ζ K).outerCycle, h d + (if d ∈ B then 1 else 0) =
      h (2 * (stageN ζ K).active) + (if 2 * (stageN ζ K).active ∈ B then 1 else 0) := by
    intro d hd
    have hdlt := CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) hd
    exact hPout ⟨d, hdlt⟩ ⟨_, ho0lt⟩ hd ho0
  have hTI := stage_new_face_color hseg hB0 hcol hout
  -- the face `f` has the colour `1`
  have hlamR : lamId ζ (t + 1) ∈ (newFace (stageN ζ t) x₀ y₀).2 :=
    List.mem_of_mem_head? (newFace_head hz)
  have hfd : faceIdOfDart (stageN ζ K) (2 * lamId ζ (t + 1) + 1) = some (lamId ζ (t + 1)) :=
    faceId_newFace_stage hz (by omega) (mem_faceCycle.mpr (Or.inr ⟨_, hlamR, rfl⟩))
  have hc1 := hTI t htK0 (by omega) x₀ y₀ hz _ hfd
  rw [hPf _ hfd] at hc1
  -- the late tail edge has the colour `0`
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
  rw [hc0] at hc1
  exact absurd hc1 (by decide)

/-- **The slice region is finite** (deterministic form). -/
theorem slice_region_finite {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) :
    (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)).Finite := by
  obtain ⟨K0, hK0⟩ := slice_region_subset_old hR hx hx' hp hq hθ hd1 hd2
  refine ((Set.finite_lt_nat K0).image (fun t => lamId ζ (t + 1))).subset ?_
  intro f hf
  obtain ⟨t, ht, rfl⟩ := hK0 f hf
  exact ⟨t, ht, rfl⟩

/-- **`ae_slice_region_finite`.**  Almost surely the region between the q-most geodesics from `x_{k-1}` and
`x_k` is finite. -/
theorem ae_slice_region_finite (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)).Finite := by
  filter_upwards [Internal.LocalLimit.Exhaust.ae_oscZ W, ae_segments_edge_disjoint W X left,
    ae_thetaX_isSome W X left] with ξ hO hdis hθs k p q hp hq
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  obtain ⟨θ, hθ'⟩ := Option.isSome_iff_exists.1 (hθs k)
  unfold thetaX at hθ'
  rw [hp, Option.bind_some, hq, Option.bind_some] at hθ'
  obtain ⟨hd1, hd2⟩ := hdis k p q θ hp hq hθ'
  exact slice_region_finite (hR_of_oscZ hO) hx hx' hpq.1 hqq.1 (coalescence_spec hθ').1 hd1 hd2

end BipolarBusemann.Internal.Section4

end
