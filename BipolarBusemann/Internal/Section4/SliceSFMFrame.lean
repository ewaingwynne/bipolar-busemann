module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceOuterBdy

/-!
# Slice structure (packet SS), round 3: the frame of a late stage

`SliceFrame`: the data of a late stage `K` used by the outer-face analysis: the arc `B` of the outer cycle from
`x_k` to `x_{k-1}` and a face colouring `hc` of the stage (constant on every face cycle, the outer cycle included)
which changes exactly across the edges of the closed curve `C = p[0, θ^-) ∪ q[0, θ) ∪ B`, is `0` on the outer
cycle and on the first edge of the common tail, and `1` on the faces of the region.

`slice_frame`: every late stage carries a frame (`slice_stage_outer_all`, `slice_bottom_arc2`, and the
creation-time induction `stage_new_face_color` for the value `0` on the outer cycle).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

open Classical in
/-- The frame of the slice in the stage `K` (see the module docstring). -/
structure SliceFrame (ζ : ℕ → Step) (p q : ℕ → ℕ) (θ : ℕ × ℕ) (x x' K : ℕ) (B : List ℕ)
    (hc : ℕ → ZMod 2) : Prop where
  sub : ∀ d ∈ B, d ∈ (stageN ζ K).outerCycle
  walk : Walk (stageN ζ K) x' B x
  ne : B ≠ []
  nodupB : B.Nodup
  vtB : ∀ d ∈ B, (stageN ζ K).vt d = x' ∨ ¬ HasOut ζ ((stageN ζ K).vt d)
  enB : ∀ d ∈ B, ∀ d' ∈ B, (stageN ζ K).en d = (stageN ζ K).en d' → d = d'
  enB_ne : ∀ d ∈ B, (stageN ζ K).en d ≠ x'
  flip : ∀ d < 2 * (stageN ζ K).E.length, hc d + hc (d ^^^ 1) =
    (if (∃ t < θ.1, p t = d / 2) ∨ (∃ t < θ.2, q t = d / 2) then 1 else 0) +
      (if d ∈ B then 1 else 0) + (if d ^^^ 1 ∈ B then 1 else 0)
  face : ∀ D D' : Fin (2 * (stageN ζ K).E.length), (phiOf (good_stageN ζ K)).SameCycle D D' →
    hc D.1 = hc D'.1
  outer0 : ∀ d ∈ (stageN ζ K).outerCycle, hc d = 0
  reg : ∀ f ∈ RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q),
    ∀ d, faceIdOfDart (stageN ζ K) d = some f → hc d = 1
  tail0 : hc (2 * p θ.1) = 0

open Classical in
/-- **Every late stage carries a frame.** -/
theorem slice_frame {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ}
    {x x' : ℕ} {p q : ℕ → ℕ} (hx : xk ζ (k - 1) = some x) (hx' : xk ζ k = some x')
    (hp : IsInfGeodesic X ζ x p) (hq : IsInfGeodesic X ζ x' q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2))
    (hd1 : ∀ s t, s < θ.1 → p s ≠ q t) (hd2 : ∀ s t, t < θ.2 → p s ≠ q t) :
    ∀ᶠ K in atTop, ∃ (B : List ℕ) (hc : ℕ → ZMod 2), SliceFrame ζ p q θ x x' K B hc ∧
      (0 < k → B = [2 * lamId ζ (eta ζ (k - 1).toNat) + 1]) ∧
      (k ≤ 0 → ∀ d ∈ B, ∃ e ∈ (stageN ζ K).LL, d = 2 * e + 1) := by
  have hfin := slice_region_finite hR hx hx' hp hq hθ hd1 hd2
  obtain ⟨Kb, hKb⟩ := slice_bottom_arc2 hR hx hx'
  obtain ⟨Kp, hKp⟩ := sliceGeod_stage_prefix hp θ.1
  obtain ⟨Kq, hKq⟩ := sliceGeod_stage_prefix hq θ.2
  set K0 := max Kb (max Kp Kq) with hK0
  have hexj : ∃ j, (stageN ζ K0).E.length ≤ p (θ.1 + j) := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun j => p (θ.1 + j)) := fun a b hab => by
      have := isInfGeodesic_injective hp hab; omega
    exact (Set.infinite_range_of_injective hinj)
      ((Set.finite_lt_nat (stageN ζ K0).E.length).subset (by rintro e ⟨i, rfl⟩; exact hno i))
  obtain ⟨j, hj⟩ := hexj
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
    fun d hd => ?_, fun D D' hDD => ?_, fun d hd => ?_, fun f hf d hd => ?_, ?_⟩, hEast, hWest⟩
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

end BipolarBusemann.Internal.Section4

end
