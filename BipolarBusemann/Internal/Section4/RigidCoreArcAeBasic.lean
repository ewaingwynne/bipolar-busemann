module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreStage
public import BipolarBusemann.Internal.Section4.BallDetBetaFace
public import BipolarBusemann.Internal.Section4.CoalMain

/-!
# Rigidity core (packet RIGID-CORE), round 2, part 1: basic stage facts for `ae_arcFacts`

* `isInfGeodesic_head_ne_start`, `geod_dart_at_start`: the only dart of an edge of an infinite geodesic from `x`
  that starts at `x` is the forward dart of its first edge;
* `rtg_of_rotIter`: a dart of `D` on the rotation orbit of `d` is reached from `d` by first returns to `D`;
* `stageNext_vt`, `rtg_vt`: first returns stay at the same vertex;
* `hasOut_of_stage_edge`: a present edge of a stage gives `HasOut` at its tail;
* `LL_right_none`: the right side of a lower-left edge is the external face of `M_{0,∞}`;
* `outer_frozen_odd`: an outer dart of a stage with an end at a frozen vertex is the reverse dart of an edge
  with the external face on its right;
* `OuterOne ζ K v`: `v` is frozen at the stage `K` and at most one outer dart starts at `v`;
  `eventually_outerOne_west`, `eventually_outerOne_xk`: it holds at all late stages for the western boundary
  vertices and for the vertices `x_k`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- No edge of an infinite geodesic from `x` ends at `x`. -/
theorem isInfGeodesic_head_ne_start {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (i : ℕ) : edgeEnd ζ (p i) true ≠ some x := by
  intro h
  obtain ⟨t, ht0, htl, hhd, hpath⟩ := path_along hp
  obtain ⟨r, -⟩ := hpath i
  have hi1 : t (i + 1) = x := Option.some.inj ((hhd i).symm.trans h)
  exact t17_no_cycle (x := hpOf ζ x) (y := hpOf ζ (t (i + 1))) (by rw [hi1]) r
    (⟨p i, (hp.2.1 i).1, htl i, hhd i⟩ : hpOf ζ (t i) ⟶ hpOf ζ (t (i + 1))) Quiver.Path.nil

/-- The only dart of an edge of an infinite geodesic from `x` that starts at `x` is `2 * p 0`. -/
theorem geod_dart_at_start {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {K E t : ℕ} (hE : E < 2 * (stageN ζ K).E.length)
    (hEt : E / 2 = p t) (hv : (stageN ζ K).vt E = x) : E = 2 * p 0 := by
  have he : p t < (stageN ζ K).E.length := by omega
  rcases Nat.even_or_odd' E with ⟨c, rfl | rfl⟩
  · have hc : c = p t := by omega
    subst hc
    rw [vt_fwd] at hv
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rfl
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have h1 := (hp.2.1 s).2
      rw [edgeEnd_tail_eq ζ he, hv] at h1
      exact absurd h1 (isInfGeodesic_head_ne_start hp s)
  · have hc : c = p t := by omega
    subst hc
    rw [vt_bwd] at hv
    have h1 := edgeEnd_head_eq ζ he
    rw [hv] at h1
    exact absurd h1 (isInfGeodesic_head_ne_start hp t)

/-- A dart of `D` on the rotation orbit of `d` is reached from `d` by first returns to `D`. -/
theorem rtg_of_rotIter {s : KState} {D : Set ℕ} : ∀ (t d z : ℕ), s.rotIter? t d = some z →
    (z < 2 * s.E.length ∧ z / 2 ∈ D) → ReflTransGen (StageNext s D) d z := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro d z hz hzD
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : s.rotIter? 0 d = some d := rfl
      rw [this] at hz
      rw [Option.some.inj hz]
    · classical
      have hex : ∃ j, 0 < j ∧ ∃ y, s.rotIter? j d = some y ∧ (y < 2 * s.E.length ∧ y / 2 ∈ D) :=
        ⟨t, ht, z, hz, hzD⟩
      obtain ⟨hj0, y0, hy0, hy0D⟩ := Nat.find_spec hex
      have hjt : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht, z, hz, hzD⟩
      have hnext : StageNext s D d y0 :=
        ⟨Nat.find hex, hj0, hy0, hy0D.1, hy0D.2, fun j hj hjj z' hz' hz'D =>
          Nat.find_min hex hjj ⟨hj, z', hz', hz'D⟩⟩
      obtain ⟨t', ht'⟩ : ∃ t', t = Nat.find hex + t' := ⟨t - Nat.find hex, by omega⟩
      rw [ht', KState.rotIter_add, hy0] at hz
      simp only [Option.bind_some] at hz
      exact ReflTransGen.head hnext (ih t' (by omega) y0 z hz hzD)

/-- A first return stays at the same vertex. -/
theorem stageNext_vt {s : KState} (hs : Good s) {D : Set ℕ} {d y : ℕ} (hd : d < 2 * s.E.length)
    (h : StageNext s D d y) : s.vt y = s.vt d := by
  obtain ⟨m, -, hr, -⟩ := h
  rw [rotIter_eq_pow_bh3 hs m ⟨d, hd⟩] at hr
  rw [← Option.some.inj hr]
  exact vt_rot_pow hs ⟨d, hd⟩ m

theorem rtg_vt {s : KState} (hs : Good s) {D : Set ℕ} {d y : ℕ} (hd : d < 2 * s.E.length)
    (h : ReflTransGen (StageNext s D) d y) : y < 2 * s.E.length ∧ s.vt y = s.vt d := by
  induction h with
  | refl => exact ⟨hd, rfl⟩
  | tail _ hstep ih =>
    have hlt := hstep
    obtain ⟨m, -, -, hlt, -⟩ := hlt
    exact ⟨hlt, (stageNext_vt hs ih.1 hstep).trans ih.2⟩

/-- A present edge of a stage gives `HasOut` at its tail. -/
theorem hasOut_of_stage_edge {ζ : ℕ → Step} {K e : ℕ} (he : e < (stageN ζ K).E.length)
    (hm : ((stageN ζ K).edge e).missing = false) : HasOut ζ ((stageN ζ K).edge e).tail :=
  hasOut_of_tail ((isActiveEdge_iff ζ e).2 ⟨K, he, hm⟩) (edgeEnd_tail_eq ζ he)

/-- The right side of a lower-left edge is the external face of `M_{0,∞}`. -/
theorem LL_right_none {ζ : ℕ → Step} {m a : ℕ} (ha : a ∈ (stageN ζ m).LL) :
    faceSideHalf ζ a true = none := by
  unfold faceSideHalf
  apply evLim_eq_none
  filter_upwards [eventually_ge_atTop m] with k hk
  have hak : a ∈ (stageN ζ k).LL := (lemma_2_7_mono_LL ζ hk).subset ha
  have hO : 2 * a + 1 ∈ (stageN ζ k).outerCycle :=
    mem_outerCycle_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, hak, rfl⟩)))
  cases h : faceIdOfDart (stageN ζ k) (2 * a + if true = true then 1 else 0) with
  | none => rfl
  | some f =>
    simp only [ite_true] at h
    exact absurd hO (faceId_dart (good_stageN ζ k) h).2

/-- An outer dart of a stage with an end at a frozen vertex is the reverse dart of an edge with the external
face of `M_{0,∞}` on its right. -/
theorem outer_frozen_odd {ζ : ℕ → Step} {K v g : ℕ} (hfz : p41Fz (stageN ζ K) v)
    (hg : g ∈ (stageN ζ K).outerCycle) (hv : (stageN ζ K).vt g = v ∨ (stageN ζ K).en g = v) :
    g % 2 = 1 ∧ faceSideHalf ζ (g / 2) true = none := by
  rcases mem_outerCycle_iff.mp hg with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [vt_fwd, en_fwd] at hv
    exact absurd (Or.inl ⟨b, hb, hv⟩) hfz.2
  · rw [vt_fwd, en_fwd] at hv
    exact absurd (Or.inr (Or.inl ⟨b, hb, hv⟩)) hfz.2
  · refine ⟨by omega, ?_⟩
    rw [show (2 * b + 1) / 2 = b by omega]
    exact LR_right_none hb
  · refine ⟨by omega, ?_⟩
    rw [show (2 * b + 1) / 2 = b by omega]
    exact LL_right_none hb

/-- `v` is frozen at the stage `K` and at most one outer dart of the stage starts at `v`. -/
def OuterOne (ζ : ℕ → Step) (K v : ℕ) : Prop :=
  p41Fz (stageN ζ K) v ∧ ∀ g ∈ (stageN ζ K).outerCycle, ∀ g' ∈ (stageN ζ K).outerCycle,
    (stageN ζ K).vt g = v → (stageN ζ K).vt g' = v → g = g'

/-- **Outer uniqueness at a western boundary vertex**, at all late stages. -/
theorem eventually_outerOne_west {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {a v : ℕ}
    (hv : westVtx ζ a = some v) : ∀ᶠ K in atTop, OuterOne ζ K v := by
  obtain ⟨k0, hlt⟩ := westVtx_lt_nv hv
  obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
  filter_upwards [eventually_ge_atTop kf, west_outer_unique hL hR' hR hv] with K hK hU
  refine ⟨p41_fz_stageN ζ hK hfz, fun g hg g' hg' h h' => ?_⟩
  obtain ⟨_, e1⟩ := hU g hg h
  obtain ⟨_, e2⟩ := hU g' hg' h'
  rw [e1, e2]

/-- **Outer uniqueness at the boundary vertices `x_k`**, at all late stages. -/
theorem eventually_outerOne_xk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {k : ℤ} {v : ℕ}
    (hx : xk ζ k = some v) : ∀ᶠ K in atTop, OuterOne ζ K v := by
  rcases lt_or_ge 0 k with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨hlt, -⟩ := east_vertex_id hR j hx
    obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
    filter_upwards [eventually_ge_atTop kf, east_outer_unique hL hR' hR j hx] with K hK hU
    refine ⟨p41_fz_stageN ζ hK hfz, fun g hg g' hg' h h' => ?_⟩
    rw [hU g hg h, hU g' hg' h']
  · unfold xk at hx
    rw [ite_eq_right (by omega)] at hx
    obtain ⟨t, -, -, hv⟩ := xWest_spec hx
    exact eventually_outerOne_west hL hR' hR hv

end BipolarBusemann.Internal.Section4

end
