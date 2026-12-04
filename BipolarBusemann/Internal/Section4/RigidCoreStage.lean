module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreArc
public import BipolarBusemann.Internal.Section4.SliceOuterLate

/-!
# Rigidity core (packet RIGID-CORE), part 3: stage facts for the outer arcs

Single-walk stage facts towards `ArcFacts` (the hypothesis of `segArcCoreOn_arcFacts`):

* `stageNext_of_rot`: a rotation step of the stage that lands on a dart of `D` is a first return to `D`;
* `rot_of_outer_next`: if `d'` is the only dart of the outer cycle starting at the end of the outer dart `d`,
  then `rot d' = d xor 1` (the two darts are consecutive on the outer cycle);
* `stageNext_outer_next`: hence `d xor 1` is the first return to `D` from `d'`, for `d / 2 ∈ D`;
* `west_outer_unique`: **the outer corner at a western boundary vertex**: in all late stages the only dart of
  the outer cycle starting at `westVtx ζ a` is the reverse dart of the `a`-th lower-left edge (the western
  analogue of `east_outer_unique`);
* `walk_en_vt`, `arc_step_of_unique`: the clause `step` of `ArcR`/`ArcL` for an arc all of whose inner
  vertices have a unique outer dart.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation

/-- A rotation step of the stage that lands on a dart of `D` is a first return to `D`. -/
theorem stageNext_of_rot {s : KState} (hs : Good s) {D : Set ℕ} (w : Fin (2 * s.E.length)) {u : ℕ}
    (h : ((kmapCM s hs).rot w).1 = u) (hu : u / 2 ∈ D) : StageNext s D w.1 u := by
  refine ⟨1, Nat.one_pos, ?_, ?_, hu, fun j hj hj1 => absurd hj1 (by omega)⟩
  · have := rotIter_eq_pow_bh3 hs 1 w
    rw [pow_one] at this
    rw [this, h]
  · rw [← h]; exact ((kmapCM s hs).rot w).2

theorem vt_xor_one_eq_en (s : KState) (d : ℕ) : s.vt (d ^^^ 1) = s.en d := by
  rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
  · rw [xor1_even, vt_bwd, en_fwd]
  · rw [xor1_odd, vt_fwd, en_bwd]

/-- If `d'` is the only dart of the outer cycle starting at the end of the outer dart `d`, the rotation maps
`d'` to the reverse of `d`. -/
theorem rot_of_outer_next {s : KState} (hs : Good s) {d d' : ℕ} (hd : d ∈ s.outerCycle)
    (hlt : d < 2 * s.E.length) (hlt' : d' < 2 * s.E.length)
    (hU : ∀ g ∈ s.outerCycle, s.vt g = s.en d → g = d') :
    ((kmapCM s hs).rot ⟨d', hlt'⟩).1 = d ^^^ 1 := by
  have hphi : phiOf hs ⟨d, hlt⟩ = (kmapCM s hs).rot⁻¹ ⟨d ^^^ 1, xor1_lt hlt⟩ := by
    have := phi_xor_eq_rot_inv hs ⟨d ^^^ 1, xor1_lt hlt⟩
    simpa only [xor1_xor1] using this
  have hmem : (phiOf hs ⟨d, hlt⟩).1 ∈ s.outerCycle :=
    CycPart.mem_of_sameCycle hs.perm (outerCycle_mem_cycles _) hd
      (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
  have hvt : s.vt (phiOf hs ⟨d, hlt⟩).1 = s.en d := hs.vt_phi ⟨d, hlt⟩
  have h2 := hU _ hmem hvt
  have h3 : (kmapCM s hs).rot⁻¹ ⟨d ^^^ 1, xor1_lt hlt⟩ = ⟨d', hlt'⟩ := by
    rw [← hphi]; exact Fin.ext h2
  rw [← h3]
  simp

/-- The reverse of the outer dart `d` is the first return to `D` from the unique outer dart `d'` starting
at the end of `d`. -/
theorem stageNext_outer_next {s : KState} (hs : Good s) {D : Set ℕ} {d d' : ℕ}
    (hd : d ∈ s.outerCycle) (hlt : d < 2 * s.E.length) (hlt' : d' < 2 * s.E.length)
    (hU : ∀ g ∈ s.outerCycle, s.vt g = s.en d → g = d') (hD : d / 2 ∈ D) :
    StageNext s D d' (d ^^^ 1) :=
  stageNext_of_rot hs ⟨d', hlt'⟩ (rot_of_outer_next hs hd hlt hlt' hU) (by rw [xor1_div]; exact hD)

/-- A western boundary vertex is a vertex of some stage. -/
theorem westVtx_lt_nv {ζ : ℕ → Step} {a v : ℕ} (hv : westVtx ζ a = some v) :
    ∃ k0, v < (stageN ζ k0).nv := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [westVtx] at hv
    exact ⟨0, by rw [← Option.some.inj hv]; exact endId_lt_nv ζ 0⟩
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [westVtx] at hv
    obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp hv
    unfold llEntry at he
    obtain ⟨K, hK⟩ := (evLim_some_ev he).exists
    have hmem : e ∈ (stageN ζ K).LL := by
      have := List.mem_of_getElem? hK
      exact List.mem_reverse.mp this
    have helt : e < (stageN ζ K).E.length := (good_stageN ζ K).inv.wf.lt _ (by simp [hmem])
    have htail := Option.some.inj ((edgeEnd_tail_eq ζ helt).symm.trans hev)
    exact ⟨K, by rw [← htail]; exact ((good_stageN ζ K).inv.wf.edge_lt helt).1⟩

/-- **The outer corner at a western boundary vertex.**  In all late stages the only dart of the outer cycle
starting at `westVtx ζ a` is the reverse dart of the `a`-th lower-left edge. -/
theorem west_outer_unique {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR' : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {a v : ℕ}
    (hv : westVtx ζ a = some v) :
    ∀ᶠ K in atTop, ∀ d ∈ (stageN ζ K).outerCycle, (stageN ζ K).vt d = v →
      ∃ h : a < (stageN ζ K).LL.reverse.length, d = 2 * (stageN ζ K).LL.reverse[a] + 1 := by
  obtain ⟨k0, hlt⟩ := westVtx_lt_nv hv
  obtain ⟨kf, hfz⟩ := p41_exists_fz ζ hL hR' hlt
  filter_upwards [eventually_ge_atTop kf] with K hK d hd hvd
  have hfzK := p41_fz_stageN ζ hK hfz
  rcases mem_outerCycle_iff.mp hd with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [vt_fwd] at hvd
    exact absurd (Or.inl ⟨b, hb, Or.inl hvd⟩) hfzK.2
  · rw [vt_fwd] at hvd
    exact absurd (Or.inr (Or.inl ⟨b, hb, Or.inl hvd⟩)) hfzK.2
  · exfalso
    rw [vt_bwd] at hvd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hent := lrEntry_eq ζ hi
    rw [lrEntry_eta hR i] at hent
    have hb' : (stageN ζ K).LR[i] = lamId ζ (eta ζ i) := (Option.some.inj hent).symm
    obtain ⟨-, -, h3⟩ := t17_edge hR i
    have helt : lamId ζ (eta ζ i) < (stageN ζ K).E.length := by
      rw [← hb']; exact (good_stageN ζ K).inv.wf.lt _ (by simp [List.getElem_mem hi])
    have hhead := Option.some.inj ((edgeEnd_head_eq ζ helt).symm.trans h3)
    rw [hb', hhead] at hvd
    have hx := t17_xk_nat hR (i + 1)
    rw [Nat.cast_add, Nat.cast_one, hvd] at hx
    exact westVtx_ne_east hR i hx hv
  · have hb' : b ∈ (stageN ζ K).LL.reverse := List.mem_reverse.mpr hb
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hb'
    have := ll_dart_vt (ζ := ζ) (K := K) hp
    rw [hvd] at this
    have hpa : p = a := westVtx_inj this hv
    subst hpa
    exact ⟨hp, rfl⟩

/-- Consecutive darts of a walk share a vertex. -/
theorem walk_en_vt {s : KState} {a b : ℕ} {l : List ℕ} (hw : Walk s a l b) :
    ∀ i (h : i + 1 < l.length), s.en l[i] = s.vt l[i + 1] := by
  induction hw with
  | nil => intro i h; simp at h
  | cons hv hw' ih =>
    intro i h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · cases hw' with
      | nil => simp at h
      | cons hv' _ => simpa using hv'.symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simpa using ih j (by simpa using h)

/-- **The clause `step` for an arc whose inner vertices have a unique outer dart.** -/
theorem arc_step_of_unique {X : XDPKind} {ζ : ℕ → Step} {p q : ℕ → ℕ} {θ : ℕ × ℕ} {x x' K : ℕ}
    {B : List ℕ} {hc : ℕ → ZMod 2} (L : SliceLate X ζ p q θ x x' K B hc) {D : Set ℕ}
    (hD : ∀ b ∈ B, b / 2 ∈ D)
    (hU : ∀ i (h : i + 1 < B.length), ∀ g ∈ (stageN ζ K).outerCycle,
      (stageN ζ K).vt g = (stageN ζ K).vt B[i + 1] → g = B[i + 1]) :
    ∀ i (h : i + 1 < B.length), StageNext (stageN ζ K) D B[i + 1] (B[i] ^^^ 1) := by
  intro i h
  have hs := good_stageN ζ K
  have hlt : ∀ b ∈ B, b < 2 * (stageN ζ K).E.length := fun b hb =>
    CycPart.lt_of_cyc hs.perm (outerCycle_mem_cycles _) (L.F.sub b hb)
  refine stageNext_outer_next hs (L.F.sub _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
    (hlt _ (List.getElem_mem h)) (fun g hg hvg => hU i h g hg ?_) (hD _ (List.getElem_mem _))
  rw [hvg]; exact walk_en_vt L.F.walk i h

end BipolarBusemann.Internal.Section4

end
