module

public import Mathlib
public import BipolarBusemann.Internal.Quadrant.InfGeodAssemble
public import BipolarBusemann.Internal.Infinite.StageSel
public import BipolarBusemann.Frozen.Infinite.rightPathHalf
public import BipolarBusemann.Frozen.Infinite.leftPathHalf

/-!
# From the local selector rule to the barrier link (packet G4c, part 6)

For a selector `sel : ℕ → Option ℕ` (the rightmost or leftmost outgoing edge of the half-plane map) with
iterated path `path`, a directed dart path `R` of a bead from `xv` to the sink whose darts are selected,
`sel (vid (tail r)) = some (eid r)`, has the property that the old edges (`< m + 1`) of the
iterated path from `vid xv` are exactly the edges of `R` (`path_old_iff`).  The edges of the iterated
path after the sink are never old, by the cut property.
-/

@[expose] public section

noncomputable section

open scoped Classical

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

namespace BipolarBusemann.Internal.Quadrant

open BipolarBusemann BipolarBusemann.FinGeod BipolarBusemann.CutGlue

variable {ζ : ℕ → Step}

/-- An edge selected at a vertex by the (eventual value of the) stage selector is an active edge starting
there. -/
theorem selHalf_spec {f : KState → ℕ → Option ℕ} (hf : SelFn f) (ζ : ℕ → Step) {v e : ℕ}
    (h : evLim (fun k => f (stageN ζ k) v) = some e) :
    IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v := by
  obtain ⟨k, hk⟩ := (Filter.eventually_atTop.mp (evLim_eventually_of_eq_some h))
  have hk' := hk k le_rfl
  have hpres := sel_present hf hk'
  have key : ∀ P : KState → ℕ → Bool, KState.pickE (((stageN ζ k).outDarts v).filter (P (stageN ζ k))) =
      some e → edgeEnd ζ e false = some v := by
    intro P hP
    obtain ⟨d, hd, hde⟩ := pickE_some hP
    rw [List.mem_filter] at hd
    obtain ⟨hlt, hp, hvt⟩ := KState.mem_outDarts.mp hd.1
    have hpe := (KState.presentFwd_iff hlt).mp hp
    have hev : d % 2 = 0 := hpe.1
    have : (stageN ζ k).vt d = ((stageN ζ k).edge e).tail := by
      unfold KState.vt
      rw [hde, if_pos hev]
    rw [edgeEnd_tail_eq ζ hpres.1, ← this, hvt]
  refine ⟨(isActiveEdge_iff ζ e).mpr ⟨k, hpres⟩, ?_⟩
  rcases hf with rfl | rfl
  · exact key (fun T d => T.isLeftOut d) hk'
  · exact key (fun T d => T.isRightOut d) hk'

theorem rightOutHalf_spec (ζ : ℕ → Step) {v e : ℕ} (h : rightOutHalf ζ v = some e) :
    IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v :=
  selHalf_spec (f := KState.rightOut) (Or.inr rfl) ζ h

theorem leftOutHalf_spec (ζ : ℕ → Step) {v e : ℕ} (h : leftOutHalf ζ v = some e) :
    IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v :=
  selHalf_spec (f := KState.leftOut) (Or.inl rfl) ζ h

section Generic

variable (sel : ℕ → Option ℕ) (path : ℕ → ℕ → Option ℕ)
  (hsel : ∀ v e, sel v = some e → IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v)
  (hp0 : ∀ v, path 0 v = sel v)
  (hps : ∀ n v, path (n + 1) v = (sel v).bind fun e => (edgeEnd ζ e true).bind fun w => path n w)

include hsel hp0 hps

/-- The iterated selector path is a path of the quadrant quiver. -/
theorem path_quiver : ∀ (j v e : ℕ), path j v = some e →
    ∃ (w : ℕ) (q : Quiver.Path (hpOf ζ v) (hpOf ζ w)), q.length = j + 1 ∧ edgeEnd ζ e true = some w := by
  intro j
  induction j with
  | zero =>
    intro v e h
    rw [hp0] at h
    obtain ⟨hact, ht⟩ := hsel v e h
    obtain ⟨k, hk, -⟩ := (isActiveEdge_iff ζ e).mp hact
    refine ⟨_, Quiver.Hom.toPath (⟨e, hact, ht, edgeEnd_head_eq ζ hk⟩ : hpOf ζ v ⟶ hpOf ζ _), by simp,
      edgeEnd_head_eq ζ hk⟩
  | succ j ih =>
    intro v e h
    rw [hps] at h
    obtain ⟨e1, he1, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w1, hw1, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨hact, ht⟩ := hsel v e1 he1
    obtain ⟨w, q, hq, hw⟩ := ih w1 e h2
    refine ⟨w, (Quiver.Hom.toPath (⟨e1, hact, ht, hw1⟩ : hpOf ζ v ⟶ hpOf ζ w1)).comp q, ?_, hw⟩
    simp [Quiver.Path.length_comp, hq]; omega

section Follow

variable {m : ℕ} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (hA : ζ ∈ quadA (m + 1)) (hB : ζ ∈ quadB (m + 1))
  {N : ℕ} {M : DirectedMapWithMissing (Fin N)} (hb : IsBipolar M) (K : KIso (stageN ζ m) M)

include hsel hp0 hps hL hA

/-- Following a path of selected darts. -/
theorem path_follow {tv : MapVertex M} :
    ∀ (R : List (Fin N)) (u : MapVertex M), IsDartPathFromTo M u tv R →
      (∀ r ∈ R, sel (vid (KState.good_stageN ζ m) K (dartTailVertex M r)) = some (eid K r)) →
      (∀ k (hk : k < R.length), path k (vid (KState.good_stageN ζ m) K u) = some (eid K R[k])) ∧
      ∀ j, path (R.length + j) (vid (KState.good_stageN ζ m) K u) =
        path j (vid (KState.good_stageN ζ m) K tv) := by
  intro R
  induction R with
  | nil =>
    intro u hR _
    have hu : u = tv := hR.2.2.2 rfl
    subst hu
    exact ⟨fun k hk => by simp at hk, fun j => by simp⟩
  | cons r R' ih =>
    intro u hR hloc
    have hR2 : IsDartPathFromTo M u tv ([r] ++ R') := hR
    obtain ⟨v, h1, h2⟩ := (isDartPathFromTo_append_iff u tv [r] R').mp hR2
    have hu : dartTailVertex M r = u := h1.2.1 r (by simp)
    have hv : dartHeadVertex M r = v := h1.2.2.1 r (by simp)
    have hrd := hR.1.1 r (by simp)
    have hsr : sel (vid (KState.good_stageN ζ m) K u) = some (eid K r) := by
      rw [← hu]; exact hloc r (by simp)
    have hend : edgeEnd ζ (eid K r) true = some (vid (KState.good_stageN ζ m) K v) := by
      rw [← hv]; exact (dart_ends hL hA K hrd.1 hrd.2).2.2
    obtain ⟨ihk, ihj⟩ := ih v h2 (fun r' hr' => hloc r' (by simp [hr']))
    have hstep : ∀ n, path (n + 1) (vid (KState.good_stageN ζ m) K u) =
        path n (vid (KState.good_stageN ζ m) K v) := by
      intro n
      rw [hps, hsr]
      simp [hend]
    refine ⟨fun k hk => ?_, fun j => ?_⟩
    · cases k with
      | zero => rw [hp0, hsr]; simp
      | succ k =>
        rw [hstep]
        have := ihk k (by simpa using hk)
        simpa using this
    · have : (r :: R').length + j = (R'.length + j) + 1 := by simp; omega
      rw [this, hstep, ihj]

include hB

/-- **Old edges of the selector path.**  If the darts of the dart path `R` from `xv` to the sink are
selected at their tails, then the old edges of the iterated path from `x = vid xv` are exactly those of `R`. -/
theorem path_old_iff {x : ℕ} {xv tv : MapVertex M}
    (hxv : vid (KState.good_stageN ζ m) K xv = x) (htv : IsSinkV M tv) {R : List (Fin N)}
    (hR : IsDartPathFromTo M xv tv R)
    (hloc : ∀ r ∈ R, sel (vid (KState.good_stageN ζ m) K (dartTailVertex M r)) = some (eid K r)) :
    ∀ e, e < m + 1 → ((∃ n, path n x = some e) ↔ ∃ d ∈ R, eid K d = e) := by
  intro e he
  obtain ⟨hfk, hfj⟩ := path_follow sel path hsel hp0 hps hL hA K R xv hR hloc
  have hc : vid (KState.good_stageN ζ m) K tv = endId ζ (m + 1) false :=
    (isSinkV_iff_vid hL hA K tv).mp htv
  constructor
  · rintro ⟨n, hn⟩
    by_cases hlt : n < R.length
    · refine ⟨R[n], List.getElem_mem hlt, ?_⟩
      rw [← hxv, hfk n hlt] at hn
      exact Option.some.inj hn
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, n = R.length + j := ⟨n - R.length, by omega⟩
      rw [← hxv, hfj] at hn
      obtain ⟨w, q, hq, hw⟩ := path_quiver sel path hsel hp0 hps j _ e hn
      have hel : e < (stageN ζ m).E.length := by rw [E_length_at_cut hL hA]; exact he
      have hwN : w < (stageN ζ m).nv := by
        have := Option.some.inj ((edgeEnd_head_eq ζ hel).symm.trans hw)
        rw [← this]; exact ((inv_stageN ζ m).wf.edge_lt hel).2
      obtain ⟨q'⟩ := reach_cut hL hA hB hwN
      have key : ∀ q : Quiver.Path (hpOf ζ (vid (KState.good_stageN ζ m) K tv)) (hpOf ζ w),
          q.length = j + 1 → False := by
        rw [hc]
        intro q hq
        have hcl := path_length_zero_of_closed (q.comp q')
        simp [Quiver.Path.length_comp, hq] at hcl
      exact key q hq
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    exact ⟨k, by rw [← hxv, hfk k hk]⟩

end Follow

end Generic

end BipolarBusemann.Internal.Quadrant

end
