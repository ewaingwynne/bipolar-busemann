module

public import Mathlib
public import BipolarBusemann.Internal.Section4.SliceSFMInside
public import BipolarBusemann.Internal.Section4.RigidTkSliceMap

/-!
# Slice rigidity: the slice lies in a ball of the side (finite certificate, `exists_sideRadius`)

The radius `Reach` of a restriction counts edge traversals only (a whole rotation orbit is at distance `0`).

* `ksub_iter_of_rotIter`: a dart of the restriction met by the stage rotation from a dart `x` of the restriction
  is an iterate of the rotation of the restriction at `x`.
* `side_reach_of_chain`: a chain of edges of `D0` sharing vertices, from the root edge to `e`, puts the darts of
  `e` in the reach `r` of every late stage restriction to `D0`, with `r` independent of the stage.
* `ae_exists_sideRadius`: almost surely, the edge set of every slice on the right (left) of `P_m` lies in the
  reach `r` of the closed right (left) side of `P_m` rooted at the first edge of `P_m`, for some `r` and all
  late stages (the hypothesis `hreach` of `sliceMap_congr_of_restrPartIso`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  BipolarBusemann.Internal.LocalLimit.Ball

/-- A dart of the restriction met by the stage rotation is an iterate of the rotation of the restriction. -/
theorem ksub_iter_of_rotIter {s : KState} {D0 X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D0 X ρ A) :
    ∀ (m : ℕ) (x : Fin N) (z : ℕ), s.rotIter? m (K.e x).1 = some z → z < 2 * s.E.length → z / 2 ∈ D0 →
      ∃ i, z = (K.e ((A.rot ^ i) x)).1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x z hz hzlt hzD
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [KState.rotIter?, Option.some.injEq] at hz
      exact ⟨0, by simpa using hz.symm⟩
    · obtain ⟨m₁, hm₁, hr, hmin⟩ := K.rot x
      rcases Nat.lt_or_ge m m₁ with h | h
      · exact absurd ⟨hzlt, hzD⟩ (hmin m hm h z hz)
      · rw [show m = m₁ + (m - m₁) by omega, KState.rotIter_add, hr] at hz
        simp only [Option.bind_some] at hz
        obtain ⟨i, hi⟩ := ih (m - m₁) (by omega) (A.rot x) z hz hzlt hzD
        exact ⟨i + 1, by rw [hi, pow_succ, Equiv.Perm.mul_apply]⟩

/-- **A chain of edges of `D0` sharing vertices stays in a ball of the restriction to `D0`.** -/
theorem side_reach_of_chain {ζ : ℕ → Step} {D0 : Set ℕ} {e₀ e : ℕ}
    (h : ReflTransGen (SliceAdj ζ D0) e₀ e) :
    ∃ r, ∀ᶠ k in atTop, ∀ (N : ℕ) (A : RFMap N) (K : KSub (stageN ζ k) D0 ∅ (2 * e₀) A) (d : ℕ),
      d < 2 * (stageN ζ k).E.length → d / 2 = e → ∃ x ∈ A.Reach r, (K.e x).1 = d := by
  induction h with
  | refl =>
    refine ⟨1, Eventually.of_forall fun k N A K d hd hde => ?_⟩
    have hroot := K.root
    rcases Nat.even_or_odd' d with ⟨c, hc' | hc'⟩
    · exact ⟨A.root, root_mem_Reach A 1, by rw [hroot, hc']; omega⟩
    · refine ⟨A.edgeInv A.root, mem_Reach_succ_self A (root_mem_Reach A 0), ?_⟩
      rw [K.edgeInv, hroot, xor1_even, hc']; omega
  | @tail b c _ hstep ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨hbD, hcD, σ, σ', v, hb, hc⟩ := hstep
    obtain ⟨kb, hkb⟩ := p41_edge_exists hb
    refine ⟨r + 1, ?_⟩
    filter_upwards [hr, eventually_ge_atTop kb] with k hr hk N A K d hd hde
    have hblt : b < (stageN ζ k).E.length := lt_of_lt_of_le hkb (stageN_E_mono ζ hk)
    have hs := good_stageN ζ k
    have hclt : c < (stageN ζ k).E.length := by omega
    -- the dart of `c` at the common vertex
    have hdc : 2 * c + (if σ' then 1 else 0) < 2 * (stageN ζ k).E.length := by cases σ' <;> simp <;> omega
    have hvc : (stageN ζ k).vt (2 * c + (if σ' then 1 else 0)) = v := by
      cases σ'
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [vt_fwd]; exact Option.some.inj ((edgeEnd_tail_eq ζ hclt).symm.trans hc)
      · simp only [ite_true]
        rw [vt_bwd]; exact Option.some.inj ((edgeEnd_head_eq ζ hclt).symm.trans hc)
    -- the edge `b` is an edge of the stage: its end `v` is a vertex of the dart of `c`
    have hdb : 2 * b + (if σ then 1 else 0) < 2 * (stageN ζ k).E.length := by cases σ <;> simp <;> omega
    have hvb : (stageN ζ k).vt (2 * b + (if σ then 1 else 0)) = v := by
      cases σ
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [vt_fwd]; exact Option.some.inj ((edgeEnd_tail_eq ζ hblt).symm.trans hb)
      · simp only [ite_true]
        rw [vt_bwd]; exact Option.some.inj ((edgeEnd_head_eq ζ hblt).symm.trans hb)
    have hbhalf : (2 * b + (if σ then 1 else 0)) / 2 = b := by
      cases σ
      · simp
      · simp; omega
    have hchalf : (2 * c + (if σ' then 1 else 0)) / 2 = c := by
      cases σ'
      · simp
      · simp; omega
    obtain ⟨xb, hxb, hxbe⟩ := hr N A K _ hdb hbhalf
    have hsc : (kmapCM (stageN ζ k) hs).rot.SameCycle ⟨_, hdb⟩ ⟨_, hdc⟩ :=
      (Good.vt_eq_iff hs).mp (by rw [hvb, hvc])
    obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
    have hiter : (stageN ζ k).rotIter? m (2 * b + (if σ then 1 else 0)) =
        some (((kmapCM (stageN ζ k) hs).rot ^ m) ⟨_, hdb⟩).1 := by
      have := FinGeod.rotIter_kiso hs (kiso (stageN ζ k) hs) m ⟨_, hdb⟩
      rw [Equiv.Perm.iterate_eq_pow] at this
      exact this
    rw [hm] at hiter
    have hiter' : (stageN ζ k).rotIter? m (K.e xb).1 = some (2 * c + (if σ' then 1 else 0)) := by
      rw [hxbe]; exact hiter
    obtain ⟨i, hi⟩ := ksub_iter_of_rotIter K m xb _ hiter' hdc (by rw [hchalf]; exact hcD)
    have hxc : (A.rot ^ i) xb ∈ A.Reach r := Reach_rot_pow A r hxb i
    rcases dart_div_eq (show d / 2 = (2 * c + (if σ' then 1 else 0)) / 2 by rw [hde, hchalf]) with h1 | h1
    · exact ⟨_, Reach_mono A (by omega) hxc, by rw [← hi, h1]⟩
    · exact ⟨_, mem_Reach_succ_self A hxc, by rw [K.edgeInv, ← hi, h1]⟩

/-- The edges of an infinite geodesic inside `D0` are joined to its first edge through shared vertices. -/
theorem geod_chain {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {g : ℕ → ℕ} (hg : IsInfGeodesic X ζ x g)
    {D0 : Set ℕ} (hD : Set.range g ⊆ D0) (i j : ℕ) : ReflTransGen (SliceAdj ζ D0) (g i) (g j) := by
  have step : ∀ t, SliceAdj ζ D0 (g t) (g (t + 1)) := by
    intro t
    obtain ⟨-, v, -, hv, -⟩ := hg.2.2 t t le_rfl
    exact ⟨hD ⟨t, rfl⟩, hD ⟨t + 1, rfl⟩, true, false, v, hv, by rw [← (hg.2.1 t).2]; exact hv⟩
  have symm : ∀ a b, SliceAdj ζ D0 a b → SliceAdj ζ D0 b a := by
    rintro a b ⟨ha, hb, σ, σ', v, h1, h2⟩
    exact ⟨hb, ha, σ', σ, v, h2, h1⟩
  have up : ∀ n t, ReflTransGen (SliceAdj ζ D0) (g t) (g (t + n)) := by
    intro n
    induction n with
    | zero => intro t; exact ReflTransGen.refl
    | succ n ih => intro t; exact (ih t).tail (step (t + n))
  rcases Nat.le_total i j with h | h
  · have := up (j - i) i
    rwa [show i + (j - i) = j by omega] at this
  · have := up (i - j) j
    rw [show j + (i - j) = i by omega] at this
    exact rtg_symm_of_symm symm this

/-- **`exists_sideRadius`.**  Almost surely, the edge set of a slice on the right (`side = false`, `m ≤ k - 1`)
or on the left (`side = true`, `k ≤ m`) of `P_m` lies in the reach `r` of the closed side of `P_m`, rooted at the
first edge of `P_m`, for some `r` and all late stages. -/
theorem ae_exists_sideRadius (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (m k : ℤ) (pm p q : ℕ → ℕ) (θ : ℕ × ℕ) (side : Bool),
      qGeod left X (shiftSeq ξ 0) m = some pm → qGeod left X (shiftSeq ξ 0) (k - 1) = some p →
      qGeod left X (shiftSeq ξ 0) k = some q → coalescence? p q = some θ →
      (if side then k ≤ m else m ≤ k - 1) →
      ∃ r, ∀ᶠ K in atTop, ∀ e0 ∈ sliceDSet (shiftSeq ξ 0) p q θ
        (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)),
        ∃ d, SideReachId (stageN (shiftSeq ξ 0) K)
          (SideEdgesHalf (shiftSeq ξ 0) (Set.range pm) side) ∅ (2 * pm 0) r d ∧ d / 2 = e0 := by
  filter_upwards [ae_nc W X left, ae_sliceDSet_subset_side W X left, ae_qgeod_coalesce W X left,
    ae_root_mem_sliceDSet W X left, ae_rightFaces_inter_leftFaces_empty W X left,
    ae_sliceRestr_stage W X left, ae_qSide_isSome W X left]
    with ξ hnc hsub hcoal hroot hJ hst hside m k pm p q θ side hpm hp hq hθ hmk
  obtain ⟨xm, hxm, hpmq⟩ := qGeod_isQMost hpm
  obtain ⟨x, hx, hpq⟩ := qGeod_isQMost hp
  obtain ⟨x', hx', hqq⟩ := qGeod_isQMost hq
  set D0 := SideEdgesHalf (shiftSeq ξ 0) (Set.range pm) side with hD0
  set D := sliceDSet (shiftSeq ξ 0) p q θ
    (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)) with hD
  have hpmD : Set.range pm ⊆ D0 := by
    intro e he
    cases side
    · exact mem_sideEdges_right.mpr (Or.inl he)
    · exact mem_sideEdges_left.mpr (Or.inl he)
  have hpD : Set.range p ⊆ D0 := by
    cases side
    · exact (hnc m (k - 1) pm p hpm hp).1 (by simpa using hmk)
    · exact (hnc m (k - 1) pm p hpm hp).2 (by have : k ≤ m := by simpa using hmk
                                              omega)
  have hDD : D ⊆ D0 := by
    cases side
    · exact (hsub m k pm p q θ hpm hp hq).1 (by simpa using hmk)
    · exact (hsub m k pm p q θ hpm hp hq).2 (by simpa using hmk)
  obtain ⟨a, b, hab⟩ := hcoal m (k - 1) xm x pm p hxm hx hpmq hpq
  -- the chain from the root edge to every edge of the slice
  have hchain : ∀ e0 ∈ D, ReflTransGen (SliceAdj (shiftSeq ξ 0) D0) (pm 0) e0 := by
    intro e0 he0
    have h1 := geod_chain hpmq.1 hpmD 0 a
    have h2 := geod_chain hpq.1 hpD b 0
    have hpab : pm a = p b := by simpa using hab 0
    rw [hpab] at h1
    have h3 := slice_edges_connected hpq.1 hqq.1 (coalescence_spec hθ).1 (hroot k p q θ hp hq hθ).1
      (hJ k q hq) e0 he0
    exact (h1.trans h2).trans (rtg_mono_of (fun x y ⟨hx', hy', h⟩ => ⟨hDD hx', hDD hy', h⟩) h3)
  obtain ⟨hDfin, -, k₀, hk₀, -⟩ := hst k p q θ hp hq hθ
  have hrad : ∀ e0 ∈ D, ∃ r, ∀ᶠ K in atTop, ∀ (N : ℕ) (A : RFMap N)
      (Ks : KSub (stageN (shiftSeq ξ 0) K) D0 ∅ (2 * pm 0) A) (d : ℕ),
      d < 2 * (stageN (shiftSeq ξ 0) K).E.length → d / 2 = e0 → ∃ y ∈ A.Reach r, (Ks.e y).1 = d :=
    fun e0 he0 => side_reach_of_chain (hchain e0 he0)
  choose! rf hrf using hrad
  -- a witness of the restriction at every late stage
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hside m side)
  have hball : ballOfSub (shiftSeq ξ 0) D0 ∅ (pm 0) = some c := by
    unfold qSideMap at hc
    rw [hpm, Option.bind_some] at hc
    exact hc
  refine ⟨hDfin.toFinset.sup rf, ?_⟩
  filter_upwards [(Filter.eventually_all_finite hDfin).2 hrf, ballOfSub_some_spec hball 0,
    eventually_ge_atTop k₀] with K hK hwit hKge e0 he0
  obtain ⟨N, A, ⟨Ks⟩, -⟩ := hwit
  have hlt : 2 * e0 < 2 * (stageN (shiftSeq ξ 0) K).E.length := by
    have := lt_of_lt_of_le (hk₀ e0 he0) (stageN_E_mono _ hKge); omega
  obtain ⟨y, hy, hyd⟩ := hK e0 he0 N A Ks (2 * e0) hlt (by omega)
  exact ⟨2 * e0, ⟨N, A, Ks, y, Reach_mono A (Finset.le_sup (f := rf) (hDfin.mem_toFinset.mpr he0)) hy, hyd⟩,
    by omega⟩

end BipolarBusemann.Internal.Section4

end
