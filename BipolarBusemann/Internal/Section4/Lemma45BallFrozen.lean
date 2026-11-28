module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotHat

/-!
# Lemma 4.5, ball limits of restrictions rooted at an arbitrary vertex (packet B9A-REST)

`Prop41LawBall` proves the stabilisation of the radius-`r` balls of the restrictions of the stages of a
half-plane walk for roots at the vertex `0` (`BV`, `p41_bv_frozen`, `p41_ksub_reach_bv`).  Here the same is done
for a root at an arbitrary vertex `v0`:

* `BVf ζ D v0 j`: the vertices at distance `≤ j` from `v0` through edges of `D`;
* `bvf_frozen`, `ksub_reach_bvf`: these vertices are eventually frozen, and contain the radius-`j` ball of a
  restriction rooted at `v0`;
* `ball_cmp_of_fz`: comparison of the balls of two restrictions (to `D1 ⊆ D`, at stages `k ≤ k'`) which
  agree at the frozen vertices;
* `ballOfSub_spec_of_root`: existence of `ballOfSub ζ D Xm e0`, with its radius-`r` class read at every late
  stage;
* `isBallAtSub_trunc`: at late stages the restriction to `D` and to the edges of `D` already active have the
  same radius-`r` ball.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball

variable {ζ : ℕ → Step}

/-- Vertices at distance `≤ j` from the vertex `v0` through edges of `D`. -/
def BVf (ζ : ℕ → Step) (D : Set ℕ) (v0 : ℕ) : ℕ → ℕ → Prop
  | 0, v => v = v0
  | j + 1, v => BVf ζ D v0 j v ∨ ∃ u e a b, BVf ζ D v0 j u ∧ e ∈ D ∧ edgeEnd ζ e false = some a ∧
      edgeEnd ζ e true = some b ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

theorem bvf_mono {D1 D2 : Set ℕ} (hD : D1 ⊆ D2) (v0 : ℕ) :
    ∀ j v, BVf ζ D1 v0 j v → BVf ζ D2 v0 j v := by
  intro j
  induction j with
  | zero => intro v h; exact h
  | succ j ih =>
    rintro v (h | ⟨u, e, a, b, hu, he, ha, hb, huv⟩)
    · exact Or.inl (ih v h)
    · exact Or.inr ⟨u, e, a, b, ih u hu, hD he, ha, hb, huv⟩

theorem bvf_frozen (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D : Set ℕ) {v0 kv : ℕ} (hv0 : v0 < (stageN ζ kv).nv)
    (j : ℕ) : ∃ k0, ∀ v, BVf ζ D v0 j v → KState.p41Fz (stageN ζ k0) v := by
  induction j with
  | zero =>
    obtain ⟨K, -, hK⟩ := p41_exists_fz_all hL hR (ζ := ζ) kv
    refine ⟨K, fun v hv => ?_⟩
    have hv0' : v = v0 := hv
    subst hv0'
    exact hK v hv0
  | succ j ih =>
    obtain ⟨k0, hk0⟩ := ih
    obtain ⟨K, hK0, hK⟩ := p41_exists_fz_all hL hR (ζ := ζ) k0
    refine ⟨K, fun v hv => ?_⟩
    rcases hv with hv | ⟨u, e, a, b, hu, he, ha, hb, huv⟩
    · exact KState.p41_fz_stageN ζ hK0 (hk0 v hv)
    · have hfu := hk0 u hu
      obtain ⟨k1, hk1⟩ := p41_edge_exists ha
      have hk' : e < (stageN ζ (max k0 k1)).E.length :=
        lt_of_lt_of_le hk1 (KState.stageN_E_mono ζ (le_max_right _ _))
      have hold : e < (stageN ζ k0).E.length := by
        have hat := edgeEnd_eq ζ hk' false
        have hbt := edgeEnd_eq ζ hk' true
        rw [ha] at hat; rw [hb] at hbt
        simp only [Option.some.injEq] at hat hbt
        rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have hd : 2 * e < 2 * (stageN ζ (max k0 k1)).E.length := by omega
          have := KState.p41_dart_stageN ζ (le_max_left k0 k1) hfu hd (by
            rw [KState.vt_fwd]; simp only [Bool.false_eq_true, ↓reduceIte] at hat; exact hat.symm)
          omega
        · have hd : 2 * e + 1 < 2 * (stageN ζ (max k0 k1)).E.length := by omega
          have := KState.p41_dart_stageN ζ (le_max_left k0 k1) hfu hd (by
            rw [KState.vt_bwd]; simp only [↓reduceIte] at hbt; exact hbt.symm)
          omega
      have hat := edgeEnd_eq ζ hold false
      have hbt := edgeEnd_eq ζ hold true
      rw [ha] at hat; rw [hb] at hbt
      simp only [Option.some.injEq] at hat hbt
      have hwf := (KState.good_stageN ζ k0).inv.wf
      have hmem : (stageN ζ k0).edge e ∈ (stageN ζ k0).E := by
        rw [KState.edge_def, List.getElem?_eq_getElem hold]; simp
      obtain ⟨hv1, hv2⟩ := hwf.vlt _ hmem
      apply hK
      rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp only [Bool.true_eq_false, ↓reduceIte] at hbt; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at hat; omega

theorem ksub_reach_bvf {k N : ℕ} {D Xm : Set ℕ} {r0 v0 : ℕ} {A : RFMap N}
    (K : KSub (stageN ζ k) D Xm r0 A) (h0 : (stageN ζ k).vt r0 = v0) :
    ∀ j, ∀ x ∈ A.Reach j, BVf ζ D v0 j ((stageN ζ k).vt (K.e x).1) := by
  have hs := KState.good_stageN ζ k
  intro j
  induction j with
  | zero =>
    intro x hx
    have hx' : A.rot.SameCycle A.root x := hx
    have := ksub_sameCycle_vt hs K hx'
    show _ = v0
    rw [this, K.root, h0]
  | succ j ih =>
    intro x hx
    simp only [RFMapOn.Reach, Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with hx | ⟨e', he', hsc⟩
    · exact Or.inl (ih x hx)
    · right
      have hv : (stageN ζ k).vt (K.e x).1 = (stageN ζ k).en (K.e e').1 := by
        rw [ksub_sameCycle_vt hs K hsc, ksub_inv_vt]
      obtain ⟨a, b, ha, hb, hab⟩ := p41_dart_ends (ζ := ζ) (K.e e').2.1
      refine ⟨(stageN ζ k).vt (K.e e').1, (K.e e').1 / 2, a, b, ih e' he', (K.e e').2.2, ha, hb, ?_⟩
      rw [hv]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩

/-- The tail vertex of the root dart, read at any stage containing the edge. -/
theorem vt_root_of_edgeEnd {e0 v0 k : ℕ} (h0 : edgeEnd ζ e0 false = some v0)
    (he : e0 < (stageN ζ k).E.length) : (stageN ζ k).vt (2 * e0) = v0 := by
  have := edgeEnd_tail_eq ζ he
  rw [h0] at this
  rw [KState.vt_fwd]; exact (Option.some.inj this).symm

/-- **Ball comparison at frozen vertices.**  Restrictions to `D1 ⊆ D` at the stages `k0 ≤ k ≤ k'` have the
same radius-`r` ball if the radius-`r` neighbourhood of the root is frozen at stage `k0` and every `D`-dart of
the stage `k` at a frozen vertex is a `D1`-dart. -/
theorem ball_cmp_of_fz {D D1 Xm : Set ℕ} {e0 v0 r k0 k k' : ℕ} (hk0 : k0 ≤ k) (hk : k ≤ k')
    (hfz : ∀ v, BVf ζ D v0 r v → KState.p41Fz (stageN ζ k0) v) (hD1 : D1 ⊆ D)
    (hD1' : ∀ y, y < 2 * (stageN ζ k).E.length → KState.p41Fz (stageN ζ k0) ((stageN ζ k).vt y) →
      y / 2 ∈ D → y / 2 ∈ D1)
    (h0 : edgeEnd ζ e0 false = some v0) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (K1 : KSub (stageN ζ k) D1 Xm (2 * e0) A) (K2 : KSub (stageN ζ k') D Xm (2 * e0) A') :
    ballCls A' r = ballCls A r := by
  have he : e0 < (stageN ζ k).E.length := by
    have := (K1.e A.root).2.1; rw [K1.root] at this; omega
  have hroot := vt_root_of_edgeEnd h0 he
  have hfzk : ∀ v, KState.p41Fz (stageN ζ k0) v → KState.p41Fz (stageN ζ k) v :=
    fun v hv => KState.p41_fz_stageN ζ hk0 hv
  refine p41_ksub_ball_eq (KState.good_stageN ζ k) (KState.good_stageN ζ k') K1 K2 hD1
    (KState.stageN_E_mono ζ hk) r (fun v => KState.p41Fz (stageN ζ k0) v) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact hfz _ (bvf_mono hD1 v0 r _ (ksub_reach_bvf K1 hroot r x hx))
  · intro d hd _
    exact KState.vt_stageN ζ hk hd
  · intro d hd hv
    exact KState.p41_leftNb_stageN ζ hk hd (hfzk _ hv)
  · intro y hy hv hyD
    have hy1 := KState.p41_dart_stageN ζ hk (hfzk _ hv) hy rfl
    refine ⟨hy1, hD1' y hy1 ?_ hyD⟩
    rw [← KState.vt_stageN ζ hk hy1]; exact hv
  · intro d hd hv
    have hlt : d / 2 < (stageN ζ k).E.length := by omega
    have hd2 : d < 2 * (stageN ζ k').E.length := by
      have := KState.stageN_E_mono ζ hk; omega
    have hend : KState.p41End (stageN ζ k) (d / 2) ((stageN ζ k).vt d) := by
      unfold KState.p41End KState.vt
      by_cases h : d % 2 = 0
      · left; simp [h]
      · right; simp [h]
    have hflag := KState.p41_flag_stageN ζ hk (hfzk _ hv) hlt hend
    rw [edge_missing_iff hd2, edge_missing_iff hd, hflag]

/-- The root vertex exists at some stage. -/
theorem root_vertex_lt {e0 v0 : ℕ} (h0 : edgeEnd ζ e0 false = some v0) :
    ∃ k, e0 < (stageN ζ k).E.length ∧ v0 < (stageN ζ k).nv := by
  obtain ⟨k, hk⟩ := p41_edge_exists h0
  refine ⟨k, hk, ?_⟩
  have h1 := (edgeEnd_tail_eq ζ hk).symm.trans h0
  rw [← Option.some.inj h1]
  exact ((KState.good_stageN ζ k).inv.wf.edge_lt hk).1

/-- **Existence of the ball limit of a restriction** rooted at an arbitrary edge, when `L` and `R` are
unbounded below, with its radius-`r` class read at every late stage. -/
theorem ballOfSub_spec_of_root (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D Xm : Set ℕ) {e0 v0 : ℕ} (hD : e0 ∈ D)
    (h0 : edgeEnd ζ e0 false = some v0) :
    ∃ x : LocalMap, ballOfSub ζ D Xm e0 = some x ∧ ∀ r, ∃ k0, e0 < (stageN ζ k0).E.length ∧
      ∀ k, k0 ≤ k → ∀ (N : ℕ) (A : RFMap N), KSub (stageN ζ k) D Xm (2 * e0) A → ballCls A r = x.1 r := by
  obtain ⟨kv, hkv, hv0⟩ := root_vertex_lt h0
  have hconst : ∀ r, ∃ k0, e0 < (stageN ζ k0).E.length ∧ ∀ k, k0 ≤ k → ∀ {N N' : ℕ} {A : RFMap N}
      {A' : RFMap N'}, KSub (stageN ζ k0) D Xm (2 * e0) A → KSub (stageN ζ k) D Xm (2 * e0) A' →
      ballCls A' r = ballCls A r := by
    intro r
    obtain ⟨k1, hk1⟩ := bvf_frozen hL hR D hv0 r
    refine ⟨max k1 kv, lt_of_lt_of_le hkv (KState.stageN_E_mono ζ (le_max_right _ _)), ?_⟩
    intro k hk N N' A A' K1 K2
    exact ball_cmp_of_fz (le_max_left k1 kv) hk hk1 subset_rfl (fun _ _ _ h => h) h0 K1 K2
  choose k0 hk0e hk0 using hconst
  have hex : ∀ k, e0 < (stageN ζ k).E.length →
      ∃ (N : ℕ) (A : RFMap N), Nonempty (KSub (stageN ζ k) D Xm (2 * e0) A) := fun k hk =>
    p41_exists_ksub (KState.good_stageN ζ k) D Xm ⟨by omega, by simpa using hD⟩
  choose Nr Ar hKr using fun r => hex (k0 r) (hk0e r)
  let c : ℕ → BallClass := fun r => ballCls (Ar r) r
  have hEk : ∀ k r, k0 r ≤ k → e0 < (stageN ζ k).E.length := fun k r hk =>
    lt_of_lt_of_le (hk0e r) (KState.stageN_E_mono ζ hk)
  have hcls : ∀ r k (hk : k0 r ≤ k) (N : ℕ) (A : RFMap N), KSub (stageN ζ k) D Xm (2 * e0) A →
      ballCls A r = c r := by
    intro r k hk N A K
    obtain ⟨K1⟩ := hKr r
    exact hk0 r k hk K1 K
  have hev : ∀ r, ∀ k, k0 r ≤ k → IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (c r) := by
    intro r k hk
    obtain ⟨N', A', ⟨K'⟩⟩ := hex k (hEk k r hk)
    exact ⟨N', A', ⟨K'⟩, hcls r k hk N' A' K'⟩
  have hrel : ∀ r, RestrictRel r (c r) (c (r + 1)) := by
    intro r
    have hm1 : k0 r ≤ max (k0 r) (k0 (r + 1)) := le_max_left _ _
    have hm2 : k0 (r + 1) ≤ max (k0 r) (k0 (r + 1)) := le_max_right _ _
    obtain ⟨N, A, ⟨K⟩⟩ := hex _ (hEk _ r hm1)
    exact ⟨Fin N, inferInstance, inferInstance, A, hcls r _ hm1 N A K, hcls (r + 1) _ hm2 N A K⟩
  let x : LocalMap := ⟨c, hrel⟩
  have hx : ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (x.1 r)) :=
    fun r => Filter.eventually_atTop.2 ⟨k0 r, fun k hk => hev r k hk⟩
  have huniq : ∀ y : LocalMap,
      (∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (y.1 r))) → y = x := by
    intro y hy
    apply Subtype.ext
    funext r
    obtain ⟨k, hk1, hk3⟩ := ((hy r).and (Filter.eventually_ge_atTop (k0 r))).exists
    obtain ⟨N1, A1, ⟨K1⟩, e1⟩ := hk1
    rw [← e1]
    exact hcls r k hk3 N1 A1 K1
  have hex1 : ∃! y : LocalMap,
      ∀ r, (∀ᶠ k in Filter.atTop, IsBallAtSub r (stageN ζ k) D Xm (2 * e0) (y.1 r)) :=
    ⟨x, hx, huniq⟩
  refine ⟨x, ?_, fun r => ⟨k0 r, hk0e r, fun k hk N A K => hcls r k hk N A K⟩⟩
  unfold ballOfSub localOfRel
  rw [dif_pos hex1]
  congr 1
  exact hex1.unique hex1.choose_spec.1 hx

/-- **Truncation.**  For a set `D` of active edges, at every late stage `k` the restrictions to `D` and to any
`D1 ⊆ D` containing the edges of `D` active by time `k` have the same radius-`r` ball. -/
theorem isBallAtSub_trunc (hL : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ n, (ZwalkN ζ n).2 ≤ c) (D : Set ℕ) (hact : ∀ e ∈ D, IsActiveEdge ζ e)
    {e0 v0 : ℕ} (h0 : edgeEnd ζ e0 false = some v0) (r : ℕ) :
    ∃ k0, ∀ k, k0 ≤ k → ∀ D1 : Set ℕ, D1 ⊆ D → (∀ i ≤ k, lamId ζ i ∈ D → lamId ζ i ∈ D1) →
      e0 ∈ D1 → ∀ c, IsBallAtSub r (stageN ζ k) D1 ∅ (2 * e0) c ↔ IsBallAtSub r (stageN ζ k) D ∅ (2 * e0) c := by
  obtain ⟨kv, hkv, hv0⟩ := root_vertex_lt h0
  obtain ⟨k1, hk1⟩ := bvf_frozen hL hR D hv0 r
  refine ⟨max k1 kv, fun k hk D1 hD1 htr he0 c => ?_⟩
  have hk1k : k1 ≤ k := (le_max_left _ _).trans hk
  have hlt : e0 < (stageN ζ k).E.length :=
    lt_of_lt_of_le hkv (KState.stageN_E_mono ζ ((le_max_right _ _).trans hk))
  have hD1' : ∀ y, y < 2 * (stageN ζ k).E.length → KState.p41Fz (stageN ζ k1) ((stageN ζ k).vt y) →
      y / 2 ∈ D → y / 2 ∈ D1 := by
    intro y hy hv hyD
    have hpres := frozen_active_present ζ hk1k hv hy rfl (hact _ hyD)
    obtain ⟨i, hi, hie⟩ := present_is_lam ζ k (y / 2) (by omega) hpres
    rw [← hie] at hyD ⊢
    exact htr i hi hyD
  have key : ∀ {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}, KSub (stageN ζ k) D1 ∅ (2 * e0) A →
      KSub (stageN ζ k) D ∅ (2 * e0) A' → ballCls A' r = ballCls A r :=
    fun K1 K2 => ball_cmp_of_fz hk1k le_rfl hk1 hD1 hD1' h0 K1 K2
  constructor
  · rintro ⟨N, A, ⟨K⟩, hc⟩
    obtain ⟨N', A', ⟨K'⟩⟩ := p41_exists_ksub (KState.good_stageN ζ k) D ∅ (r0 := 2 * e0)
      ⟨by omega, by simpa using hD1 he0⟩
    exact ⟨N', A', ⟨K'⟩, by rw [key K K', hc]⟩
  · rintro ⟨N', A', ⟨K'⟩, hc⟩
    obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (KState.good_stageN ζ k) D1 ∅ (r0 := 2 * e0)
      ⟨by omega, by simpa using he0⟩
    exact ⟨N, A, ⟨K⟩, by rw [← key K K', hc]⟩

end BipolarBusemann.Internal.Section4

end
