module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallShift
public import BipolarBusemann.Internal.Section4.PlaneRotHat
public import BipolarBusemann.Internal.Section4.PlaneSubDef

/-!
# `HTransport`, part 3: half-plane restriction classes with flagged edges are plane sub-balls

The statements of `Lemma45BallShift` (`shift_ball_pair`, `shift_isBall_pair`) and of S4 (generic form), with a set
`X` of edges flagged missing.  The flags are used in `HTransportIso` to read off the action on edges of the
abstract mirror isomorphisms of side maps.

* `halfTimes ξ n D`: the plane times of a set `D` of edge ids of `M_{n,∞}`;
* `shift_ball_pair_flag`, `shift_isBall_pair_flag`;
* `ballOfSub_eq_planeSubBall_flag`: for a set `D` of active edges of `M_{n,∞}`, a set `X` of flagged edges and a
  root `λ_{i0} ∈ D`,
  `ballOfSub (shiftSeq ξ n) D X λ_{i0} = planeSubBall ξ (halfTimes ξ n D) (halfTimes ξ n X) (n + i0)`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- The plane times of a set `D` of edge ids of `M_{n,∞}`. -/
def halfTimes (ξ : ℤ → Step) (n : ℤ) (D : Set ℕ) : Set ℤ :=
  {t | ∃ j : ℕ, lamId (shiftSeq ξ n) j ∈ D ∧ t = n + (j : ℤ)}

theorem planeTimes_eq_shiftEdgesUpTo {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (D : Set ℕ) (K : ℕ) :
    {e | ∃ t ∈ halfTimes ξ n D, planeEdgeTime ξ a ((n - a).toNat + K) e = some t} =
      shiftEdgesUpTo ξ n a D K := by
  ext e
  constructor
  · rintro ⟨t, ⟨j, hj, rfl⟩, h⟩
    obtain ⟨i, hi, hl, hti⟩ := planeEdgeTime_eq_some h
    have hij : i = (n - a).toNat + j := by omega
    subst hij
    exact ⟨j, by omega, hj, hl⟩
  · rintro ⟨j, hj, hjD, rfl⟩
    refine ⟨n + j, ⟨j, hjD, rfl⟩, ?_⟩
    rw [planeEdgeTime_lamId ξ a (show (n - a).toNat + j ≤ (n - a).toNat + K by omega)]
    congr 1
    push_cast; omega

theorem shift_ball_pair_flag {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (D X : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e) {i0 v0 : ℕ}
    (h0 : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) i0) false = some v0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BVf (shiftSeq ξ n) D v0 r v → p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hiK : i0 ≤ K) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ n) K) D X (2 * lamId (shiftSeq ξ n) i0) A)
    (KA' : KSub (stageN (shiftSeq ξ a) ((n - a).toNat + K)) (shiftEdgesUpTo ξ n a D K)
      (shiftEdgesUpTo ξ n a X K) (2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0)) A') :
    ballCls A' r = ballCls A r := by
  classical
  set ζ := shiftSeq ξ n with hζdef
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have hζ : ∀ i, ζ' (δ + i) = ζ i := fun i => shiftSeq_shift ξ ha i
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run (ζ := ζ) (ζ' := ζ') δ hζ K
  have hs := good_stageN ζ K
  have hS := good_stageN ζ' (δ + K)
  have hq : QExtra (stageN ζ K) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  have hroot : 2 * lamId ζ' (δ + i0) = pD π (2 * lamId ζ i0) := by rw [pD_fwd, hlam i0 hiK]
  have h0vt : (stageN ζ K).vt (2 * lamId ζ i0) = v0 := vt_root_of_edgeEnd h0 (lamId_lt_ext ζ hiK)
  have hV' : ∀ x ∈ A.Reach r, p41Fz (stageN ζ k0) ((stageN ζ K).vt (KA.e x).1) := by
    intro x hx
    exact hk0 _ (ksub_reach_bvf KA h0vt r x hx)
  have hmemD : ∀ (Y : Set ℕ) e, e ∈ shiftEdgesUpTo ξ n a Y K ↔
      ∃ j, j ≤ K ∧ lamId ζ j ∈ Y ∧ lamId ζ' (δ + j) = e := fun Y e => Iff.rfl
  have hlamY : ∀ (Y : Set ℕ) i, i ≤ K → (lamId ζ i ∈ Y ↔ π (lamId ζ i) ∈ shiftEdgesUpTo ξ n a Y K) := by
    intro Y i hiK'
    rw [hlam i hiK', hmemD]
    constructor
    · intro h; exact ⟨i, hiK', h, rfl⟩
    · rintro ⟨j, -, hjD, hj⟩
      have := lamId_inj ζ' hj
      have hji : j = i := by omega
      rw [← hji]; exact hjD
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · intro e he ⟨d, hd, hde, hVd⟩
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK', rfl⟩ := present_is_lam ζ K e he hpres
      exact hlamY D i hiK'
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      have hn1 : e ∉ D := by
        intro hmem
        have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hact _ hmem)
        rw [hde] at this
        rw [this] at hmiss; simp at hmiss
      have hn2 : π e ∉ shiftEdgesUpTo ξ n a D K := by
        intro hmem
        obtain ⟨j, hj, -, hjl⟩ := (hmemD D _).1 hmem
        have hl1 := hlam j hj
        have hjlt : lamId ζ j < (stageN ζ K).E.length := lamId_lt_ext ζ hj
        have heq : e = lamId ζ j := hV.einj e (lamId ζ j) he hjlt (by rw [hl1, hjl])
        rw [heq] at hmiss
        have hp := stageN_present ζ hj (lamId_lt ζ j) (lamId_present ζ j)
        rw [hp] at hmiss; simp at hmiss
      exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
  · intro e' he' hmem _
    obtain ⟨j, hj, -, hjl⟩ := (hmemD D _).1 hmem
    exact ⟨lamId ζ j, lamId_lt_ext ζ hj, by rw [hlam j hj, hjl]⟩
  · intro e he hmem ⟨d, hd, hde, hVd⟩
    have hpr : ((stageN ζ K).edge e).missing = false := by
      have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hact _ hmem)
      rwa [hde] at this
    have hpS : ((stageN ζ' (δ + K)).edge (π e)).missing = false := hV.emb.pres e he hpr
    have c1 : ¬ ((stageN ζ K).E[e]?.map ERec.missing = some true) := by
      have := edge_missing_iff (s := stageN ζ K) (d := 2 * e) (by omega)
      have e2 : 2 * e / 2 = e := by omega
      rw [e2] at this
      rw [this, hpr]; simp
    have c2 : ¬ ((stageN ζ' (δ + K)).E[π e]?.map ERec.missing = some true) := by
      have hl := hV.emb.lt e he
      have := edge_missing_iff (s := stageN ζ' (δ + K)) (d := 2 * π e) (by omega)
      have e2 : 2 * π e / 2 = π e := by omega
      rw [e2] at this
      rw [this, hpS]; simp
    obtain ⟨i, hiK', rfl⟩ := present_is_lam ζ K e he hpr
    have hX := hlamY X i hiK'
    exact ⟨fun h => Or.inl (hX.1 (h.resolve_right c1)), fun h => Or.inl (hX.2 (h.resolve_right c2))⟩

theorem shift_isBall_pair_flag {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (D X : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e) {i0 v0 : ℕ} (hi0 : lamId (shiftSeq ξ n) i0 ∈ D)
    (h0 : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) i0) false = some v0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BVf (shiftSeq ξ n) D v0 r v → p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hiK : i0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ n) K) D X (2 * lamId (shiftSeq ξ n) i0) c ↔
    IsBallAtSub r (stageN (shiftSeq ξ a) ((n - a).toNat + K)) (shiftEdgesUpTo ξ n a D K)
      (shiftEdgesUpTo ξ n a X K) (2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0)) c := by
  classical
  have hroot1 : 2 * lamId (shiftSeq ξ n) i0 < 2 * (stageN (shiftSeq ξ n) K).E.length ∧
      2 * lamId (shiftSeq ξ n) i0 / 2 ∈ D := by
    refine ⟨by have := lamId_lt_ext (shiftSeq ξ n) hiK; omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact hi0
  have hroot2 : 2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0) <
        2 * (stageN (shiftSeq ξ a) ((n - a).toNat + K)).E.length ∧
      2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0) / 2 ∈ shiftEdgesUpTo ξ n a D K := by
    refine ⟨?_, ?_⟩
    · have := lamId_lt_ext (shiftSeq ξ a) (show (n - a).toNat + i0 ≤ (n - a).toNat + K by omega)
      omega
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact ⟨i0, hiK, hi0, rfl⟩
  constructor
  · rintro ⟨N, A, ⟨KA⟩, hc⟩
    obtain ⟨N', A', ⟨KA'⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ a) _) _
      (shiftEdgesUpTo ξ n a X K) hroot2
    exact ⟨N', A', ⟨KA'⟩, by rw [shift_ball_pair_flag ha D X hact h0 r hk0 hK hiK KA KA']; exact hc⟩
  · rintro ⟨N', A', ⟨KA'⟩, hc⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ n) K) _ X hroot1
    exact ⟨N, A, ⟨KA⟩, by rw [← shift_ball_pair_flag ha D X hact h0 r hk0 hK hiK KA KA']; exact hc⟩

/-- **(S4), generic form with flags.**  The class of the restriction of `M_{n,∞}` to a set of active edges, with a
set of flagged edges, is a plane sub-ball. -/
theorem ballOfSub_eq_planeSubBall_flag {ξ : ℤ → Step} {n : ℤ} (hG : ZlGoodSeq (shiftSeq ξ n)) (D X : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e) {i0 : ℕ} (hi0 : lamId (shiftSeq ξ n) i0 ∈ D) :
    ballOfSub (shiftSeq ξ n) D X (lamId (shiftSeq ξ n) i0) =
      planeSubBall ξ (halfTimes ξ n D) (halfTimes ξ n X) (n + (i0 : ℤ)) := by
  classical
  have h0 : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) i0) false =
      some ((stageN (shiftSeq ξ n) i0).edge (lamId (shiftSeq ξ n) i0)).tail :=
    edgeEnd_tail_eq _ (lamId_lt _ i0)
  unfold ballOfSub planeSubBall
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨kv, -, hv0⟩ := root_vertex_lt h0
  obtain ⟨k0, hk0⟩ := bvf_frozen hG.1 hG.2 D hv0 r
  have hδa : ∀ a : ℤ, a ≤ n → (n + (i0 : ℤ) - a).toNat = (n - a).toNat + i0 := by
    intro a ha; omega
  have key : ∀ a : ℤ, a ≤ n → ∀ K, k0 ≤ K → i0 ≤ K →
      (IsBallAtSub r (stageN (shiftSeq ξ n) K) D X (2 * lamId (shiftSeq ξ n) i0) c ↔
        IsBallAtSub r (stage ξ a ((n - a).toNat + K))
          {e | ∃ t ∈ halfTimes ξ n D, planeEdgeTime ξ a ((n - a).toNat + K) e = some t}
          {e | ∃ t ∈ halfTimes ξ n X, planeEdgeTime ξ a ((n - a).toNat + K) e = some t}
          (2 * lamId (shiftSeq ξ a) ((n + (i0 : ℤ) - a).toNat)) c) := by
    intro a ha K hK hiK
    rw [planeTimes_eq_shiftEdgesUpTo ha, planeTimes_eq_shiftEdgesUpTo ha, hδa a ha]
    exact shift_isBall_pair_flag ha D X hact hi0 h0 r hk0 hK hiK c
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot n] with a ha
    filter_upwards [Filter.eventually_ge_atTop ((n - a).toNat + max (max K1 k0) i0)] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (n - a).toNat + K := ⟨k - (n - a).toNat, by omega⟩
    exact (key a ha K (by omega) (by omega)).1 (hK1 K (by omega))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot n).and h).exists
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    refine Filter.eventually_atTop.2 ⟨max (max k0 k1) i0, fun K hK => ?_⟩
    exact (key a ha K (by omega) (by omega)).2 (hk1 _ (by omega))

end BipolarBusemann.Internal.Section4

end
