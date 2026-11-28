module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallFrozen

/-!
# Lemma 4.5, restrictions of `M_{a,∞}` to edge sets of `M_{n,∞}`, `a ≤ n` (packet B9A-REST, (B) part 2)

Setting: `ζ = shiftSeq ξ n`, `ζ' = shiftSeq ξ a`, `δ = n - a`.  For a set `D` of active edges of `M_{n,∞}` and a
root edge `λ_{i0} ∈ D`, the ball limit of the restriction of `M_{a,∞}` to the edges `λ'_{δ+j}`, `λ_j ∈ D`, rooted
at `λ'_{δ+i0}`, is the ball limit of the restriction of `M_{n,∞}` to `D` rooted at `λ_{i0}`
(`ballOfSub_shift`).  This is the general-`D`, general-root, half-plane version of
`hatMap_eq_planeSubBall_of_link` (`PlaneRotHat`): the comparison of the stages is `ballCls_ksub_eq_of_embV`
at the frozen vertices, and the truncation of the edge set of the larger stage is `isBallAtSub_trunc`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.Quadrant

/-- The image in `M_{a,∞}` of the edges of `D` (edge ids of `M_{n,∞}`) created by time `K`. -/
def shiftEdgesUpTo (ξ : ℤ → Step) (n a : ℤ) (D : Set ℕ) (K : ℕ) : Set ℕ :=
  {e | ∃ j, j ≤ K ∧ lamId (shiftSeq ξ n) j ∈ D ∧ lamId (shiftSeq ξ a) ((n - a).toNat + j) = e}

/-- The image in `M_{a,∞}` of a set `D` of edge ids of `M_{n,∞}`. -/
def shiftEdges (ξ : ℤ → Step) (n a : ℤ) (D : Set ℕ) : Set ℕ :=
  {e | ∃ j, lamId (shiftSeq ξ n) j ∈ D ∧ lamId (shiftSeq ξ a) ((n - a).toNat + j) = e}

theorem shift_ball_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (D : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e) {i0 v0 : ℕ}
    (h0 : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) i0) false = some v0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BVf (shiftSeq ξ n) D v0 r v → p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hiK : i0 ≤ K) {N N' : ℕ} {A : RFMap N} {A' : RFMap N'}
    (KA : KSub (stageN (shiftSeq ξ n) K) D ∅ (2 * lamId (shiftSeq ξ n) i0) A)
    (KA' : KSub (stageN (shiftSeq ξ a) ((n - a).toNat + K)) (shiftEdgesUpTo ξ n a D K) ∅
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0)) A') :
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
  have hmemD : ∀ e, e ∈ shiftEdgesUpTo ξ n a D K ↔ ∃ j, j ≤ K ∧ lamId ζ j ∈ D ∧ lamId ζ' (δ + j) = e :=
    fun e => Iff.rfl
  refine ballCls_ksub_eq_of_embV hs hS hq hV KA KA' hroot r (fun v => p41Fz (stageN ζ k0) v) hV' ?_ ?_ ?_
  · intro e he ⟨d, hd, hde, hVd⟩
    by_cases hpres : ((stageN ζ K).edge e).missing = false
    · obtain ⟨i, hiK', rfl⟩ := present_is_lam ζ K e he hpres
      rw [hlam i hiK', hmemD]
      constructor
      · intro h; exact ⟨i, hiK', h, rfl⟩
      · rintro ⟨j, -, hjD, hj⟩
        have := lamId_inj ζ' hj
        have hji : j = i := by omega
        rw [← hji]; exact hjD
    · have hmiss : ((stageN ζ K).edge e).missing = true := by simpa using hpres
      have hn1 : e ∉ D := by
        intro hmem
        have := frozen_active_present ζ hK hVd hd rfl (by rw [hde]; exact hact _ hmem)
        rw [hde] at this
        rw [this] at hmiss; simp at hmiss
      have hn2 : π e ∉ shiftEdgesUpTo ξ n a D K := by
        intro hmem
        obtain ⟨j, hj, -, hjl⟩ := (hmemD _).1 hmem
        have hl1 := hlam j hj
        have hjlt : lamId ζ j < (stageN ζ K).E.length := lamId_lt_ext ζ hj
        have heq : e = lamId ζ j := hV.einj e (lamId ζ j) he hjlt (by rw [hl1, hjl])
        rw [heq] at hmiss
        have hp := stageN_present ζ hj (lamId_lt ζ j) (lamId_present ζ j)
        rw [hp] at hmiss; simp at hmiss
      exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
  · intro e' he' hmem _
    obtain ⟨j, hj, -, hjl⟩ := (hmemD _).1 hmem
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
    exact ⟨fun h => absurd (h.resolve_left (by simp)) c1, fun h => absurd (h.resolve_left (by simp)) c2⟩

theorem shift_isBall_pair {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (D : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e) {i0 v0 : ℕ} (hi0 : lamId (shiftSeq ξ n) i0 ∈ D)
    (h0 : edgeEnd (shiftSeq ξ n) (lamId (shiftSeq ξ n) i0) false = some v0)
    (r : ℕ) {k0 : ℕ}
    (hk0 : ∀ v, BVf (shiftSeq ξ n) D v0 r v → p41Fz (stageN (shiftSeq ξ n) k0) v)
    {K : ℕ} (hK : k0 ≤ K) (hiK : i0 ≤ K) (c : BallClass) :
    IsBallAtSub r (stageN (shiftSeq ξ n) K) D ∅ (2 * lamId (shiftSeq ξ n) i0) c ↔
    IsBallAtSub r (stageN (shiftSeq ξ a) ((n - a).toNat + K)) (shiftEdgesUpTo ξ n a D K) ∅
      (2 * lamId (shiftSeq ξ a) ((n - a).toNat + i0)) c := by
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
    obtain ⟨N', A', ⟨KA'⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ a) _) _ ∅ hroot2
    exact ⟨N', A', ⟨KA'⟩, by rw [shift_ball_pair ha D hact h0 r hk0 hK hiK KA KA']; exact hc⟩
  · rintro ⟨N', A', ⟨KA'⟩, hc⟩
    obtain ⟨N, A, ⟨KA⟩⟩ := p41_exists_ksub (good_stageN (shiftSeq ξ n) K) _ ∅ hroot1
    exact ⟨N, A, ⟨KA⟩, by rw [← shift_ball_pair ha D hact h0 r hk0 hK hiK KA KA']; exact hc⟩

/-- **The restriction of `M_{a,∞}` to the image of an edge set of `M_{n,∞}` is the restriction of
`M_{n,∞}`.** -/
theorem ballOfSub_shift {ξ : ℤ → Step} {n a : ℤ} (ha : a ≤ n) (hG : ZlGoodSeq (shiftSeq ξ n))
    (hGa : ZlGoodSeq (shiftSeq ξ a)) (D : Set ℕ) (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ n) e)
    {i0 : ℕ} (hi0 : lamId (shiftSeq ξ n) i0 ∈ D) :
    ballOfSub (shiftSeq ξ a) (shiftEdges ξ n a D) ∅ (lamId (shiftSeq ξ a) ((n - a).toNat + i0)) =
      ballOfSub (shiftSeq ξ n) D ∅ (lamId (shiftSeq ξ n) i0) := by
  classical
  set ζ := shiftSeq ξ n with hζdef
  set ζ' := shiftSeq ξ a with hζ'def
  set δ := (n - a).toNat with hδdef
  have h0 : edgeEnd ζ (lamId ζ i0) false = some ((stageN ζ i0).edge (lamId ζ i0)).tail :=
    edgeEnd_tail_eq ζ (lamId_lt ζ i0)
  have h0' : edgeEnd ζ' (lamId ζ' (δ + i0)) false =
      some ((stageN ζ' (δ + i0)).edge (lamId ζ' (δ + i0))).tail := edgeEnd_tail_eq ζ' (lamId_lt ζ' _)
  have hact' : ∀ e ∈ shiftEdges ξ n a D, IsActiveEdge ζ' e := by
    rintro e ⟨j, -, rfl⟩; exact ⟨_, rfl⟩
  unfold ballOfSub
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨kv, -, hv0⟩ := root_vertex_lt h0
  obtain ⟨k0, hk0⟩ := bvf_frozen hG.1 hG.2 D hv0 r
  obtain ⟨k1, hk1⟩ := isBallAtSub_trunc hGa.1 hGa.2 (shiftEdges ξ n a D) hact' h0' r
  have key : ∀ K, max k0 (max k1 i0) ≤ K →
      (IsBallAtSub r (stageN ζ' (δ + K)) (shiftEdges ξ n a D) ∅ (2 * lamId ζ' (δ + i0)) c ↔
        IsBallAtSub r (stageN ζ K) D ∅ (2 * lamId ζ i0) c) := by
    intro K hK
    have hK0 : k0 ≤ K := (le_max_left _ _).trans hK
    have hK1 : k1 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
    have hKi : i0 ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
    rw [shift_isBall_pair ha D hact hi0 h0 r hk0 hK0 hKi c]
    refine (hk1 (δ + K) (by omega) (shiftEdgesUpTo ξ n a D K) ?_ ?_ ⟨i0, hKi, hi0, rfl⟩ c).symm
    · rintro e ⟨j, -, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro i hi ⟨j, hjD, hj⟩
      have := lamId_inj ζ' hj
      exact ⟨j, by omega, hjD, hj⟩
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨k2, hk2⟩
    refine ⟨max k2 (max k0 (max k1 i0)), fun K hK => ?_⟩
    exact (key K ((le_max_right _ _).trans hK)).1 (hk2 (δ + K) (by have := (le_max_left _ _).trans hK; omega))
  · rintro ⟨k2, hk2⟩
    refine ⟨δ + max k2 (max k0 (max k1 i0)), fun k hk => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, k = δ + K := ⟨k - δ, by omega⟩
    have hK : max k2 (max k0 (max k1 i0)) ≤ K := by omega
    exact (key K ((le_max_right _ _).trans hK)).2 (hk2 K ((le_max_left _ _).trans hK))

end BipolarBusemann.Internal.Section4

end
