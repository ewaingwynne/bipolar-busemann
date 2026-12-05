module

public import BipolarBusemann.Internal.Section4.RestS1Glue
public import BipolarBusemann.Internal.Section4.Lemma45BallShift
public import BipolarBusemann.Internal.Section4.PlaneSubDef

/-!
# Packet S-1, S4 (plane step): a half-plane restriction at shift `0` is a plane sub-ball

`ballOfSub_zero_eq_planeSubBall`: for a set `D` of active edges of `M_{0,∞}(ξ)` containing the root
`λ_{i0}`, the class of the restriction of `M_{0,∞}` to `D` rooted at `λ_{i0}` is
`planeSubBall ξ (times of D) ∅ i0` (the general-`D` version of `hatMapL_eq_planeSubBall_of_link`; same proof as
`ballOfSub_shift`, with the stage comparison `shift_isBall_pair`).
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory
  BipolarBusemann.Internal.LocalLimit.Ball BipolarBusemann.Internal.LocalLimit.Exhaust KState Filter

namespace BipolarBusemann.Internal.Section4

theorem planeSet_eq_shiftEdgesUpTo (ξ : ℤ → Step) (D : Set ℕ) {a : ℤ} (ha : a ≤ 0) (K : ℕ) :
    {e | ∃ t ∈ {t : ℤ | ∃ j : ℕ, (j : ℤ) = t ∧ lamId (shiftSeq ξ 0) j ∈ D},
      planeEdgeTime ξ a ((0 - a).toNat + K) e = some t} = shiftEdgesUpTo ξ 0 a D K := by
  ext e
  constructor
  · rintro ⟨t, ⟨j, rfl, hj⟩, ht⟩
    unfold planeEdgeTime at ht
    rcases hE : edgeTime (shiftSeq ξ a) ((0 - a).toNat + K) e with _ | i
    · rw [hE] at ht; simp at ht
    rw [hE] at ht
    have hti : a + (i : ℤ) = (j : ℤ) := by simpa using ht
    unfold edgeTime at hE
    have h1 := List.mem_of_find?_eq_some hE
    have h2 := List.find?_some hE
    rw [List.mem_range] at h1
    simp only [beq_iff_eq] at h2
    refine ⟨j, ?_, hj, ?_⟩
    · omega
    · rw [← h2]; congr 1; omega
  · rintro ⟨j, hjK, hj, rfl⟩
    refine ⟨(j : ℤ), ⟨j, rfl, hj⟩, ?_⟩
    have := planeEdgeTime_lamId ξ a (k := (0 - a).toNat + K) (i := (0 - a).toNat + j) (by omega)
    rw [this]
    congr 1
    omega

theorem ballOfSub_zero_eq_planeSubBall {ξ : ℤ → Step} (hG : ZlGoodSeq (shiftSeq ξ 0)) (D : Set ℕ)
    (hact : ∀ e ∈ D, IsActiveEdge (shiftSeq ξ 0) e) {i0 : ℕ} (hi0 : lamId (shiftSeq ξ 0) i0 ∈ D) :
    ballOfSub (shiftSeq ξ 0) D ∅ (lamId (shiftSeq ξ 0) i0) =
      planeSubBall ξ {t : ℤ | ∃ j : ℕ, (j : ℤ) = t ∧ lamId (shiftSeq ξ 0) j ∈ D} ∅ (i0 : ℤ) := by
  classical
  have h0 : edgeEnd (shiftSeq ξ 0) (lamId (shiftSeq ξ 0) i0) false =
      some ((stageN (shiftSeq ξ 0) i0).edge (lamId (shiftSeq ξ 0) i0)).tail :=
    edgeEnd_tail_eq _ (lamId_lt _ _)
  unfold ballOfSub planeSubBall
  refine congrArg localOfRel ?_
  funext r c
  apply propext
  obtain ⟨kv, -, hv0⟩ := root_vertex_lt h0
  obtain ⟨k0, hk0⟩ := bvf_frozen hG.1 hG.2 D hv0 r
  have hX : ∀ (a : ℤ) (k : ℕ), {e | ∃ t ∈ (∅ : Set ℤ), planeEdgeTime ξ a k e = some t} = ∅ := by
    intro a k; ext e; simp
  simp only [hX]
  have key : ∀ a : ℤ, a ≤ 0 → ∀ K : ℕ, max k0 i0 ≤ K →
      (IsBallAtSub r (stageN (shiftSeq ξ 0) K) D ∅ (2 * lamId (shiftSeq ξ 0) i0) c ↔
        IsBallAtSub r (stage ξ a ((0 - a).toNat + K))
          {e | ∃ t ∈ {t : ℤ | ∃ j : ℕ, (j : ℤ) = t ∧ lamId (shiftSeq ξ 0) j ∈ D},
            planeEdgeTime ξ a ((0 - a).toNat + K) e = some t} ∅
          (2 * lamId (shiftSeq ξ a) ((i0 : ℤ) - a).toNat) c) := by
    intro a ha K hK
    rw [planeSet_eq_shiftEdgesUpTo ξ D ha K]
    have e1 : ((i0 : ℤ) - a).toNat = (0 - a).toNat + i0 := by omega
    rw [e1]
    exact shift_isBall_pair ha D hact hi0 h0 r hk0 (le_trans (le_max_left _ _) hK)
      (le_trans (le_max_right _ _) hK) c
  constructor
  · intro h
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 h
    filter_upwards [Filter.eventually_le_atBot 0] with a ha
    filter_upwards [Filter.eventually_ge_atTop ((0 - a).toNat + max K1 (max k0 i0))] with k hk
    obtain ⟨K, rfl⟩ : ∃ K, k = (0 - a).toNat + K := ⟨k - (0 - a).toNat, by omega⟩
    have hKk : max K1 (max k0 i0) ≤ K := by omega
    exact (key a ha K (le_trans (le_max_right _ _) hKk)).1 (hK1 K (le_trans (le_max_left _ _) hKk))
  · intro h
    obtain ⟨a, ha, hk⟩ := ((Filter.eventually_le_atBot 0).and h).exists
    obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.1 hk
    refine Filter.eventually_atTop.2 ⟨max (max k0 i0) k1, fun K hK => ?_⟩
    refine (key a ha K (le_trans (le_max_left _ _) hK)).2 ?_
    exact hk1 _ (by omega)

end BipolarBusemann.Internal.Section4
