module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma45BallShift
public import BipolarBusemann.Internal.Section4.Lemma45SideMatch
public import BipolarBusemann.Internal.Section4.Lemma45SideGeod
public import BipolarBusemann.Internal.Section4.BdLeakMain

/-!
# Lemma 4.5, restrictions of `M_{0,∞}` to edge sets of the quadrant `M̂_{n,∞}` (packet B9A-REST, (B))

* `ballOfSub_hat_canon` ((B) part 1): for `ζ` with `L`, `R` unbounded below and `Ẑ = Zhat ζ` a good quadrant
  walk, the ball limit of the restriction of `M(ζ)` to the canonical image `λ̂_i ↦ λ_{jdict ζ i}` of a set `D̂`
  of edges of `M(Ẑ)`, rooted at the image of an edge of `D̂` starting at the source, is the ball limit of the
  restriction of `M(Ẑ)` to `D̂`.  The stage match with the canonical identification (`canonQ_all`) is used at
  the times `k` with `nS ζ k` a cut time of `Ẑ`: at a cut time every edge of the stage of `Ẑ` is active, so
  the identification is canonical on all of them.
* `ballOfSub_hat_half0`: the same for `M_{0,∞}` and `hatEdgeId ξ n` (with `ballOfSub_shift`).
* `ae_ball_hat`: the almost sure statement (B) of `ae_qSide_right_eq_hat_of_sides_ball`, for both sides.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The canonical image in `M(ζ)` of a set of edge ids of `M(Zhat ζ)`. -/
def canonEdges (ζ : ℕ → Step) (Dh : Set ℕ) : Set ℕ :=
  {e | ∃ i, lamId (Zhat ζ) i ∈ Dh ∧ lamId ζ (jdict ζ i) = e}

theorem ballOfSub_hat_canon {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (hg : BeadGood (Zhat ζ)) (Dh : Set ℕ) {i0 : ℕ}
    (he0 : lamId (Zhat ζ) i0 ∈ Dh) (h0 : edgeEnd (Zhat ζ) (lamId (Zhat ζ) i0) false = some 0) :
    ballOfSub ζ (canonEdges ζ Dh) ∅ (lamId ζ (jdict ζ i0)) =
      ballOfSub (Zhat ζ) Dh ∅ (lamId (Zhat ζ) i0) := by
  classical
  obtain ⟨x, hx, hxs⟩ := ballOfSub_spec hg Dh he0 h0
  have he' : lamId ζ (jdict ζ i0) ∈ canonEdges ζ Dh := ⟨i0, he0, rfl⟩
  have h0' : edgeEnd ζ (lamId ζ (jdict ζ i0)) false =
      some ((stageN ζ (jdict ζ i0)).edge (lamId ζ (jdict ζ i0))).tail :=
    edgeEnd_tail_eq ζ (lamId_lt ζ _)
  obtain ⟨y, hy, hys⟩ := ballOfSub_spec_of_root hL hR (canonEdges ζ Dh) ∅ he' h0'
  rw [hx, hy]
  congr 1
  apply Subtype.ext
  funext r
  obtain ⟨M, hM⟩ := hxs r
  obtain ⟨k0, hk0e, hk0⟩ := hys r
  obtain ⟨m, hm, hc⟩ := exists_cut_ge hg (max (max M i0) (nS ζ k0))
  obtain ⟨k, hk, hnk⟩ := timeChange_surj (nS_mono ζ) (nS_step ζ) (nS_unbounded hL hR) k0 m
    ((le_max_right _ _).trans hm)
  have hMm : M ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hi0m : i0 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR k
  rw [hnk] at hd
  have hC' : ∀ i ≤ m, ι (lamId (Zhat ζ) i) = lamId ζ (jdict ζ i) := fun i hi => hC i (hnk ▸ hi)
  have hsm := stageMatch_of_dict (good_stageN ζ k) (good_stageN (Zhat ζ) m) hd
  obtain ⟨-, -, -, -, hpres, -⟩ := lemma_3_8_second hg.1 hc.1
  have hlam : ∀ a, a < (stageN (Zhat ζ) m).E.length → ∃ i ≤ m, lamId (Zhat ζ) i = a :=
    fun a ha => present_is_lam (Zhat ζ) m a ha (hpres a ha).1
  have hcorr : ∀ a, a < (stageN (Zhat ζ) m).E.length → (a ∈ Dh ↔ ι a ∈ canonEdges ζ Dh) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := hlam a ha
    rw [hC' i hi]
    constructor
    · intro h; exact ⟨i, h, rfl⟩
    · rintro ⟨i', hi'D, hi'⟩
      have h1 := lamId_inj ζ hi'
      have h2 := canon_jdict_inj hL hR h1
      rw [← h2]; exact hi'D
  have hsurj : ∀ e, e < (stageN ζ k).E.length → e ∈ canonEdges ζ Dh →
      ∃ a, a < (stageN (Zhat ζ) m).E.length ∧ ι a = e := by
    rintro e he ⟨i', -, rfl⟩
    exact hsm.surj _ he (canon_lam_S1c hL hR i')
  have hroot : lamId (Zhat ζ) i0 < (stageN (Zhat ζ) m).E.length ∧ lamId (Zhat ζ) i0 ∈ Dh :=
    ⟨lamId_lt_ext (Zhat ζ) hi0m, he0⟩
  have hiff := isBallAtSub_iff_of_match_sub (good_stageN ζ k) (good_stageN (Zhat ζ) m) hsm hcorr hsurj
    hroot r (y.1 r)
  rw [hC' i0 hi0m] at hiff
  have hlt : lamId ζ (jdict ζ i0) < (stageN ζ k).E.length :=
    lt_of_lt_of_le hk0e (stageN_E_mono ζ hk)
  obtain ⟨N, A, ⟨K⟩⟩ := p41_exists_ksub (good_stageN ζ k) (canonEdges ζ Dh) ∅
    (r0 := 2 * lamId ζ (jdict ζ i0)) ⟨by omega, by simpa using he'⟩
  obtain ⟨N', A', ⟨K'⟩, hA'⟩ := hiff.1 ⟨N, A, ⟨K⟩, hk0 k hk N A K⟩
  rw [← hA']
  exact hM m hc hMm N' A' K'

/-- **(B), deterministic form.**  The ball limit of the restriction of `M_{0,∞}` to the image of a set `D̂` of
active edges of `M(Ẑ)` is the ball limit of the restriction of `M(Ẑ)` to `D̂`. -/
theorem ballOfSub_hat_half0 {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n)
    (hg : BeadGood (Zhat (shiftSeq ξ (n : ℤ)))) (Dh : Set ℕ)
    (hact : ∀ e ∈ Dh, IsActiveEdge (Zhat (shiftSeq ξ (n : ℤ))) e) {e0 : ℕ} (he0 : e0 ∈ Dh)
    (h0 : edgeEnd (Zhat (shiftSeq ξ (n : ℤ))) e0 false = some 0) :
    ballOfSub (shiftSeq ξ 0) (hatEdgeId ξ n '' Dh) ∅ (hatEdgeId ξ n e0) =
      ballOfSub (Zhat (shiftSeq ξ (n : ℤ))) Dh ∅ e0 := by
  obtain ⟨i0, rfl⟩ := hact e0 he0
  have hG : ZlGoodSeq (shiftSeq ξ (n : ℤ)) := ⟨hc.hL, hc.hR⟩
  have hG0 : ZlGoodSeq (shiftSeq ξ 0) := ⟨hL_of_oscZ hc.hO, hR_of_oscZ hc.hO⟩
  have hn : (((n : ℤ) - 0).toNat : ℕ) = n := by simp
  have hactc : ∀ e ∈ canonEdges (shiftSeq ξ (n : ℤ)) Dh, IsActiveEdge (shiftSeq ξ (n : ℤ)) e := by
    rintro e ⟨i, -, rfl⟩; exact ⟨_, rfl⟩
  have hi0 : lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i0) ∈
      canonEdges (shiftSeq ξ (n : ℤ)) Dh := ⟨i0, he0, rfl⟩
  have hsh := ballOfSub_shift (ξ := ξ) (n := (n : ℤ)) (a := 0) (by positivity) hG hG0
    (canonEdges (shiftSeq ξ (n : ℤ)) Dh) hactc hi0
  rw [hn] at hsh
  have hset : hatEdgeId ξ n '' Dh = shiftEdges ξ (n : ℤ) 0 (canonEdges (shiftSeq ξ (n : ℤ)) Dh) := by
    ext e
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, rfl⟩ := hact a ha
      refine ⟨jdict (shiftSeq ξ (n : ℤ)) i, ⟨i, ha, rfl⟩, ?_⟩
      rw [hn, hatEdgeId_lam]
    · rintro ⟨j, ⟨i, hi, hij⟩, rfl⟩
      refine ⟨_, hi, ?_⟩
      rw [hn, hatEdgeId_lam, lamId_inj _ hij]
  rw [hset, hatEdgeId_lam, hsh]
  exact ballOfSub_hat_canon hc.hL hc.hR hg Dh he0 h0

/-- In a good quadrant map the edges of a side of an infinite geodesic are active. -/
theorem sideEdges_active {ζ : ℕ → Step} (hg : BeadGood ζ) {X : XDPKind} {x : ℕ} {q : ℕ → ℕ}
    (hq : IsInfGeodesic X ζ x q) (side : Bool) :
    ∀ e ∈ SideEdgesHalf ζ (Set.range q) side, IsActiveEdge ζ e := by
  rintro e (⟨i, rfl⟩ | ⟨f, -, h | h⟩)
  · exact (hq.2.1 i).1
  · exact bdLeak_quad_active hg h
  · exact bdLeak_quad_active hg h

/-- **(B), almost surely**, for both sides. -/
theorem ae_ball_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ q : ℕ → ℕ, IsQMostGeodesic left X (Zhat (shiftSeq ξ (n : ℤ))) 0 q → ∀ side : Bool,
        ballOfSub (shiftSeq ξ 0)
          (hatEdgeId ξ n '' SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side)
          ∅ (hatEdgeId ξ n (q 0)) =
        ballOfSub (Zhat (shiftSeq ξ (n : ℤ))) (SideEdgesHalf (Zhat (shiftSeq ξ (n : ℤ))) (Set.range q) side)
          ∅ (q 0) := by
  filter_upwards [cmpCtx_ae W, ae_beadGood_hat_tau W] with ξ hcmp hbg k n hn q hq side
  exact ballOfSub_hat_half0 (hcmp k n hn) (hbg k n hn) _ (sideEdges_active (hbg k n hn) hq.1 side)
    (Or.inl ⟨0, rfl⟩) hq.1.1

end BipolarBusemann.Internal.Section4

end
