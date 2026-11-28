module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Section4.Lemma413Zhat
public import BipolarBusemann.Internal.Quadrant.Prop37BallStab2
public import BipolarBusemann.Internal.Quadrant.BeadRestrictStep
public import BipolarBusemann.Frozen.Local.ballOfHalf

/-!
# Lemma 4.13 (packet B3F), BR2: reduction to a stage-level dart dictionary

`StageMatch s ŝ D ι`: the edge map `ι` identifies the map of the state `ŝ` with the restriction of the map
of the state `s` to the edges with ids in `D` (a bijection of edge ids onto `D`, preserving the flags and
the root, and such that the rotation of `ŝ` is the first return of the rotation of `s` to the darts of `D`).

* `ksub_transfer`: under `StageMatch`, every `KSub` witness of `ŝ` (all edges) is a `KSub` witness of the
  restriction of `s` to `D`;
* `isBallAtSub_iff_of_match`: hence the radius-`r` ball classes agree;
* `ballOfSub_eq_of_match`: if the stages of `ζ` match the stages of `ζ'` along a monotone, surjective and
  unbounded time change, then `ballOfSub ζ D ∅ 0 = ballOfSub ζ' univ ∅ 0`;
* `BR2_of_match` (conditional helper): BR2, `hatMap ζ = ballOfHalf (Zhat ζ)`, follows from `StageMatch`
  between `stageN ζ k` and `stageN (Zhat ζ) (nS ζ k)` for the `S_1`-created edges, where `nS ζ k` counts
  the `S_1` steps among the first `k` steps.

`stageMatch_init` is the non-vacuity lemma for `StageMatch` (stage `0`).  The hypothesis of `BR2_of_match`
for all `k` is proved in `Lemma413BR2` (`stageMatch_all`), not in this file.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant

/-- The dart map induced by an edge map. -/
def dPhi (ι : ℕ → ℕ) (d : ℕ) : ℕ := 2 * ι (d / 2) + d % 2

theorem dPhi_div (ι : ℕ → ℕ) (d : ℕ) : dPhi ι d / 2 = ι (d / 2) := by
  unfold dPhi; omega

theorem dPhi_mod (ι : ℕ → ℕ) (d : ℕ) : dPhi ι d % 2 = d % 2 := by
  unfold dPhi; omega

theorem dPhi_xor (ι : ℕ → ℕ) (d : ℕ) : dPhi ι (d ^^^ 1) = dPhi ι d ^^^ 1 := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [KState.xor1_even]
    have h1 : dPhi ι (2 * k + 1) = 2 * ι k + 1 := by
      unfold dPhi; rw [show (2 * k + 1) / 2 = k by omega]; omega
    have h2 : dPhi ι (2 * k) = 2 * ι k := by
      unfold dPhi; rw [show (2 * k) / 2 = k by omega]; omega
    rw [h1, h2, KState.xor1_even]
  · rw [KState.xor1_odd]
    have h1 : dPhi ι (2 * k + 1) = 2 * ι k + 1 := by
      unfold dPhi; rw [show (2 * k + 1) / 2 = k by omega]; omega
    have h2 : dPhi ι (2 * k) = 2 * ι k := by
      unfold dPhi; rw [show (2 * k) / 2 = k by omega]; omega
    rw [h1, h2, KState.xor1_odd]

/-- The map of `ŝ` is the restriction of the map of `s` to the edges in `D`, through the edge map `ι`. -/
structure StageMatch (s ŝ : KState) (D : Set ℕ) (ι : ℕ → ℕ) : Prop where
  inj : ∀ a b, a < ŝ.E.length → b < ŝ.E.length → ι a = ι b → a = b
  rng : ∀ a, a < ŝ.E.length → ι a < s.E.length ∧ ι a ∈ D
  surj : ∀ e, e < s.E.length → e ∈ D → ∃ a, a < ŝ.E.length ∧ ι a = e
  flag : ∀ a, a < ŝ.E.length → (s.edge (ι a)).missing = (ŝ.edge a).missing
  root : ι 0 = 0
  rot : ∀ x z, x < 2 * ŝ.E.length → ŝ.leftNb x = some z →
    ∃ m, 0 < m ∧ s.rotIter? m (dPhi ι x) = some (dPhi ι z) ∧
      ∀ j, 0 < j → j < m → ∀ y, s.rotIter? j (dPhi ι x) = some y →
        ¬ (y < 2 * s.E.length ∧ y / 2 ∈ D)

/-- Non-vacuity of `StageMatch`: the initial stage against itself. -/
theorem stageMatch_init (D : Set ℕ) (h0 : (0 : ℕ) ∈ D) :
    StageMatch KState.init KState.init D id := by
  have hg := KState.Good.init
  refine ⟨fun a b _ _ h => h, fun a ha => ?_, fun e he _ => ⟨e, he, rfl⟩, fun a _ => rfl, rfl, ?_⟩
  · simp only [KState.init, List.length_singleton] at ha
    have : a = 0 := by omega
    subst this
    exact ⟨by simp [KState.init], h0⟩
  · intro x z hx hz
    refine ⟨1, Nat.one_pos, ?_, fun j h1 h2 => by omega⟩
    have h1 : dPhi id x = x := by unfold dPhi; simp; omega
    have h2 : dPhi id z = z := by unfold dPhi; simp; omega
    rw [h1, h2]
    simp [KState.rotIter?, hz]

/-- **Transfer of restriction witnesses.** -/
theorem ksub_transfer {s ŝ : KState} {D : Set ℕ} {ι : ℕ → ℕ} (hŝ : KState.Good ŝ)
    (h : StageMatch s ŝ D ι) {N : ℕ} {A : RFMap N} (K : KSub ŝ Set.univ ∅ 0 A) :
    Nonempty (KSub s D ∅ 0 A) := by
  have hmem : ∀ d : {d : ℕ // d < 2 * ŝ.E.length ∧ d / 2 ∈ (Set.univ : Set ℕ)},
      dPhi ι d.1 < 2 * s.E.length ∧ dPhi ι d.1 / 2 ∈ D := by
    intro d
    have h1 := h.rng (d.1 / 2) (by have := d.2.1; omega)
    rw [dPhi_div]
    refine ⟨?_, h1.2⟩
    unfold dPhi
    omega
  let Ψf : {d : ℕ // d < 2 * ŝ.E.length ∧ d / 2 ∈ (Set.univ : Set ℕ)} →
      {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D} := fun d => ⟨dPhi ι d.1, hmem d⟩
  have hbij : Function.Bijective Ψf := by
    constructor
    · intro d d' hdd
      have h1 : dPhi ι d.1 = dPhi ι d'.1 := congrArg Subtype.val hdd
      have h2 : ι (d.1 / 2) = ι (d'.1 / 2) := by
        have := congrArg (· / 2) h1
        simpa [dPhi_div] using this
      have h3 : d.1 % 2 = d'.1 % 2 := by
        have := congrArg (· % 2) h1
        simpa [dPhi_mod] using this
      have h4 := h.inj _ _ (by have := d.2.1; omega) (by have := d'.2.1; omega) h2
      apply Subtype.ext
      omega
    · intro y
      obtain ⟨a, ha, hia⟩ := h.surj (y.1 / 2) (by have := y.2.1; omega) y.2.2
      refine ⟨⟨2 * a + y.1 % 2, by omega, trivial⟩, ?_⟩
      apply Subtype.ext
      show dPhi ι (2 * a + y.1 % 2) = y.1
      unfold dPhi
      rw [show (2 * a + y.1 % 2) / 2 = a by omega, hia]
      omega
  let Ψ := Equiv.ofBijective Ψf hbij
  have hval : ∀ x : Fin N, ((K.e.trans Ψ) x).1 = dPhi ι (K.e x).1 := fun x => rfl
  refine ⟨⟨K.e.trans Ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [hval, hval, K.edgeInv, dPhi_xor]
  · intro x
    rw [hval, hval]
    obtain ⟨m, hm, e1, mn⟩ := K.rot x
    have hd := (K.e x).2.1
    have hleft : ŝ.leftNb (K.e x).1 = some (K.e (A.rot x)).1 := by
      rcases Nat.lt_or_ge 1 m with h1 | h1
      · exfalso
        obtain ⟨w, hw⟩ := KState.rotIter_some_of_le (show 1 ≤ m by omega) e1
        have hw' : ŝ.leftNb (K.e x).1 = some w := by simpa [KState.rotIter?] using hw
        exact mn 1 Nat.one_pos h1 w hw ⟨KState.leftNb_lt hŝ hd hw', trivial⟩
      · have : m = 1 := by omega
        subst this
        simpa [KState.rotIter?] using e1
    exact h.rot _ _ hd hleft
  · intro x
    rw [K.missing x, hval, dPhi_div]
    have hd := (K.e x).2.1
    have ha : (K.e x).1 / 2 < ŝ.E.length := by omega
    have h1 := KState.E_getElem?_missing (s := ŝ) hd
    have h2 := KState.E_getElem?_missing (s := s) (d := 2 * ι ((K.e x).1 / 2))
      (by have := (h.rng _ ha).1; omega)
    rw [show 2 * ι ((K.e x).1 / 2) / 2 = ι ((K.e x).1 / 2) by omega] at h2
    rw [h1, h2, h.flag _ ha]
    simp
  · intro x
    rw [K.tail x, hval, dPhi_mod]
  · rw [hval, K.root]
    unfold dPhi
    simp [h.root]

/-- Under `StageMatch` the radius-`r` ball classes of the two rooted maps agree. -/
theorem isBallAtSub_iff_of_match {s ŝ : KState} {D : Set ℕ} {ι : ℕ → ℕ} (hs : KState.Good s)
    (hŝ : KState.Good ŝ) (h : StageMatch s ŝ D ι) (r : ℕ) (c : BallClass) :
    IsBallAtSub r s D ∅ 0 c ↔ IsBallAtSub r ŝ Set.univ ∅ 0 c := by
  constructor
  · rintro ⟨N, A, ⟨K⟩, hc⟩
    obtain ⟨N0, A0, ⟨K0⟩⟩ := exists_ksub hŝ Set.univ (r0 := 0)
      ⟨by have := hŝ.E_pos; omega, trivial⟩
    obtain ⟨K0'⟩ := ksub_transfer hŝ h K0
    have h1 := ksub_ball_eq hs hs K K0' (fun _ hx => hx) le_rfl r (fun _ => True)
      (fun _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y hy _ hD => ⟨hy, hD⟩)
      (fun _ _ _ => Iff.rfl)
    exact ⟨N0, A0, ⟨K0⟩, by rw [h1, hc]⟩
  · rintro ⟨N, A, ⟨K⟩, hc⟩
    exact ⟨N, A, ksub_transfer hŝ h K, hc⟩

theorem timeChange_surj {n : ℕ → ℕ} (hmono : Monotone n) (hstep : ∀ k, n (k + 1) ≤ n k + 1)
    (hunb : ∀ M, ∃ k, M ≤ n k) (K : ℕ) : ∀ m, n K ≤ m → ∃ k, K ≤ k ∧ n k = m := by
  classical
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨K, le_rfl, rfl⟩
  | succ m hm ih =>
    obtain ⟨k, hk, hnk⟩ := ih
    have hex : ∃ k', m + 1 ≤ n k' := hunb (m + 1)
    have hspec := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      have := hmono (Nat.zero_le K)
      omega
    obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show k' < Nat.find hex by omega)
    rw [hk'] at hspec
    have h1 := hstep k'
    refine ⟨k' + 1, ?_, by omega⟩
    by_contra hcon
    have := hmono (show k' + 1 ≤ K by omega)
    omega

/-- **Equality of the ball limits along a time change.** -/
theorem ballOfSub_eq_of_match {ζ ζ' : ℕ → Step} {D : Set ℕ} (n : ℕ → ℕ) (hmono : Monotone n)
    (hstep : ∀ k, n (k + 1) ≤ n k + 1) (hunb : ∀ M, ∃ k, M ≤ n k)
    (hm : ∀ k, ∃ ι, StageMatch (stageN ζ k) (stageN ζ' (n k)) D ι) :
    ballOfSub ζ D ∅ 0 = ballOfSub ζ' Set.univ ∅ 0 := by
  unfold ballOfSub
  congr 1
  funext r c
  apply propext
  simp only [Nat.mul_zero]
  have key : ∀ k, IsBallAtSub r (stageN ζ k) D ∅ 0 c ↔
      IsBallAtSub r (stageN ζ' (n k)) Set.univ ∅ 0 c := fun k => by
    obtain ⟨ι, hι⟩ := hm k
    exact isBallAtSub_iff_of_match (KState.good_stageN ζ k) (KState.good_stageN ζ' (n k)) hι r c
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨n K, fun m hm' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := timeChange_surj hmono hstep hunb K m hm'
    exact (key k).mp (hK k hk)
  · rintro ⟨M, hM⟩
    obtain ⟨K, hK⟩ := hunb M
    exact ⟨K, fun k hk => (key k).mpr (hM (n k) (le_trans hK (hmono hk)))⟩

/-- The number of `S_1` steps among the first `k` steps of `ζ` (the time of `Ẑ` at time `k` of `Z`). -/
noncomputable def nS (ζ : ℕ → Step) (k : ℕ) : ℕ := by
  classical
  exact Nat.count (· ∈ IdxSet ζ) k

theorem nS_mono (ζ : ℕ → Step) : Monotone (nS ζ) := by
  classical
  unfold nS
  exact Nat.count_monotone _

theorem nS_step (ζ : ℕ → Step) (k : ℕ) : nS ζ (k + 1) ≤ nS ζ k + 1 := by
  classical
  unfold nS
  rw [Nat.count_succ]
  split_ifs <;> omega

theorem nS_unbounded {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (M : ℕ) : ∃ k, M ≤ nS ζ k := by
  classical
  refine ⟨Nat.nth (· ∈ IdxSet ζ) M, ?_⟩
  unfold nS
  exact (Nat.count_nth_of_infinite (p := (· ∈ IdxSet ζ)) (idxSet_infinite hL hR) M).ge

/-- **BR2, conditional on the stage-level dart dictionary.**  If for every `k` the stage `stageN (Zhat ζ)
(nS ζ k)` is the restriction of the stage `stageN ζ k` to the `S_1`-created edges, then
`hatMap ζ = ballOfHalf (Zhat ζ)`. -/
theorem BR2_of_match {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (hm : ∀ k, ∃ ι, StageMatch (stageN ζ k) (stageN (Zhat ζ) (nS ζ k)) {e | S1c ζ e} ι) :
    hatMap ζ = ballOfHalf (Zhat ζ) := by
  have h0 : ∀ ζ' : ℕ → Step, lamId ζ' 0 = 0 := fun ζ' => by
    simp [lamId, stageN, KState.init, KState.active]
  unfold hatMap ballOfHalf
  rw [hatEdges_eq_S1c hL hR, h0, h0]
  exact ballOfSub_eq_of_match (nS ζ) (nS_mono ζ) (nS_step ζ) (nS_unbounded hL hR) hm

end BipolarBusemann.Internal.Section4

end
