module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Transfer
public import BipolarBusemann.Internal.Section4.Prop41LawBall

/-!
# Lemma 4.5, restriction of a stage match to an edge subset (packet B9a)

The committed `ksub_transfer` / `isBallAtSub_iff_of_match` / `ballOfSub_eq_of_match` (`Lemma413Transfer`)
compare the restriction of a stage `s` to the edge set `D` with the whole map of the stage `sh`.  Here they are
generalised to a sub-edge set `Dh` of `sh` (and its image `D'` in `s`), rooted at an arbitrary edge:

* `rot_transfer`: a first return of the rotation of `sh` to the darts of `Dh` is a first return of the rotation
  of `s` to the darts of `D'`;
* `ksub_transfer_sub`: a restriction witness of `sh` to `Dh` is one of `s` to `D'`;
* `isBallAtSub_iff_of_match_sub`, `ballOfSub_eq_of_match_sub`: equality of the ball classes and of the limits.
-/

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball KState

theorem rotIter_lt {s : KState} (hs : KState.Good s) :
    ∀ (m x y : ℕ), x < 2 * s.E.length → s.rotIter? m x = some y → y < 2 * s.E.length := by
  intro m
  induction m with
  | zero => intro x y hx h; simp [KState.rotIter?] at h; subst h; exact hx
  | succ m ih =>
    intro x y hx h
    have h' : ((s.rotIter? m x).bind s.leftNb) = some y := h
    cases hw : s.rotIter? m x with
    | none => rw [hw] at h'; simp at h'
    | some w =>
      rw [hw] at h'
      exact KState.leftNb_lt hs (ih x w hx hw) h'

/-- A first return of the rotation of `sh` to `Dh`-darts transfers to a first return of `s` to `D'`-darts. -/
theorem rot_transfer {s sh : KState} {D Dh D' : Set ℕ} {ι : ℕ → ℕ} (hsh : KState.Good sh)
    (h : StageMatch s sh D ι) (hcorr : ∀ a, a < sh.E.length → (a ∈ Dh ↔ ι a ∈ D'))
    (hsurj : ∀ e, e < s.E.length → e ∈ D' → ∃ a, a < sh.E.length ∧ ι a = e) :
    ∀ m : ℕ, 0 < m → ∀ x z : ℕ, x < 2 * sh.E.length → sh.rotIter? m x = some z →
      (∀ j, 0 < j → j < m → ∀ y, sh.rotIter? j x = some y → ¬ (y < 2 * sh.E.length ∧ y / 2 ∈ Dh)) →
      ∃ M, 0 < M ∧ s.rotIter? M (dPhi ι x) = some (dPhi ι z) ∧
        ∀ J, 0 < J → J < M → ∀ y, s.rotIter? J (dPhi ι x) = some y →
          ¬ (y < 2 * s.E.length ∧ y / 2 ∈ D') := by
  have hD' : ∀ y, y < 2 * s.E.length → y / 2 ∈ D' → y / 2 ∈ D := by
    intro y hy hyD
    obtain ⟨a, ha, hia⟩ := hsurj (y / 2) (by omega) hyD
    rw [← hia]; exact (h.rng a ha).2
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro x z hx hz hmin
    have hz1 : sh.leftNb x = some z := by simpa [KState.rotIter?] using hz
    obtain ⟨M, hM, hMr, hMin⟩ := h.rot x z hx hz1
    refine ⟨M, hM, hMr, fun J hJ hJM y hy => ?_⟩
    intro ⟨h1, h2⟩
    exact hMin J hJ hJM y hy ⟨h1, hD' y h1 h2⟩
  | succ m hm ih =>
    intro x z hx hz hmin
    have hz' : ((sh.rotIter? m x).bind sh.leftNb) = some z := hz
    cases hw : sh.rotIter? m x with
    | none => rw [hw] at hz'; simp at hz'
    | some w =>
      rw [hw] at hz'
      have hz1 : sh.leftNb w = some z := hz'
      have hwlt : w < 2 * sh.E.length := rotIter_lt hsh m x w hx hw
      obtain ⟨M1, hM1, hM1r, hM1min⟩ := ih x w hx hw (fun j hj hjm y hy => hmin j hj (by omega) y hy)
      obtain ⟨M2, hM2, hM2r, hM2min⟩ := h.rot w z hwlt hz1
      refine ⟨M1 + M2, by omega, ?_, fun J hJ hJM y hy => ?_⟩
      · rw [rotIter_add, hM1r]; exact hM2r
      · intro ⟨hy1, hy2⟩
        rcases lt_trichotomy J M1 with hJ1 | hJ1 | hJ1
        · exact hM1min J hJ hJ1 y hy ⟨hy1, hy2⟩
        · subst hJ1
          rw [hM1r] at hy
          obtain rfl := Option.some.inj hy
          have hmem := hmin m hm (by omega) w hw
          apply hmem
          refine ⟨hwlt, ?_⟩
          have e1 : dPhi ι w / 2 = ι (w / 2) := dPhi_div ι w
          rw [e1] at hy2
          obtain ⟨a, ha, hia⟩ := hsurj (ι (w / 2)) (h.rng (w / 2) (by omega)).1 hy2
          have : a = w / 2 := h.inj a (w / 2) ha (by omega) hia
          subst this
          exact (hcorr _ ha).2 hy2
        · obtain ⟨J', rfl⟩ := Nat.exists_eq_add_of_lt hJ1
          have hy2' : s.rotIter? (M1 + (J' + 1)) (dPhi ι x) = some y := by
            rw [← Nat.add_assoc]; exact hy
          rw [rotIter_add, hM1r] at hy2'
          have hy' : s.rotIter? (J' + 1) (dPhi ι w) = some y := hy2'
          exact hM2min (J' + 1) (by omega) (by omega) y hy' ⟨hy1, hD' y hy1 hy2⟩

/-- **Transfer of restriction witnesses to a sub-edge set.** -/
theorem ksub_transfer_sub {s sh : KState} {D Dh D' : Set ℕ} {ι : ℕ → ℕ} {e0 : ℕ}
    (hsh : KState.Good sh) (h : StageMatch s sh D ι)
    (hcorr : ∀ a, a < sh.E.length → (a ∈ Dh ↔ ι a ∈ D'))
    (hsurj : ∀ e, e < s.E.length → e ∈ D' → ∃ a, a < sh.E.length ∧ ι a = e)
    {N : ℕ} {A : RFMap N} (K : KSub sh Dh ∅ (2 * e0) A) :
    Nonempty (KSub s D' ∅ (2 * ι e0) A) := by
  have hmem : ∀ d : {d : ℕ // d < 2 * sh.E.length ∧ d / 2 ∈ Dh},
      dPhi ι d.1 < 2 * s.E.length ∧ dPhi ι d.1 / 2 ∈ D' := by
    intro d
    have hlt : d.1 / 2 < sh.E.length := by have := d.2.1; omega
    have h1 := h.rng (d.1 / 2) hlt
    rw [dPhi_div]
    refine ⟨?_, (hcorr _ hlt).1 d.2.2⟩
    unfold dPhi
    omega
  let Ψf : {d : ℕ // d < 2 * sh.E.length ∧ d / 2 ∈ Dh} →
      {d : ℕ // d < 2 * s.E.length ∧ d / 2 ∈ D'} := fun d => ⟨dPhi ι d.1, hmem d⟩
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
      obtain ⟨a, ha, hia⟩ := hsurj (y.1 / 2) (by have := y.2.1; omega) y.2.2
      have haD : a ∈ Dh := (hcorr a ha).2 (by rw [hia]; exact y.2.2)
      refine ⟨⟨2 * a + y.1 % 2, by omega, by rw [show (2 * a + y.1 % 2) / 2 = a by omega]; exact haD⟩, ?_⟩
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
    obtain ⟨M, hM, hMr, hMmin⟩ := rot_transfer hsh h hcorr hsurj m hm (K.e x).1 (K.e (A.rot x)).1 hd e1 mn
    exact ⟨M, hM, hMr, hMmin⟩
  · intro x
    rw [K.missing x, hval, dPhi_div]
    have hd := (K.e x).2.1
    have ha : (K.e x).1 / 2 < sh.E.length := by omega
    have h1 := KState.E_getElem?_missing (s := sh) hd
    have h2 := KState.E_getElem?_missing (s := s) (d := 2 * ι ((K.e x).1 / 2))
      (by have := (h.rng _ ha).1; omega)
    rw [show 2 * ι ((K.e x).1 / 2) / 2 = ι ((K.e x).1 / 2) by omega] at h2
    rw [h1, h2, h.flag _ ha]
    simp
  · intro x
    rw [K.tail x, hval, dPhi_mod]
  · rw [hval, K.root]
    unfold dPhi
    simp

/-- Under `StageMatch`, the radius-`r` ball classes of the restriction of `s` to `D'` and of `sh` to `Dh` agree. -/
theorem isBallAtSub_iff_of_match_sub {s sh : KState} {D Dh D' : Set ℕ} {ι : ℕ → ℕ} {e0 : ℕ}
    (hs : KState.Good s) (hsh : KState.Good sh) (h : StageMatch s sh D ι)
    (hcorr : ∀ a, a < sh.E.length → (a ∈ Dh ↔ ι a ∈ D'))
    (hsurj : ∀ e, e < s.E.length → e ∈ D' → ∃ a, a < sh.E.length ∧ ι a = e)
    (hroot : e0 < sh.E.length ∧ e0 ∈ Dh) (r : ℕ) (c : BallClass) :
    IsBallAtSub r s D' ∅ (2 * ι e0) c ↔ IsBallAtSub r sh Dh ∅ (2 * e0) c := by
  constructor
  · rintro ⟨N, A, ⟨K⟩, hc⟩
    obtain ⟨N0, A0, ⟨K0⟩⟩ := p41_exists_ksub hsh Dh ∅ (r0 := 2 * e0)
      ⟨by omega, by simpa using hroot.2⟩
    obtain ⟨K0'⟩ := ksub_transfer_sub hsh h hcorr hsurj K0
    have h1 := ksub_ball_eq hs hs K K0' (fun _ hx => hx) le_rfl r (fun _ => True)
      (fun _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y hy _ hD => ⟨hy, hD⟩)
      (fun _ _ _ => Iff.rfl)
    exact ⟨N0, A0, ⟨K0⟩, by rw [h1, hc]⟩
  · rintro ⟨N, A, ⟨K⟩, hc⟩
    exact ⟨N, A, ksub_transfer_sub hsh h hcorr hsurj K, hc⟩

/-- **Equality of the ball limits of sub-edge sets along a time change.** -/
theorem ballOfSub_eq_of_match_sub {ζ ζ' : ℕ → Step} {D Dh D' : Set ℕ} {e e0 : ℕ} (n : ℕ → ℕ)
    (hmono : Monotone n) (hstep : ∀ k, n (k + 1) ≤ n k + 1) (hunb : ∀ M, ∃ k, M ≤ n k)
    (he0 : e0 ∈ Dh) (hroot : ∃ k1, ∀ k, k1 ≤ k → e0 < (stageN ζ' (n k)).E.length)
    (hm : ∀ k, ∃ ι, StageMatch (stageN ζ k) (stageN ζ' (n k)) D ι ∧ ι e0 = e ∧
      (∀ a, a < (stageN ζ' (n k)).E.length → (a ∈ Dh ↔ ι a ∈ D')) ∧
      (∀ e', e' < (stageN ζ k).E.length → e' ∈ D' → ∃ a, a < (stageN ζ' (n k)).E.length ∧ ι a = e')) :
    ballOfSub ζ D' ∅ e = ballOfSub ζ' Dh ∅ e0 := by
  obtain ⟨k1, hk1⟩ := hroot
  unfold ballOfSub
  congr 1
  funext r c
  apply propext
  have key : ∀ k, k1 ≤ k → (IsBallAtSub r (stageN ζ k) D' ∅ (2 * e) c ↔
      IsBallAtSub r (stageN ζ' (n k)) Dh ∅ (2 * e0) c) := fun k hk => by
    obtain ⟨ι, hι, hrt, hc, hs⟩ := hm k
    rw [← hrt]
    exact isBallAtSub_iff_of_match_sub (KState.good_stageN ζ k) (KState.good_stageN ζ' (n k)) hι hc hs
      ⟨hk1 k hk, he0⟩ r c
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨n (max K k1), fun m hm' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := timeChange_surj hmono hstep hunb (max K k1) m hm'
    exact (key k (le_trans (le_max_right _ _) hk)).mp (hK k (le_trans (le_max_left _ _) hk))
  · rintro ⟨M, hM⟩
    obtain ⟨K, hK⟩ := hunb M
    refine ⟨max K k1, fun k hk => ?_⟩
    exact (key k (le_trans (le_max_right _ _) hk)).mpr
      (hM (n k) (le_trans hK (hmono (le_trans (le_max_left _ _) hk))))

end BipolarBusemann.Internal.Section4

end
