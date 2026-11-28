module

public import Mathlib
public import BipolarBusemann.Internal.LocalLimit.BallRF
public import BipolarBusemann.Frozen.KMSW.KSub
public import BipolarBusemann.Frozen.Local.IsBallAtSub

/-!
# `KSub` witnesses: uniqueness and locality in the flags (packet LL-D1)

* `ksubIso`: two `KSub` witnesses for the same `(s, D, Xm, r0)` are isomorphic `RFMap`s;
* `isBallAtSub_unique`: the ball class `c` in `IsBallAtSub r s D Xm r0 c` is unique;
* `ksubCongr`, `isBallAtSub_congr`: a witness for `(D, Xm)` is one for `(D', Xm')` if they agree on the
  edge ids `< s.E.length`, so `IsBallAtSub` depends on `D`, `Xm` only through these finite traces.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Meas

variable {s : KState} {D Xm : Set ℕ} {r0 N N' : ℕ} {A : RFMap N} {A' : RFMap N'}

/-- Two `KSub` witnesses are isomorphic. -/
theorem ksubIso (K : KSub s D Xm r0 A) (K' : KSub s D Xm r0 A') : Nonempty (RFIso A A') := by
  let ε : Fin N ≃ Fin N' := K.e.trans K'.e.symm
  have hv : ∀ x, (K'.e (ε x)).1 = (K.e x).1 := fun x => by simp [ε]
  have hα : ∀ d, ε (A.edgeInv d) = A'.edgeInv (ε d) := fun d => by
    apply K'.e.injective; apply Subtype.ext
    rw [hv, K.edgeInv, K'.edgeInv, hv]
  have hρ : ∀ x, ε (A.rot x) = A'.rot (ε x) := by
    intro x
    obtain ⟨m, hm, e1, mn1⟩ := K.rot x
    obtain ⟨m', hm', e2, mn2⟩ := K'.rot (ε x)
    rw [hv x] at e2 mn2
    apply K'.e.injective
    apply Subtype.ext
    rw [hv]
    rcases lt_trichotomy m m' with h | h | h
    · exact absurd ⟨(K.e (A.rot x)).2.1, (K.e (A.rot x)).2.2⟩ (mn2 m hm h _ e1)
    · subst h; rw [e1] at e2; exact (Option.some.inj e2)
    · exact absurd ⟨(K'.e (A'.rot (ε x))).2.1, (K'.e (A'.rot (ε x))).2.2⟩ (mn1 m' hm' h _ e2)
  have hmiss : ∀ d, A.missing d = A'.missing (ε d) := fun d => by
    have h1 := K.missing d
    have h2 := K'.missing (ε d)
    rw [hv] at h2
    exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
  refine ⟨{ e := ε, edgeInv := hα, rot := hρ, missing := hmiss, tail := ?_, root := ?_ }⟩
  · intro d
    have h1 := K.tail d
    have h2 := K'.tail (ε d)
    rw [hv, ← hmiss] at h2
    exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
  · apply K'.e.injective; apply Subtype.ext
    rw [hv, K.root, K'.root]

/-- The ball class of a restriction is unique. -/
theorem isBallAtSub_unique {r : ℕ} {c c' : BallClass} (h : IsBallAtSub r s D Xm r0 c)
    (h' : IsBallAtSub r s D Xm r0 c') : c = c' := by
  obtain ⟨N, A, ⟨K⟩, rfl⟩ := h
  obtain ⟨N', A', ⟨K'⟩, rfl⟩ := h'
  obtain ⟨φ⟩ := ksubIso K K'
  exact (Internal.LocalLimit.Ball.ballCls_eq_of_iso A A' φ r).symm

variable {D' Xm' : Set ℕ}

/-- A witness for `(D, Xm)` is a witness for `(D', Xm')` if they agree below `s.E.length`. -/
def ksubCongr (K : KSub s D Xm r0 A) (hD : ∀ e, e < s.E.length → (e ∈ D ↔ e ∈ D'))
    (hX : ∀ e, e < s.E.length → (e ∈ Xm ↔ e ∈ Xm')) : KSub s D' Xm' r0 A where
  e := K.e.trans (Equiv.subtypeEquivRight fun d => by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hD _ (by omega)).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hD _ (by omega)).2 h2⟩)
  edgeInv x := by simpa using K.edgeInv x
  rot x := by
    obtain ⟨m, hm, e1, mn⟩ := K.rot x
    refine ⟨m, hm, by simpa using e1, fun j hj hjm y hy hy' => mn j hj hjm y (by simpa using hy) ?_⟩
    exact ⟨hy'.1, (hD _ (by omega)).2 hy'.2⟩
  missing x := by
    have h := K.missing x
    have hl := (K.e x).2.1
    simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
    rw [h, hX _ (by omega)]
  tail x := by simpa using K.tail x
  root := by simpa using K.root

theorem isBallAtSub_congr (hD : ∀ e, e < s.E.length → (e ∈ D ↔ e ∈ D'))
    (hX : ∀ e, e < s.E.length → (e ∈ Xm ↔ e ∈ Xm')) (r : ℕ) (c : BallClass) :
    IsBallAtSub r s D Xm r0 c ↔ IsBallAtSub r s D' Xm' r0 c := by
  constructor
  · rintro ⟨N, A, ⟨K⟩, h⟩; exact ⟨N, A, ⟨ksubCongr K hD hX⟩, h⟩
  · rintro ⟨N, A, ⟨K⟩, h⟩
    exact ⟨N, A, ⟨ksubCongr K (fun e he => (hD e he).symm) (fun e he => (hX e he).symm)⟩, h⟩

end Meas

end BipolarBusemann

end
