module

public import Mathlib
public import BipolarBusemann.Internal.Section4.PlaneRotPerm

/-!
# `BallDet`, G2 core: first returns of a permutation with one inserted block per cycle (packet BALLDET-F)

Abstract (permutation) form of the attachment step.  `σ` is a permutation of a finite set (the rotation of the later
stage), `O` the old elements, `P` the elements of the piece, `Top` the possible insertion corners.  Hypotheses
(`GlueSys`): an old element that is not a corner is followed by an old element, and a cycle contains at most one
corner.  Hence a cycle with a corner `d` is `d`, a block of non-old elements, then old elements back to `d`
(`GlueSys.old_after`).

`FRet σ Q x y`: `y` is the first return of `σ` from `x` to `Q`.  With `E = O ∪ P`:

* `GlueSys.fret_old`: from an old non-corner element, the first return to `E` is the successor;
* `GlueSys.fret_top`: from a corner `d` with an anchor `s ∈ O ∩ P` before it: the first return to `E` is the first
  return `y` of `s` to `P` if `y` is not old, and the old successor of `d` otherwise;
* `GlueSys.fret_new`: from a non-old element `x` of `P` with first return `y` to `P`: the first return to `E` is `y`
  if `y` is not old, and the old successor of the corner of the cycle otherwise.
-/

@[expose] public section

namespace BipolarBusemann

open Equiv

variable {β : Type*}

/-- `y` is the first return of the permutation `σ`, started at `x`, to the set `Q`. -/
def FRet (σ : Perm β) (Q : β → Prop) (x y : β) : Prop :=
  ∃ m, 0 < m ∧ (σ ^ m) x = y ∧ Q y ∧ ∀ j, 0 < j → j < m → ¬ Q ((σ ^ j) x)

theorem FRet.unique {σ : Perm β} {Q : β → Prop} {x y y' : β} (h : FRet σ Q x y) (h' : FRet σ Q x y') :
    y = y' := by
  obtain ⟨m, hm, rfl, hQ, hmin⟩ := h
  obtain ⟨m', hm', rfl, hQ', hmin'⟩ := h'
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd hQ (hmin' m hm hlt)
  · rw [heq]
  · exact absurd hQ' (hmin m' hm' hgt)

/-- First return along an orbit. -/
theorem fret_of_orbit {σ : Perm β} {Q : β → Prop} {x : β} {a b : ℕ} (hab : a < b) (hQ : Q ((σ ^ b) x))
    (hmin : ∀ c, a < c → c < b → ¬ Q ((σ ^ c) x)) : FRet σ Q ((σ ^ a) x) ((σ ^ b) x) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have e : ∀ j, (σ ^ j) ((σ ^ a) x) = (σ ^ (a + j)) x := fun j => by
    rw [← Perm.mul_apply, ← pow_add, add_comm]
  refine ⟨m, by omega, e m, hQ, fun j hj hjm => ?_⟩
  rw [e j]
  exact hmin (a + j) (by omega) (by omega)

theorem fret_of_orbit0 {σ : Perm β} {Q : β → Prop} {x : β} {b : ℕ} (hb : 0 < b) (hQ : Q ((σ ^ b) x))
    (hmin : ∀ c, 0 < c → c < b → ¬ Q ((σ ^ c) x)) : FRet σ Q x ((σ ^ b) x) := by
  have := fret_of_orbit (σ := σ) (x := x) (a := 0) hb hQ hmin
  simpa using this

/-- The hypotheses of the attachment step. -/
structure GlueSys (σ : Perm β) (O Top : β → Prop) : Prop where
  topO : ∀ x, Top x → O x
  step : ∀ x, O x → ¬ Top x → O (σ x)
  uniq : ∀ x x', Top x → Top x' → σ.SameCycle x x' → x = x'

namespace GlueSys

variable {σ : Perm β} {O Top P : β → Prop}

/-- Along the orbit of an old element the elements are old until a corner is met. -/
theorem old_orbit (G : GlueSys σ O Top) {y : β} (hy : O y) :
    ∀ i, (∃ j, j < i ∧ Top ((σ ^ j) y)) ∨ O ((σ ^ i) y) := by
  intro i
  induction i with
  | zero => right; simpa using hy
  | succ i ih =>
    rcases ih with ⟨j, hj, hT⟩ | hO
    · exact Or.inl ⟨j, by omega, hT⟩
    · by_cases hT : Top ((σ ^ i) y)
      · exact Or.inl ⟨i, by omega, hT⟩
      · right
        rw [pow_succ', Perm.mul_apply]
        exact G.step _ hO hT

/-- **Shape of a cycle with a corner.**  After the first return `σ^m₀ d` to the old elements, the elements
`σ^i d`, `m₀ ≤ i ≤ L`, are old, where `L` is at most the period of `d`. -/
theorem old_after (G : GlueSys σ O Top) {d : β} (hd : Top d) {m₀ L : ℕ} (hm₀ : 0 < m₀)
    (hO : O ((σ ^ m₀) d)) (hL : ∀ j, 0 < j → j < L → (σ ^ j) d ≠ d) :
    ∀ i, m₀ ≤ i → i ≤ L → O ((σ ^ i) d) := by
  intro i hi hiL
  obtain ⟨k, rfl⟩ : ∃ k, i = m₀ + k := ⟨i - m₀, by omega⟩
  have e : ∀ j, (σ ^ j) ((σ ^ m₀) d) = (σ ^ (m₀ + j)) d := fun j => by
    rw [← Perm.mul_apply, ← pow_add, add_comm]
  rcases G.old_orbit hO k with ⟨j, hj, hT⟩ | h
  · exfalso
    rw [e j] at hT
    have hsc : σ.SameCycle d ((σ ^ (m₀ + j)) d) := ⟨((m₀ + j : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have heq := G.uniq _ _ hd hT hsc
    exact hL (m₀ + j) (by omega) (by omega) heq.symm
  · rw [e k] at h; exact h

/-- The least period of an element of a finite set. -/
theorem exists_period [Finite β] (σ : Perm β) (d : β) :
    ∃ L, 0 < L ∧ (σ ^ L) d = d ∧ ∀ j, 0 < j → j < L → (σ ^ j) d ≠ d := by
  classical
  have hex : ∃ L, 0 < L ∧ (σ ^ L) d = d :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj hjL h => Nat.find_min hex hjL ⟨hj, h⟩⟩

theorem pow_period_of_sameOrbit {σ : Perm β} {d s : β} {a L : ℕ} (ha : (σ ^ a) s = d)
    (hL : (σ ^ L) d = d) : (σ ^ L) s = s := by
  have : (σ ^ a) ((σ ^ L) s) = (σ ^ a) s := by
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, ha, hL]
  exact (σ ^ a).injective this

/-- From an old element that is not a corner, the first return to `E = O ∪ P` is the successor. -/
theorem fret_old (G : GlueSys σ O Top) {x : β} (hx : O x) (hT : ¬ Top x) :
    FRet σ (fun z => O z ∨ P z) x (σ x) :=
  ⟨1, Nat.one_pos, by simp, Or.inl (G.step x hx hT), fun j hj hj1 => by omega⟩

/-- **From a corner.** -/
theorem fret_top [Finite β] (G : GlueSys σ O Top) {d y₀ s y : β} (hd : Top d) (hy₀ : FRet σ O d y₀)
    (hsP : P s) {a : ℕ} (ha : (σ ^ a) s = d) (hnp : ∀ j, 0 < j → j ≤ a → ¬ P ((σ ^ j) s))
    (hy : FRet σ P s y) :
    (¬ O y → FRet σ (fun z => O z ∨ P z) d y) ∧ (O y → FRet σ (fun z => O z ∨ P z) d y₀) := by
  obtain ⟨m₀, hm₀, rfl, hOy₀, hmin₀⟩ := hy₀
  obtain ⟨m, hm, rfl, hPy, hmin⟩ := hy
  obtain ⟨L, hL0, hLd, hLmin⟩ := exists_period σ d
  have hLs : (σ ^ L) s = s := pow_period_of_sameOrbit ha hLd
  have ham : a < m := by
    by_contra hcon
    exact hnp m hm (by omega) hPy
  have hmL : m ≤ L := by
    by_contra hcon
    exact hmin L hL0 (by omega) (by rw [hLs]; exact hsP)
  have e : ∀ j, (σ ^ (a + j)) s = (σ ^ j) d := fun j => by
    rw [add_comm, pow_add, Perm.mul_apply, ha]
  obtain ⟨k, rfl⟩ : ∃ k, m = a + k := ⟨m - a, by omega⟩
  rw [e k] at hPy ⊢
  have hnP : ∀ j, 0 < j → j < k → ¬ P ((σ ^ j) d) := fun j hj hjk => by
    rw [← e j]; exact hmin (a + j) (by omega) (by omega)
  by_cases hk : k < m₀
  · have hnO : ¬ O ((σ ^ k) d) := hmin₀ k (by omega) hk
    refine ⟨fun _ => ?_, fun h => absurd h hnO⟩
    refine fret_of_orbit0 (by omega) (Or.inr hPy) fun c hc hck => ?_
    rintro (h | h)
    · exact hmin₀ c hc (by omega) h
    · exact hnP c hc hck h
  · have hOk : O ((σ ^ k) d) := G.old_after hd hm₀ hOy₀ hLmin k (by omega) (by omega)
    refine ⟨fun h => absurd hOk h, fun _ => ?_⟩
    refine fret_of_orbit0 hm₀ (Or.inl hOy₀) fun c hc hcm => ?_
    rintro (h | h)
    · exact hmin₀ c hc hcm h
    · exact hnP c hc (by omega) h

/-- **From a non-old element of the piece.** -/
theorem fret_new [Finite β] (G : GlueSys σ O Top) {x y : β} (hxO : ¬ O x) (hy : FRet σ P x y)
    (hanchor : ∀ d, Top d → σ.SameCycle x d → ∃ s, σ.SameCycle d s ∧ O s ∧ P s) :
    (¬ O y → FRet σ (fun z => O z ∨ P z) x y) ∧
      (O y → ∃ d y₀, Top d ∧ σ.SameCycle y d ∧ FRet σ O d y₀ ∧ FRet σ (fun z => O z ∨ P z) x y₀) := by
  classical
  obtain ⟨m, hm, rfl, hPy, hmin⟩ := hy
  by_cases hex : ∃ d, Top d ∧ σ.SameCycle x d
  · obtain ⟨d, hd, hxd⟩ := hex
    obtain ⟨L, hL0, hLd, hLmin⟩ := exists_period σ d
    have hOd : O d := G.topO d hd
    -- the first return of `d` to the old elements
    have hex0 : ∃ m₀, 0 < m₀ ∧ O ((σ ^ m₀) d) := ⟨L, hL0, by rw [hLd]; exact hOd⟩
    set m₀ := Nat.find hex0 with hm₀def
    have hm₀ : 0 < m₀ := (Nat.find_spec hex0).1
    have hOy₀ : O ((σ ^ m₀) d) := (Nat.find_spec hex0).2
    have hmin₀ : ∀ j, 0 < j → j < m₀ → ¬ O ((σ ^ j) d) := fun j hj hjm h =>
      Nat.find_min hex0 hjm ⟨hj, h⟩
    have hm₀L : m₀ ≤ L := Nat.find_min' hex0 ⟨hL0, by rw [hLd]; exact hOd⟩
    have hold := G.old_after hd hm₀ hOy₀ hLmin
    have hmod : ∀ t, (σ ^ t) d = (σ ^ (t % L)) d :=
      fun t => Internal.Section4.perm_pow_mod σ hLd t
    -- position of `x`
    obtain ⟨i0, hi0⟩ := hxd.symm.exists_nat_pow_eq
    set i := i0 % L with hidef
    have hi : (σ ^ i) d = x := by rw [← hmod]; exact hi0
    have hiL : i < L := Nat.mod_lt _ hL0
    have hipos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h
      · rw [h0] at hi; simp at hi; exact absurd (hi ▸ hOd) hxO
      · exact h
    have him : i < m₀ := by
      by_contra hcon
      exact hxO (hi ▸ hold i (by omega) (by omega))
    -- position of the anchor
    obtain ⟨s, hds, hsO, hsP⟩ := hanchor d hd hxd
    obtain ⟨c0, hc0⟩ := hds.exists_nat_pow_eq
    have hc : ∃ c, m₀ ≤ c ∧ c ≤ L ∧ (σ ^ c) d = s := by
      rcases Nat.eq_zero_or_pos (c0 % L) with h0 | h
      · refine ⟨L, hm₀L, le_rfl, ?_⟩
        rw [hLd, ← hc0, hmod c0, h0]; simp
      · refine ⟨c0 % L, ?_, (Nat.mod_lt _ hL0).le, by rw [← hmod]; exact hc0⟩
        by_contra hcon
        exact hmin₀ (c0 % L) h (by omega) (by rw [← hmod, hc0]; exact hsO)
    obtain ⟨c, hcm, hcL, hcs⟩ := hc
    have e : ∀ j, (σ ^ j) x = (σ ^ (i + j)) d := fun j => by
      rw [← hi, ← Perm.mul_apply, ← pow_add, add_comm]
    have hmc : i + m ≤ c := by
      by_contra hcon
      exact hmin (c - i) (by omega) (by omega) (by rw [e, show i + (c - i) = c by omega, hcs]; exact hsP)
    rw [e m] at hPy ⊢
    by_cases hk : i + m < m₀
    · have hnO : ¬ O ((σ ^ (i + m)) d) := hmin₀ _ (by omega) hk
      refine ⟨fun _ => ?_, fun h => absurd h hnO⟩
      rw [← hi]
      refine fret_of_orbit (by omega) (Or.inr hPy) fun j hj hjm => ?_
      rintro (h | h)
      · exact hmin₀ j (by omega) (by omega) h
      · exact hmin (j - i) (by omega) (by omega) (by rw [e, show i + (j - i) = j by omega]; exact h)
    · have hOk : O ((σ ^ (i + m)) d) := hold _ (by omega) (by omega)
      refine ⟨fun h => absurd hOk h, fun _ => ⟨d, (σ ^ m₀) d, hd, ?_, ?_, ?_⟩⟩
      · exact (Perm.SameCycle.symm ⟨((i + m : ℕ) : ℤ), by rw [zpow_natCast]⟩)
      · exact fret_of_orbit0 hm₀ hOy₀ hmin₀
      · rw [← hi]
        refine fret_of_orbit him (Or.inl hOy₀) fun j hj hjm => ?_
        rintro (h | h)
        · exact hmin₀ j (by omega) hjm h
        · exact hmin (j - i) (by omega) (by omega) (by rw [e, show i + (j - i) = j by omega]; exact h)
  · -- no corner on the cycle: no old element on the cycle
    have hno : ∀ j, ¬ O ((σ ^ j) x) := by
      intro j hOj
      obtain ⟨L, hL0, hLx, -⟩ := exists_period σ x
      have hmod : ∀ t, (σ ^ t) x = (σ ^ (t % L)) x :=
        fun t => Internal.Section4.perm_pow_mod σ hLx t
      -- from `σ^j x`, after `L * (j+1) - j` steps we are back at `x`
      have hback : (σ ^ (L * (j + 1) - j)) ((σ ^ j) x) = x := by
        rw [← Perm.mul_apply, ← pow_add]
        have hle : j ≤ L * (j + 1) := by nlinarith
        rw [show L * (j + 1) - j + j = L * (j + 1) by omega, hmod]
        simp
      rcases G.old_orbit hOj (L * (j + 1) - j) with ⟨t, -, hT⟩ | h
      · apply hex
        refine ⟨_, hT, ?_⟩
        rw [← Perm.mul_apply, ← pow_add]
        exact ⟨((t + j : ℕ) : ℤ), by rw [zpow_natCast]⟩
      · rw [hback] at h; exact hxO h
    have hnOy : ¬ O ((σ ^ m) x) := hno m
    refine ⟨fun _ => ?_, fun h => absurd h hnOy⟩
    refine fret_of_orbit0 hm (Or.inr hPy) fun j hj hjm => ?_
    rintro (h | h)
    · exact hno j h
    · exact hmin j hj hjm h

end GlueSys

end BipolarBusemann

end
