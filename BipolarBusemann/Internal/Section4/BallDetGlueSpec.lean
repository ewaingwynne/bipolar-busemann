module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BallDetIso

/-!
# `BallDet`, G4 tools: dart-level reading of a `RestrPartIso` (packet BALLDET-F)

* `StageNext.unique`, and the closure properties of `SideReachId` (the radius-`j` reach of a restriction, on dart
  ids): monotone, closed under the first return (`SideReachId.next`), under first returns along the stage orbit
  (`SideReachId.orbit`: restrictions have the rotation cycles of the stage), and `d ↦ d xor 1` raises the radius by
  one.
* `RestrSpec R s s' D X D' X' ρ ρ' f`: the dart map `f` carries first returns to first returns, is injective,
  commutes with the edge involution, and preserves flags and parity, on the radius-`R` reach.
* `restrSpec_of_restrPartIso`: a `RestrPartIso` satisfies `RestrSpec` (non-vacuity: `RestrPartIso.refl`).
-/

@[expose] public section

namespace BipolarBusemann

open KState Internal.LocalLimit.Ball

theorem StageNext.unique {s : KState} {D : Set ℕ} {d y y' : ℕ} (h : StageNext s D d y)
    (h' : StageNext s D d y') : y = y' := by
  obtain ⟨m, hm, hr, h1, h2, hmin⟩ := h
  obtain ⟨m', hm', hr', h1', h2', hmin'⟩ := h'
  exact firstRet_unique hr hr' ⟨h1, h2⟩ ⟨h1', h2'⟩ hmin hmin' hm hm'

/-- the rotation step of a restriction is a first return of the stage -/
theorem KSub.stageNext {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A) (x : Fin N) :
    StageNext s D (K.e x).1 (K.e (A.rot x)).1 := by
  obtain ⟨m, hm, hr, hmin⟩ := K.rot x
  exact ⟨m, hm, hr, (K.e (A.rot x)).2.1, (K.e (A.rot x)).2.2, hmin⟩

/-- **Restrictions have the rotation cycles of the stage.** -/
theorem KSub.orbit_mem {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A) :
    ∀ t (x : Fin N) (z : ℕ), s.rotIter? t (K.e x).1 = some z → z < 2 * s.E.length → z / 2 ∈ D →
      ∃ i, z = (K.e ((A.rot ^ i) x)).1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x z hz hzl hzD
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨0, ?_⟩
      have : s.rotIter? 0 (K.e x).1 = some (K.e x).1 := rfl
      rw [this] at hz
      simpa using (Option.some.inj hz).symm
    · obtain ⟨m, hm, hr, hmin⟩ := K.rot x
      by_cases htm : t < m
      · exact absurd ⟨hzl, hzD⟩ (hmin t ht htm z hz)
      · obtain ⟨t', rfl⟩ : ∃ t', t = m + t' := ⟨t - m, by omega⟩
        rw [rotIter_add, hr] at hz
        simp only [Option.bind_some] at hz
        obtain ⟨i, hi⟩ := ih t' (by omega) (A.rot x) z hz hzl hzD
        refine ⟨i + 1, ?_⟩
        rw [hi, pow_succ, Equiv.Perm.mul_apply]

theorem SideReachId.lt {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : SideReachId s D X ρ j d) :
    d < 2 * s.E.length ∧ d / 2 ∈ D := by
  obtain ⟨N, A, K, x, -, rfl⟩ := h
  exact (K.e x).2

theorem SideReachId.mono {s : KState} {D X : Set ℕ} {ρ j j' d : ℕ} (hj : j ≤ j')
    (h : SideReachId s D X ρ j d) : SideReachId s D X ρ j' d := by
  obtain ⟨N, A, K, x, hx, rfl⟩ := h
  exact ⟨N, A, K, x, Reach_mono A hj hx, rfl⟩

theorem SideReachId.orbit {s : KState} {D X : Set ℕ} {ρ j d t z : ℕ} (h : SideReachId s D X ρ j d)
    (hz : s.rotIter? t d = some z) (hzl : z < 2 * s.E.length) (hzD : z / 2 ∈ D) :
    SideReachId s D X ρ j z := by
  obtain ⟨N, A, K, x, hx, rfl⟩ := h
  obtain ⟨i, hi⟩ := K.orbit_mem t x z hz hzl hzD
  exact ⟨N, A, K, _, Reach_rot_pow A j hx i, hi.symm⟩

theorem SideReachId.next {s : KState} {D X : Set ℕ} {ρ j d y : ℕ} (h : SideReachId s D X ρ j d)
    (hy : StageNext s D d y) : SideReachId s D X ρ j y := by
  obtain ⟨m, -, hr, h1, h2, -⟩ := hy
  exact h.orbit hr h1 h2

theorem SideReachId.xor {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : SideReachId s D X ρ j d) :
    SideReachId s D X ρ (j + 1) (d ^^^ 1) := by
  obtain ⟨N, A, K, x, hx, rfl⟩ := h
  exact ⟨N, A, K, A.edgeInv x, mem_Reach_succ_self A hx, K.edgeInv x⟩

theorem SideReachId.root {s : KState} {D X : Set ℕ} {ρ N : ℕ} {A : RFMap N} (K : KSub s D X ρ A) :
    SideReachId s D X ρ 0 ρ :=
  ⟨N, A, K, A.root, root_mem_Reach A 0, K.root⟩

/-- every dart of a restriction has a first return -/
theorem SideReachId.exists_next {s : KState} {D X : Set ℕ} {ρ j d : ℕ} (h : SideReachId s D X ρ j d) :
    ∃ y, StageNext s D d y := by
  obtain ⟨N, A, K, x, -, rfl⟩ := h
  exact ⟨_, K.stageNext x⟩

/-- the dart-level content of a `RestrPartIso` -/
structure RestrSpec (R : ℕ) (s s' : KState) (D X D' X' : Set ℕ) (ρ ρ' : ℕ) (f : ℕ → ℕ) : Prop where
  next : ∀ d, SideReachId s D X ρ R d → ∀ y, StageNext s D d y → StageNext s' D' (f d) (f y)
  mem : ∀ d, SideReachId s D X ρ R d → f d < 2 * s'.E.length ∧ f d / 2 ∈ D'
  inj : ∀ d d', SideReachId s D X ρ R d → SideReachId s D X ρ R d' → f d = f d' → d = d'
  inv : ∀ d, SideReachId s D X ρ R d → f (d ^^^ 1) = f d ^^^ 1
  miss : ∀ d, SideReachId s D X ρ R d →
    ((f d / 2 ∈ X' ∨ (s'.E[f d / 2]?.map ERec.missing) = some true) ↔
      (d / 2 ∈ X ∨ (s.E[d / 2]?.map ERec.missing) = some true))
  par : ∀ d, SideReachId s D X ρ R d → ¬ (d / 2 ∈ X ∨ (s.E[d / 2]?.map ERec.missing) = some true) →
    f d % 2 = d % 2
  root : f ρ = ρ'

theorem restrSpec_of_restrPartIso {R : ℕ} {s s' : KState} {D X D' X' : Set ℕ} {ρ ρ' : ℕ} {f : ℕ → ℕ}
    (h : RestrPartIso R s s' D X D' X' ρ ρ' f) : RestrSpec R s s' D X D' X' ρ ρ' f := by
  obtain ⟨N, N', A, A', K, K', ι, hι, hfι⟩ := h
  have hk : ∀ x ∈ A.Reach R, x ∈ A.Keep R := fun x hx => Or.inl hx
  have hw : ∀ d, SideReachId s D X ρ R d → ∃ x ∈ A.Reach R, (K.e x).1 = d :=
    fun d hd => (sideReachId_iff K R d).1 hd
  have hKinj : ∀ a b, (K.e a).1 = (K.e b).1 → a = b := fun a b h => K.e.injective (Subtype.ext h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd y hy
    obtain ⟨x, hx, rfl⟩ := hw d hd
    have hy' : y = (K.e (A.rot x)).1 := hy.unique (K.stageNext x)
    rw [hy', ← hfι x (hk x hx), ← hfι _ (hk _ ((Reach_rot_iff A R x).1 hx)), hι.rot x hx]
    exact K'.stageNext (ι x)
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := hw d hd
    rw [← hfι x (hk x hx)]
    exact (K'.e (ι x)).2
  · intro d d' hd hd' hff
    obtain ⟨x, hx, rfl⟩ := hw d hd
    obtain ⟨x', hx', rfl⟩ := hw d' hd'
    rw [← hfι x (hk x hx), ← hfι x' (hk x' hx')] at hff
    have := hι.inj (hk x hx) (hk x' hx') (K'.e.injective (Subtype.ext hff))
    rw [this]
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := hw d hd
    rw [← K.edgeInv x, ← hfι _ (Or.inr ⟨x, hx, rfl⟩), hι.inv x hx, K'.edgeInv, hfι x (hk x hx)]
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := hw d hd
    have h1 := K.missing x
    have h2 := K'.missing (ι x)
    rw [hfι x (hk x hx)] at h2
    rw [← h1, ← h2, hι.miss x (hk x hx)]
  · intro d hd hnm
    obtain ⟨x, hx, rfl⟩ := hw d hd
    have h1 := K.missing x
    have hm : A.missing x = false := by
      cases hh : A.missing x with
      | false => rfl
      | true => exact absurd (h1.1 hh) hnm
    have hm' : A'.missing (ι x) = false := by rw [hι.miss x (hk x hx)]; exact hm
    have t1 := K.tail x
    have t2 := K'.tail (ι x)
    rw [hfι x (hk x hx), hι.tail x (hk x hx)] at t2
    have : f (K.e x).1 % 2 = 0 ↔ (K.e x).1 % 2 = 0 := by
      constructor
      · intro h0; exact (t1.1 (t2.2 ⟨h0, hm'⟩)).1
      · intro h0; exact (t2.1 (t1.2 ⟨h0, hm⟩)).1
    omega
  · have := hfι A.root (hk _ (root_mem_Reach A R))
    rw [K.root, hι.root, K'.root] at this
    exact this.symm

end BipolarBusemann

end
