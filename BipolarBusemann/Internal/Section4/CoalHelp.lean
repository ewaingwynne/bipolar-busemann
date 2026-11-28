module

public import Mathlib
public import BipolarBusemann.Frozen.Quadrant.IsQMostGeodesic
public import BipolarBusemann.Frozen.Quadrant.qGeodFrom
public import BipolarBusemann.Frozen.Quadrant.coalescence_opt
public import BipolarBusemann.Internal.Quadrant.InfGeodBridge
public import BipolarBusemann.Internal.Section4.CompareStart

/-!
# Deterministic helpers for coalescence (packet B8a-1), part 1

Elementary facts about the frozen `IsInfGeodesic`, `qGeodFrom` and `coalescence?`:

* `isInfGeodesic_shift`: a suffix of an infinite geodesic is an infinite geodesic from its start vertex;
* `isInfGeodesic_head_injective`, `isInfGeodesic_injective`: the edges and heads of an infinite geodesic
  are pairwise distinct (the clause for `(i, i)` and `(i, j)` give two distances between the same pair);
* `reach_of_isInfGeodesic`: the heads are reachable from the start;
* `qGeodFrom_eq_some`, `qGeodFrom_spec`: unfolding of `qGeodFrom`;
* `coalescence_isSome_of_injective`, `coalescence_spec`: unfolding of `coalescence?`;
* `hatVtx_of_path`: `HatVtx` is closed under paths of `M_{0,∞}`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver BipolarBusemann.Internal.Quadrant

/-- A suffix of an infinite geodesic is an infinite geodesic from its start vertex. -/
theorem isInfGeodesic_shift {X : XDPKind} {ζ : ℕ → Step} {x y : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (i : ℕ) (hy : edgeEnd ζ (p i) false = some y) :
    IsInfGeodesic X ζ y (fun t => p (i + t)) := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨by simpa using hy, fun t => ?_, fun a b hab => ?_⟩
  · have := h1 (i + t)
    simpa only [Nat.add_assoc] using this
  · obtain ⟨u, v, hu, hv, hd⟩ := h2 (i + a) (i + b) (by omega)
    refine ⟨u, v, hu, hv, ?_⟩
    have : i + b - (i + a) + 1 = b - a + 1 := by omega
    rw [this] at hd
    exact hd

/-- The heads of an infinite geodesic are pairwise distinct. -/
theorem isInfGeodesic_head_injective {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {i j v : ℕ} (hi : edgeEnd ζ (p i) true = some v)
    (hj : edgeEnd ζ (p j) true = some v) : i = j := by
  obtain ⟨-, -, h2⟩ := hp
  have key : ∀ {i j : ℕ}, i < j → edgeEnd ζ (p i) true = some v → edgeEnd ζ (p j) true = some v →
      False := by
    intro i j hij hi hj
    obtain ⟨u, v', hu, hv', hd⟩ := h2 i j hij.le
    obtain ⟨u', v'', hu', hv'', hd'⟩ := h2 i i le_rfl
    rw [hj] at hv'
    rw [hi] at hv''
    have e1 := Option.some.inj (hu.symm.trans hu')
    have e2 := Option.some.inj (hv'.symm.trans hv'')
    subst e1; subst e2
    rw [hd] at hd'
    have h3 : ((j - i + 1 : ℕ) : ℕ∞) = ((i - i + 1 : ℕ) : ℕ∞) := by
      have := hd'
      exact_mod_cast this
    have h4 : j - i + 1 = i - i + 1 := by exact_mod_cast h3
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

/-- The edges of an infinite geodesic are pairwise distinct. -/
theorem isInfGeodesic_injective {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) : Function.Injective p := by
  intro i j hij
  obtain ⟨u, v, -, hv, -⟩ := hp.2.2 i i le_rfl
  refine isInfGeodesic_head_injective hp hv ?_
  rw [hij] at hv
  exact hv

/-- The heads of the edges of an infinite geodesic are reachable from its start. -/
theorem reach_of_isInfGeodesic {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (i : ℕ) {v : ℕ} (hv : edgeEnd ζ (p i) true = some v) :
    Nonempty (Quiver.Path (hpOf ζ x) (hpOf ζ v)) := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hex : ∀ i, ∃ w, edgeEnd ζ (p i) false = some w := fun i => by
    obtain ⟨u, v, hu, -⟩ := h2 i i le_rfl
    exact ⟨u, hu⟩
  choose t ht using hex
  have hth : ∀ i, edgeEnd ζ (p i) true = some (t (i + 1)) := fun i => by
    rw [(h1 i).2]; exact ht (i + 1)
  have t0 : t 0 = x := Option.some.inj ((ht 0).symm.trans h0)
  obtain ⟨r, -, -⟩ := chain_path (ζ := ζ) (fun i => (h1 i).1) ht hth 0 (i + 1)
  have e : t (0 + (i + 1)) = v := by
    rw [Nat.zero_add]; exact Option.some.inj ((hth i).symm.trans hv)
  rw [e, t0] at r
  exact ⟨r⟩

/-- If `p` is the unique q-most geodesic from `x`, then `qGeodFrom` is `some p`. -/
theorem qGeodFrom_eq_some {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (h : IsQMostGeodesic left X ζ x p) (hu : ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) :
    qGeodFrom left X ζ x = some p := by
  classical
  have hex : ∃! p, IsQMostGeodesic left X ζ x p := ⟨p, h, hu⟩
  unfold qGeodFrom
  simp only [hex, ↓reduceDIte]
  congr 1
  exact hu _ hex.choose_spec.1

/-- If `qGeodFrom` is `some p`, then `p` is the unique q-most geodesic from `x`. -/
theorem qGeodFrom_spec {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (h : qGeodFrom left X ζ x = some p) :
    IsQMostGeodesic left X ζ x p ∧ ∀ p', IsQMostGeodesic left X ζ x p' → p' = p := by
  classical
  unfold qGeodFrom at h
  by_cases hex : ∃! p, IsQMostGeodesic left X ζ x p
  · simp only [hex, ↓reduceDIte] at h
    have hp : hex.choose = p := Option.some.inj h
    rw [← hp]
    exact ⟨hex.choose_spec.1, fun p' hp' => hex.choose_spec.2 p' hp'⟩
  · simp only [hex, ↓reduceDIte] at h
    exact absurd h (by simp)

/-- Specification of `coalescence?`. -/
theorem coalescence_spec {p q : ℕ → ℕ} {θ : ℕ × ℕ} (h : coalescence? p q = some θ) :
    (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by
  classical
  unfold coalescence? at h
  by_cases hex : ∃ θ : ℕ × ℕ, (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2
  · simp only [hex, ↓reduceDIte] at h
    have hp : hex.choose = θ := Option.some.inj h
    rw [← hp]
    exact hex.choose_spec
  · simp only [hex, ↓reduceDIte] at h
    exact absurd h (by simp)

/-- For injective `p`, `q`, two paths that eventually agree up to a shift have componentwise smallest
coalescence numbers. -/
theorem coalescence_isSome_of_injective {p q : ℕ → ℕ} (_hp : Function.Injective p)
    (hq : Function.Injective q) (h : ∃ a b : ℕ, ∀ t, p (t + a) = q (t + b)) :
    ∃ θ : ℕ × ℕ, coalescence? p q = some θ := by
  classical
  -- valid pairs differ by a shift
  have shift : ∀ {a b a' b' : ℕ}, (∀ t, p (t + a) = q (t + b)) → (∀ t, p (t + a') = q (t + b')) →
      a ≤ a' → b' = b + (a' - a) := by
    intro a b a' b' h1 h2 hle
    have := h2 0
    have h3 : p (0 + a') = q (a' - a + b) := by
      have := h1 (a' - a)
      rwa [show a' - a + a = 0 + a' by omega] at this
    have h4 := h2 0
    have : q (0 + b') = q (a' - a + b) := h4.symm.trans h3
    have := hq this
    omega
  have hex : ∃ a, ∃ b, ∀ t, p (t + a) = q (t + b) := h
  let a0 := Nat.find hex
  obtain ⟨b0, hb0⟩ := Nat.find_spec hex
  have hmin : ∀ a' b', (∀ t, p (t + a') = q (t + b')) → a0 ≤ a' ∧ a0 + b' = b0 + a' := by
    intro a' b' h'
    have ha : a0 ≤ a' := Nat.find_min' hex ⟨b', h'⟩
    have := shift hb0 h' ha
    omega
  have hθ : ∃ θ : ℕ × ℕ, (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by
    refine ⟨(a0, b0), hb0, fun θ' h' => ?_⟩
    have := hmin θ'.1 θ'.2 h'
    exact ⟨this.1, by omega⟩
  unfold coalescence?
  simp only [hθ, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- `HatVtx` is closed under paths of `M_{0,∞}`. -/
theorem hatVtx_of_path {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {x y : ℕ} (hx : HatVtx ξ n x)
    (r : Quiver.Path (hpOf (shiftSeq ξ 0) x) (hpOf (shiftSeq ξ 0) y)) : HatVtx ξ n y := by
  have key : ∀ (b : HalfPlane (shiftSeq ξ 0)) (r : Quiver.Path (hpOf (shiftSeq ξ 0) x) b),
      HatVtx ξ n b := by
    intro b r
    induction r with
    | nil => exact hx
    | cons _ e ih => exact (hatVtx_step hc ih e.2.1 e.2.2.1 e.2.2.2).1
  exact key _ r

end BipolarBusemann.Internal.Section4

end
