module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CoalHelp
public import BipolarBusemann.Internal.Section4.QBusFin
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

/-!
# Lemma 4.8, deterministic part (packet B8b)

* `fin_diff_of_coalesce`: if two infinite geodesics from `x_a`, `x_b` coincide from `(θ.1, θ.2)` on, the
  distances from `x_b` and `x_a` to a vertex on the common tail are finite and differ by `θ.2 - θ.1`;
* `admissible_of_coalesce`: the heads of an infinite geodesic form an admissible sequence for any family
  of vertices whose geodesics coalesce with it;
* `busemann_diff_of_coalesce`: for a Busemann function `U`, `U k' - U k = θ.2 - θ.1`.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver BipolarBusemann.Internal.Quadrant

/-- The distance from the start of an infinite geodesic to the head of its `b`-th edge. -/
theorem dist_of_isInfGeodesic {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (b : ℕ) {w : ℕ} (hw : edgeEnd ζ (p b) true = some w) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ x) (hpOf ζ w) = (((b + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨h0, -, h2⟩ := hp
  obtain ⟨u, v, hu, hv, hd⟩ := h2 0 b (Nat.zero_le b)
  have e1 : u = x := Option.some.inj (hu.symm.trans h0)
  have e2 : v = w := Option.some.inj (hv.symm.trans hw)
  subst e1; subst e2
  simpa using hd

/-- **Finite distance differences along a common tail.** -/
theorem fin_diff_of_coalesce {X : XDPKind} {ζ : ℕ → Step} {xa xb : ℕ} {p q : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ xa p) (hq : IsInfGeodesic X ζ xb q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) {j w : ℕ}
    (hw : edgeEnd ζ (p (θ.1 + j)) true = some w) :
    ∃ m n : ℕ, XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ xb) (hpOf ζ w) = some m ∧
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ xa) (hpOf ζ w) = some n ∧
      (m : ℤ) - n = (θ.2 : ℤ) - θ.1 := by
  have hw' : edgeEnd ζ (q (θ.2 + j)) true = some w := by
    have := hθ j
    rw [Nat.add_comm j θ.1, Nat.add_comm j θ.2] at this
    rw [← this]; exact hw
  refine ⟨θ.2 + j + 1, θ.1 + j + 1, (qb_fin_eq_some_iff X).2 (dist_of_isInfGeodesic hq _ hw'),
    (qb_fin_eq_some_iff X).2 (dist_of_isInfGeodesic hp _ hw), ?_⟩
  push_cast; ring

/-- **The heads of an infinite geodesic are an admissible sequence.** -/
theorem admissible_of_coalesce {X : XDPKind} {ζ : ℕ → Step} {x0 : ℕ} {p0 : ℕ → ℕ} {K : Set ℤ}
    {u : ℤ → HalfPlane ζ} (hp0 : IsInfGeodesic X ζ x0 p0)
    (hq : ∀ k ∈ K, ∃ (q : ℕ → ℕ) (a b : ℕ), IsInfGeodesic X ζ (hpNat (u k)) q ∧
      ∀ t, p0 (t + a) = q (t + b)) :
    Admissible K u (fun j : ℕ+ => hpOf ζ ((edgeEnd ζ (p0 (j : ℕ)) true).getD 0)) := by
  have hhead : ∀ i, ∃ v, edgeEnd ζ (p0 i) true = some v := fun i => by
    obtain ⟨-, v, -, hv, -⟩ := hp0.2.2 i i le_rfl
    exact ⟨v, hv⟩
  refine ⟨fun i j h => ?_, fun k hk => ?_⟩
  · obtain ⟨v, hv⟩ := hhead (i : ℕ)
    obtain ⟨v', hv'⟩ := hhead (j : ℕ)
    have h' : v = v' := by
      have : (edgeEnd ζ (p0 (i : ℕ)) true).getD 0 = (edgeEnd ζ (p0 (j : ℕ)) true).getD 0 := h
      rwa [hv, hv'] at this
    subst h'
    exact PNat.coe_injective (isInfGeodesic_head_injective hp0 hv hv')
  · obtain ⟨q, a, b, hq1, hq2⟩ := hq k hk
    rw [Filter.eventually_atTop]
    refine ⟨⟨a + 1, Nat.succ_pos _⟩, fun j hj => ?_⟩
    have hj' : a ≤ (j : ℕ) := by
      have := PNat.coe_le_coe _ _ |>.2 hj
      simp at this; omega
    obtain ⟨v, hv⟩ := hhead (j : ℕ)
    have e : p0 (j : ℕ) = q ((j : ℕ) - a + b) := by
      have := hq2 ((j : ℕ) - a)
      rwa [Nat.sub_add_cancel hj'] at this
    have hv' : edgeEnd ζ (q ((j : ℕ) - a + b)) true = some v := by rw [← e]; exact hv
    obtain ⟨r⟩ := reach_of_isInfGeodesic hq1 _ hv'
    have : (edgeEnd ζ (p0 (j : ℕ)) true).getD 0 = v := by rw [hv]; rfl
    change Nonempty (Quiver.Path (u k) (hpOf ζ ((edgeEnd ζ (p0 (j : ℕ)) true).getD 0)))
    rw [this]
    exact ⟨r⟩

/-- **Lemma 4.8, deterministic form.**  If `U` is a Busemann function along `u` and the infinite geodesic `p0`
coalesces with infinite geodesics `p`, `p'` from `u k`, `u k'`, which coalesce with pair `θ`, then
`U k' - U k = θ.2 - θ.1`. -/
theorem busemann_diff_of_coalesce {X : XDPKind} {ζ : ℕ → Step} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K}
    {u : ℤ → HalfPlane ζ} {U : K → ℤ} (hU : IsBusemann X K h0 u U)
    {x0 : ℕ} {p0 : ℕ → ℕ} (hp0 : IsInfGeodesic X ζ x0 p0)
    (hq : ∀ k ∈ K, ∃ (q : ℕ → ℕ) (a b : ℕ), IsInfGeodesic X ζ (hpNat (u k)) q ∧
      ∀ t, p0 (t + a) = q (t + b))
    {k k' : K} {p p' : ℕ → ℕ} (hp : IsInfGeodesic X ζ (hpNat (u k)) p)
    (hp' : IsInfGeodesic X ζ (hpNat (u k')) p') (hc : ∃ a b : ℕ, ∀ t, p0 (t + a) = p (t + b))
    {θ : ℕ × ℕ} (hθ : ∀ t, p (t + θ.1) = p' (t + θ.2)) :
    U k' - U k = (θ.2 : ℤ) - θ.1 := by
  obtain ⟨a, b, hab⟩ := hc
  have hadm := admissible_of_coalesce hp0 hq
  obtain ⟨j, ⟨m, n, hm, hn, hmn⟩, hjN⟩ :=
    ((hU.2 _ hadm k k').and (Filter.eventually_ge_atTop (⟨a + θ.1 + 1, Nat.succ_pos _⟩ : ℕ+))).exists
  have hj : a + θ.1 ≤ (j : ℕ) := by
    have := PNat.coe_le_coe _ _ |>.2 hjN
    simp at this; omega
  obtain ⟨-, v, -, hv, -⟩ := hp0.2.2 (j : ℕ) (j : ℕ) le_rfl
  have e : p0 (j : ℕ) = p (θ.1 + ((j : ℕ) - a + b - θ.1)) := by
    have := hab ((j : ℕ) - a)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this]; congr 1; omega
  rw [e] at hv
  obtain ⟨m', n', hm', hn', hd⟩ := fin_diff_of_coalesce hp hp' hθ hv
  have hwj : hpOf ζ ((edgeEnd ζ (p0 (j : ℕ)) true).getD 0) = hpOf ζ v := by
    rw [e, hv]; rfl
  rw [hwj] at hm hn
  have e1 : m = m' := Option.some.inj (hm.symm.trans hm')
  have e2 : n = n' := Option.some.inj (hn.symm.trans hn')
  subst e1; subst e2
  rw [hmn]; exact hd

end BipolarBusemann.Internal.Section4

end
