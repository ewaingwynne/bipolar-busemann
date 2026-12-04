module

public import Mathlib
public import BipolarBusemann.Internal.Section4.RigidCoreGeodEdge

/-!
# Rigidity core (packet RIGID-CORE), round 3, part 1: splicing infinite geodesics

For a sequence `π` of active edges of `M_{0,∞}` that is a directed path from `x`:

* `dirSeq_paths`: its vertices `t i` and the quiver paths `t a ⟶* t b` of length `b - a`;
* `isInfGeodesic_of_far`: **extremal subpaths.**  If the distance from `x` to the head of `π n` is `n + 1`
  for arbitrarily large `n`, then `π` is an infinite geodesic (a subpath of an extremal path is extremal; both
  kinds of distance);
* `isInfGeodesic_splice`: **the geodesic splice.**  A directed sequence from `x` that coincides with an
  infinite geodesic `P` from `x` from some index on is an infinite geodesic;
* `geod_index_bound`: a directed sequence `ρ` from `x` whose `i`-th vertex is the `i'`-th vertex of an infinite
  geodesic `P` from `x` satisfies `i' ≤ i` (shortest paths) or `i ≤ i'` (longest paths).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann KState MeasureTheory BipolarBusemann.Internal.Quadrant Filter Relation
  DirectedDistances

/-- The vertices and the quiver paths of a directed sequence of active edges. -/
theorem dirSeq_paths {ζ : ℕ → Step} {x : ℕ} {π : ℕ → ℕ} (h0 : edgeEnd ζ (π 0) false = some x)
    (hch : ∀ i, IsActiveEdge ζ (π i) ∧ edgeEnd ζ (π i) true = edgeEnd ζ (π (i + 1)) false) :
    ∃ t : ℕ → ℕ, t 0 = x ∧ (∀ i, edgeEnd ζ (π i) false = some (t i)) ∧
      (∀ i, edgeEnd ζ (π i) true = some (t (i + 1))) ∧
      ∀ a b, a ≤ b → ∃ r : Quiver.Path (hpOf ζ (t a)) (hpOf ζ (t b)), r.length = b - a := by
  have hex : ∀ i, ∃ w, edgeEnd ζ (π i) true = some w := by
    intro i
    obtain ⟨k, hk⟩ := (hch i).1
    exact ⟨_, by rw [← hk]; exact edgeEnd_lamId ζ k true⟩
  choose h hh using hex
  let t : ℕ → ℕ := fun i => match i with
    | 0 => x
    | i + 1 => h i
  have ht : ∀ i, edgeEnd ζ (π i) false = some (t i) := by
    intro i
    cases i with
    | zero => exact h0
    | succ i => rw [← (hch i).2]; exact hh i
  have hhd : ∀ i, edgeEnd ζ (π i) true = some (t (i + 1)) := fun i => hh i
  refine ⟨t, rfl, ht, hhd, ?_⟩
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact ⟨Quiver.Path.nil, by simp⟩
  | succ b hab ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r.cons (⟨π b, (hch b).1, ht b, hhd b⟩ : hpOf ζ (t b) ⟶ hpOf ζ (t (b + 1))), by
      rw [Quiver.Path.length_cons, hr]; omega⟩

/-- **Extremal subpaths.** -/
theorem isInfGeodesic_of_far {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {π : ℕ → ℕ}
    (h0 : edgeEnd ζ (π 0) false = some x)
    (hch : ∀ i, IsActiveEdge ζ (π i) ∧ edgeEnd ζ (π i) true = edgeEnd ζ (π (i + 1)) false)
    (hfar : ∀ b, ∃ n, b ≤ n ∧ ∀ v, edgeEnd ζ (π n) true = some v →
      XDPKind.dist (V := HalfPlane ζ) X x v = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    IsInfGeodesic X ζ x π := by
  obtain ⟨t, ht0, ht, hhd, hpath⟩ := dirSeq_paths h0 hch
  refine ⟨h0, hch, fun a b hab => ⟨t a, t (b + 1), ht a, hhd b, ?_⟩⟩
  obtain ⟨n, hbn, hn⟩ := hfar b
  have hn' := hn _ (hhd n)
  obtain ⟨r, hr⟩ := hpath a (b + 1) (by omega)
  obtain ⟨pre, hpre⟩ : ∃ pre : Quiver.Path (hpOf ζ x) (hpOf ζ (t a)), pre.length = a - 0 := by
    have := hpath 0 a (Nat.zero_le _)
    rw [ht0] at this
    exact this
  obtain ⟨post, hpost⟩ := hpath (b + 1) (n + 1) (by omega)
  -- every path between the two vertices, completed to a path from `x`
  have hcomp : ∀ q : Quiver.Path (hpOf ζ (t a)) (hpOf ζ (t (b + 1))),
      ((pre.comp q).comp post).length = a + q.length + (n - b) := by
    intro q
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp, hpre, hpost]; omega
  cases X with
  | sdp =>
    have hn2 : sdp (hpOf ζ x) (hpOf ζ (t (n + 1))) = ((n + 1 : ℕ) : ℕ∞) :=
      WithBot.coe_injective hn'
    obtain ⟨q, hq⟩ := exists_length_eq_sdp (a := hpOf ζ (t a)) (b := hpOf ζ (t (b + 1))) ⟨r⟩
    have h1 : sdp (hpOf ζ x) (hpOf ζ (t (n + 1))) ≤ (((pre.comp q).comp post).length : ℕ∞) :=
      sdp_le_length _
    rw [hn2, hcomp q] at h1
    have h2 : n + 1 ≤ a + q.length + (n - b) := by exact_mod_cast h1
    have h3 : sdp (hpOf ζ (t a)) (hpOf ζ (t (b + 1))) ≤ (r.length : ℕ∞) := sdp_le_length r
    rw [← hq, hr] at h3
    have h4 : q.length ≤ b + 1 - a := by exact_mod_cast h3
    have h5 : q.length = b - a + 1 := by omega
    show ((sdp (hpOf ζ (t a)) (hpOf ζ (t (b + 1))) : ℕ∞) : WithBot ℕ∞) = _
    rw [← hq, h5]
  | ldp =>
    have hn2 : ldp (hpOf ζ x) (hpOf ζ (t (n + 1))) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := hn'
    have hbd : ∀ q : Quiver.Path (hpOf ζ (t a)) (hpOf ζ (t (b + 1))), q.length ≤ r.length := by
      intro q
      have h1 := length_le_ldp ((pre.comp q).comp post)
      rw [hn2, hcomp q] at h1
      have h2 : a + q.length + (n - b) ≤ n + 1 := by exact_mod_cast h1
      omega
    have := ldp_eq_of_characterization (a := hpOf ζ (t a)) (b := hpOf ζ (t (b + 1)))
      (x := ((r.length : ℕ∞) : WithBot ℕ∞))
      (Or.inr (Or.inl ⟨⟨r⟩, ⟨r.length, hbd⟩, r, rfl, hbd⟩))
    show ldp (hpOf ζ (t a)) (hpOf ζ (t (b + 1))) = _
    rw [← this, hr]
    congr 2
    omega

/-- **The geodesic splice.** -/
theorem isInfGeodesic_splice {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {P π : ℕ → ℕ}
    (hP : IsInfGeodesic X ζ x P) (h0 : edgeEnd ζ (π 0) false = some x)
    (hch : ∀ i, IsActiveEdge ζ (π i) ∧ edgeEnd ζ (π i) true = edgeEnd ζ (π (i + 1)) false) {i : ℕ}
    (hi : ∀ n, i ≤ n → π n = P n) : IsInfGeodesic X ζ x π := by
  refine isInfGeodesic_of_far h0 hch (fun b => ⟨max b i, le_max_left _ _, fun v hv => ?_⟩)
  rw [hi _ (le_max_right _ _)] at hv
  obtain ⟨u, v', hu, hv', hd⟩ := hP.2.2 0 (max b i) (Nat.zero_le _)
  rw [hP.1] at hu
  rw [hv] at hv'
  rw [Option.some.inj hu, Option.some.inj hv']
  simpa using hd

/-- A directed sequence from `x` reaching at its index `i` the vertex of index `i'` of a geodesic. -/
theorem geod_index_bound {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {P ρ : ℕ → ℕ}
    (hP : IsInfGeodesic X ζ x P) (h0 : edgeEnd ζ (ρ 0) false = some x)
    (hch : ∀ i, IsActiveEdge ζ (ρ i) ∧ edgeEnd ζ (ρ i) true = edgeEnd ζ (ρ (i + 1)) false)
    {i i' : ℕ} (hi' : 1 ≤ i') (hend : edgeEnd ζ (ρ i) false = edgeEnd ζ (P i') false) :
    (X = XDPKind.sdp → i' ≤ i) ∧ (X = XDPKind.ldp → i ≤ i') := by
  obtain ⟨t, ht0, ht, hhd, hpath⟩ := dirSeq_paths h0 hch
  have hr0 := hpath 0 i (Nat.zero_le _)
  rw [ht0] at hr0
  obtain ⟨u, v, hu, hv, hd⟩ := hP.2.2 0 (i' - 1) (Nat.zero_le _)
  rw [hP.1] at hu
  have hv2 : edgeEnd ζ (P i') false = some v := by
    have := (hP.2.1 (i' - 1)).2
    rw [show i' - 1 + 1 = i' by omega] at this
    rw [← this]; exact hv
  have hti : t i = v := by
    have := ht i
    rw [hend, hv2] at this
    exact (Option.some.inj this).symm
  rw [hti] at hr0
  obtain ⟨r, hr⟩ := hr0
  rw [← Option.some.inj hu] at hd
  constructor
  · rintro rfl
    have hd2 : sdp (hpOf ζ x) (hpOf ζ v) = ((i' - 1 - 0 + 1 : ℕ) : ℕ∞) := WithBot.coe_injective hd
    have h1 : sdp (hpOf ζ x) (hpOf ζ v) ≤ (r.length : ℕ∞) := sdp_le_length r
    rw [hd2, hr] at h1
    have : i' - 1 - 0 + 1 ≤ i - 0 := by exact_mod_cast h1
    omega
  · rintro rfl
    have hd2 : ldp (hpOf ζ x) (hpOf ζ v) = (((i' - 1 - 0 + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := hd
    have h1 := length_le_ldp r
    rw [hd2, hr] at h1
    have : i - 0 ≤ i' - 1 - 0 + 1 := by exact_mod_cast h1
    omega

end BipolarBusemann.Internal.Section4

end
