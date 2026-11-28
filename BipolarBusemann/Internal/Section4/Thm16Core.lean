module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Thm16Fin
public import BipolarBusemann.Internal.Section4.Thm16East

/-!
# `thm_1_6`: the Busemann increments are independent of the admissible sequence (packet B7, S16.3-S16.4)

Almost surely, for every family `u` of vertices of `H0 = HalfPlane (shiftSeq ξ 0)` with `xk (shiftSeq ξ 0) k = some (u k)`
and every `k, k' : ℤ`, there is an integer `c` such that, for *every* admissible sequence `w` (`K = ℤ`), for all large `j`
both distances `XDP(u_{k'}, w_j)` and `XDP(u_k, w_j)` are finite and differ by `c`
(`ae_busemann_const`).  The constant is `XDP(x_{k'}, z) - XDP(x_k, z)` for a common cut vertex `z = v_0` of
`common_cuts` (S16.1-S16.2), because every path from `x_l` to `w_j` visits `z` for `j` large (the avoiding set is finite and `w`
is injective) and the distances are additive at `z`.

Consequences, all distances in the named carrier `HalfPlane (shiftSeq ξ 0)`:
* `ae_isBusemann_exists`: `IsBusemann` is non-vacuous: there is a Busemann function of `u`;
* `isBusemann_unique`: it is unique, given one admissible sequence (`ae_east_admissible`, S16.5).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant Filter

/-- **S16.3, deterministic form.**  If `x, x'` have finite distances to everything they reach, `z` is reachable from both,
both are separated from all but finitely many vertices by `z`, then the difference of distances to the terms of any
injective sequence reached from `x, x'` is eventually the constant `fin?(x', z) - fin?(x, z)`. -/
theorem eventually_diff_const {V : Type*} [Quiver V] (X : XDPKind) {x x' z : V} {a a' : ℕ}
    (ha : X.dist x z = (((a : ℕ) : ℕ∞) : WithBot ℕ∞)) (ha' : X.dist x' z = (((a' : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hx : FinSep x z) (hx' : FinSep x' z)
    (hf : ∀ y, Nonempty (Quiver.Path x y) → ∃ k : ℕ, X.dist x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hf' : ∀ y, Nonempty (Quiver.Path x' y) → ∃ k : ℕ, X.dist x' y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞))
    {w : ℕ+ → V} (hw : Function.Injective w) (r : ∀ᶠ j in atTop, Nonempty (Quiver.Path x (w j)))
    (r' : ∀ᶠ j in atTop, Nonempty (Quiver.Path x' (w j))) :
    ∀ᶠ j in atTop, ∃ m n : ℕ, X.dist x' (w j) = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
        X.dist x (w j) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ∧ (m : ℤ) - n = (a' : ℤ) - a := by
  filter_upwards [eventually_visits_of_finite_avoid hx.2 hw, eventually_visits_of_finite_avoid hx'.2 hw, r, r']
    with j h1 h2 h3 h4
  obtain ⟨n, hn⟩ := hf _ h3
  obtain ⟨m, hm⟩ := hf' _ h4
  have e1 := h1.2 X
  have e2 := h2.2 X
  rw [hn, ha] at e1
  rw [hm, ha'] at e2
  obtain ⟨b, hb⟩ := exists_nat_of_add e1.symm
  rw [hb] at e1 e2
  refine ⟨m, n, hm, hn, ?_⟩
  have e1' : n = a + b := by exact_mod_cast e1
  have e2' : m = a' + b := by exact_mod_cast e2
  omega

theorem exists_ctx {ξ : ℤ → Step} (hctx : ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → HatCtx ξ n)
    (htau : ∀ k : ℤ, ∃ n : ℕ, tauK (shiftSeq ξ 0) k = some n) {u : ℤ → HalfPlane (shiftSeq ξ 0)}
    (hu : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) (l : ℤ) :
    ∃ n : ℕ, HatCtx ξ n ∧ u l = hatSrc ξ n := by
  obtain ⟨n, hn⟩ := htau l
  obtain ⟨x, hx, hnx, -⟩ := tauK_spec hn
  refine ⟨n, hctx l n hn, ?_⟩
  have hxu : x = hpNat (u l) := Option.some.inj (hx.symm.trans (hu l))
  change hpOf (shiftSeq ξ 0) (hpNat (u l)) = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)
  rw [← hxu, hnx]

/-- **S16.3 (almost sure form).**  Almost surely, for every family `u` of boundary vertices and all `k, k'`, there is
an integer `c` such that for every admissible sequence `w` (for `K = ℤ`), for all large `j`, the distances
`XDP(u_{k'}, w_j)` and `XDP(u_k, w_j)` in `HalfPlane (shiftSeq ξ 0)` are finite and differ by `c`. -/
theorem ae_busemann_const (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ,
    ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      ∀ k k' : ℤ, ∃ c : ℤ, ∀ w : ℕ+ → HalfPlane (shiftSeq ξ 0), Admissible Set.univ u w →
        ∀ᶠ j in atTop, ∃ m n : ℕ,
          XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (u k') (w j) = some m ∧
          XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (u k) (w j) = some n ∧ (m : ℤ) - n = c := by
  filter_upwards [ae_hatCtx W, ae_tauK_isSome W, common_cuts W] with ξ hctx htau hcc u hu k k'
  obtain ⟨v, -, -, hv⟩ := hcc (k.natAbs + k'.natAbs)
  have hfs : ∀ l : ℤ, l.natAbs ≤ k.natAbs + k'.natAbs →
      FinSep (V := HalfPlane (shiftSeq ξ 0)) (u l) (v 0) := by
    intro l hl
    obtain ⟨n, x, -, hx, hfs⟩ := hv 0 l (by omega) (by omega)
    have hxu : x = hpNat (u l) := Option.some.inj (hx.symm.trans (hu l))
    rw [hxu] at hfs
    exact hfs
  have hk := hfs k (by omega)
  have hk' := hfs k' (by omega)
  obtain ⟨n1, c1, h1⟩ := exists_ctx hctx htau hu k
  obtain ⟨n2, c2, h2⟩ := exists_ctx hctx htau hu k'
  have hf1 : ∀ y, Nonempty (Quiver.Path (u k) y) →
      ∃ t : ℕ, XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u k) y = (((t : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    intro y hy
    rw [h1] at hy ⊢
    exact dist_finite_hat c1 X hy
  have hf2 : ∀ y, Nonempty (Quiver.Path (u k') y) →
      ∃ t : ℕ, XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u k') y = (((t : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    intro y hy
    rw [h2] at hy ⊢
    exact dist_finite_hat c2 X hy
  obtain ⟨a, ha⟩ := hf1 _ hk.1
  obtain ⟨a', ha'⟩ := hf2 _ hk'.1
  refine ⟨(a' : ℤ) - a, fun w hw => ?_⟩
  have hev := eventually_diff_const X ha ha' hk hk' hf1 hf2 hw.1 (hw.2 k (Set.mem_univ k))
    (hw.2 k' (Set.mem_univ k'))
  filter_upwards [hev] with j ⟨m, n, hm, hn, hmn⟩
  exact ⟨m, n, (qb_fin_eq_some_iff X).2 hm, (qb_fin_eq_some_iff X).2 hn, hmn⟩

end BipolarBusemann.Internal.Section4

end
