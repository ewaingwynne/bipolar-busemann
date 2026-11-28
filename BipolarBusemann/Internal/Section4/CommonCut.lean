module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CommonCutDesc
public import BipolarBusemann.Internal.Section4.CommonCutSep
public import BipolarBusemann.Internal.Section4.ContainPath

/-!
# Common cut vertices of the maps `M̂_{τ_l,∞}` (packet B6b; BG25 Lemma 5.3, S16.1-S16.2)

All statements are in `H0 = HalfPlane (shiftSeq ξ 0)` (the quiver of `M_{0,∞}`); every distance and path statement names the
carrier explicitly (ERRATA R6).  `x_l = λ_{τ_l}^-` is `hpOf (shiftSeq ξ 0) x` with `xk (shiftSeq ξ 0) l = some x`.

* `eventually_reach_hatCut`: a vertex `y` reachable from `x_l` reaches the `j`-th cut vertex of `M̂_{τ_l,∞}` for all
  large `j` (the bead of the cut vertex eventually contains `y`);
* `common_cuts`: almost surely, for every `K`, there is an injective sequence `v_m` of vertices of `M_{0,∞}`, a tail of
  the sequence of cut vertices of `M̂_{τ_{-K},∞}`, such that for every `l ∈ [-K, K]` `v_m` is reachable from `x_l` and all
  but finitely many vertices reachable from `x_l` are separated from `x_l` by `v_m` (`FinSep`).  The proof avoids the
  boundary-by-boundary comparison of the paper: the right boundaries of `M̂_{τ_l,∞}` and `M̂_{τ_{-K},∞}` merge
  (`ae_common_descendant`, from `lemma_2_15_right`), so some cut vertex `u` of `M̂_{τ_l,∞}` is reachable from `x_{-K}`;
  a far cut vertex `v` of `M̂_{τ_{-K},∞}` not on a fixed path `x_{-K} → u` then separates `x_l` from everything outside
  the finite set `AvoidSet x_l u ∪ AvoidSet x_{-K} v` (`avoidSet_subset_union`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step} {n : ℕ}

theorem qbCreated_of_used {ζ : ℕ → Step} (u : UsedHP ζ) : QbCreated ζ (hpNat u.1) := by
  obtain ⟨k, σ, hk⟩ := u.2
  have := qbCreated_of_edgeEnd (ζ := ζ) (e := lamId ζ k) (σ := σ) (v := endId ζ k σ)
    (edgeEnd_lamId ζ k σ)
  rw [hk] at this
  exact this

/-- A vertex `y` reachable from `x_l` reaches the `j`-th cut vertex of `M̂_{τ_l,∞}` for all large `j`. -/
theorem eventually_reach_hatCut (c : HatCtx ξ n) {y : HalfPlane (shiftSeq ξ 0)}
    (hy : Nonempty (Quiver.Path (hatSrc ξ n) y)) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → Nonempty (Quiver.Path y (hatCutVtx ξ n j)) := by
  obtain ⟨p⟩ := hy
  obtain ⟨b, q, hbw, -⟩ := lift_path_hat c p
  obtain ⟨j₀, hj₀⟩ := qb_eventually_lt_bead c.hg (qbCreated_of_used b)
  refine ⟨j₀, fun j hj => ?_⟩
  have h1 := qb_reach_cut c.hg (j := j) (x := b.1) (hj₀ j hj)
  have h2 : Nonempty (Quiver.Path b (hatCut ξ n j)) :=
    ((usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).nonempty_path_iff b (hatCut ξ n j)).1 h1
  have ha := hatReach_of_path c q (hatRoot_mem c)
  have h3 := reach_image_from_hat c ha h2
  rw [hbw] at h3
  exact h3

/-- **Deterministic core of S16.2.**  If `λ_{n₁}^-` and `λ_{n₂}^-` have a common descendant in `M_{0,∞}`, then, for all large
`i`, the `i`-th cut vertex of `M̂_{n₂,∞}` is reachable from `λ_{n₁}^-` and separates `λ_{n₁}^-` from all but finitely many
vertices. -/
theorem eventually_finSep {n₁ n₂ : ℕ} (c₁ : HatCtx ξ n₁) (c₂ : HatCtx ξ n₂)
    (hcd : ∃ y : HalfPlane (shiftSeq ξ 0), Nonempty (Quiver.Path (hatSrc ξ n₁) y) ∧
      Nonempty (Quiver.Path (hatSrc ξ n₂) y)) :
    ∀ᶠ i in Filter.atTop, FinSep (V := HalfPlane (shiftSeq ξ 0)) (hatSrc ξ n₁) (hatCutVtx ξ n₂ i) := by
  obtain ⟨y, p1, p2⟩ := hcd
  obtain ⟨j₀, hj₀⟩ := eventually_reach_hatCut c₁ p1
  obtain ⟨i₀, hi₀⟩ := eventually_reach_hatCut c₂ p2
  let u := hatCutVtx ξ n₁ j₀
  have hyu : Nonempty (Quiver.Path y u) := hj₀ j₀ le_rfl
  let P0 : Quiver.Path (hatSrc ξ n₂) u := p2.some.comp hyu.some
  have hbad : {i : ℕ | hatCutVtx ξ n₂ i ∈ P0.vertices}.Finite :=
    (List.finite_toSet P0.vertices).preimage (hatCutVtx_injective c₂).injOn
  obtain ⟨B, hB⟩ := hbad.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨max i₀ (B + 1), fun i hi => ?_⟩
  have hi0 : i₀ ≤ i := le_trans (le_max_left _ _) hi
  have hiB : i ∉ {i : ℕ | hatCutVtx ξ n₂ i ∈ P0.vertices} := fun h => by
    have := hB h
    have := le_trans (le_max_right _ _) hi
    omega
  refine ⟨?_, ?_⟩
  · exact ⟨p1.some.comp (hi₀ i hi0).some⟩
  · have hsub := avoidSet_subset_union (x := hatSrc ξ n₁) (x' := hatSrc ξ n₂) P0 hiB
    exact ((path_avoiding_finite c₁ j₀).union (path_avoiding_finite c₂ i)).subset hsub

/-- **Common cut vertices (BG25 Lemma 5.3; S16.1-S16.2).**  Almost surely, for every `K`, there is an injective
sequence `v_m` of vertices of `M_{0,∞}` (the cut vertices of `M̂_{τ_{-K},∞}` from some index on) such that, for every
`-K ≤ l ≤ K` and every `m`, `v_m` is reachable from `x_l` and only finitely many vertices of `M_{0,∞}` are reachable from
`x_l` by a directed path avoiding `v_m`. -/
theorem common_cuts (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ K : ℕ,
    ∃ v : ℕ → HalfPlane (shiftSeq ξ 0), Function.Injective v ∧
      (∃ n' I : ℕ, tauK (shiftSeq ξ 0) (-(K : ℤ)) = some n' ∧ ∀ m, v m = hatCutVtx ξ n' (m + I)) ∧
      ∀ (m : ℕ) (l : ℤ), -(K : ℤ) ≤ l → l ≤ K → ∃ n x : ℕ,
        tauK (shiftSeq ξ 0) l = some n ∧ xk (shiftSeq ξ 0) l = some x ∧
        FinSep (V := HalfPlane (shiftSeq ξ 0)) (hpOf (shiftSeq ξ 0) x) (v m) := by
  filter_upwards [ae_hatCtx W, ae_tauK_isSome W, ae_common_descendant W] with ξ hctx htau hcd K
  obtain ⟨n', hn'⟩ := htau (-(K : ℤ))
  have c' := hctx _ n' hn'
  have hl : ∀ l : ℤ, ∀ᶠ i in Filter.atTop, ∀ n : ℕ, tauK (shiftSeq ξ 0) l = some n →
      FinSep (V := HalfPlane (shiftSeq ξ 0)) (hatSrc ξ n) (hatCutVtx ξ n' i) := by
    intro l
    obtain ⟨n, hn⟩ := htau l
    filter_upwards [eventually_finSep (hctx l n hn) c' (hcd n n')] with i hi n2 hn2
    rw [hn] at hn2
    obtain rfl := Option.some.inj hn2
    exact hi
  have hall := (Filter.eventually_all_finset (Finset.Icc (-(K : ℤ)) K)).2 fun l _ => hl l
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.1 hall
  refine ⟨fun m => hatCutVtx ξ n' (m + I), fun a b h => ?_, ⟨n', I, hn', fun m => rfl⟩, ?_⟩
  · have := hatCutVtx_injective c' h
    omega
  · intro m l hl1 hl2
    obtain ⟨n, hn⟩ := htau l
    obtain ⟨x, hx, hnx, -⟩ := tauK_spec hn
    refine ⟨n, x, hn, hx, ?_⟩
    have := hI (m + I) (Nat.le_add_left _ _) l (Finset.mem_Icc.2 ⟨hl1, hl2⟩) n hn
    rw [← hnx]
    exact this

end BipolarBusemann.Internal.Section4

end
