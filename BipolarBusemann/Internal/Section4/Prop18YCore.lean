module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareStart
public import BipolarBusemann.Internal.Section4.Thm16Core
public import BipolarBusemann.Internal.Section4.QBusAe

/-!
# Proposition 1.8, existence along `y_k`, `z_k` (packet B12a), part 1: the deterministic transfer

Setting: `ξ : ℤ → Step`, `n : ℕ`, `HatCtx ξ n` (the deterministic hypotheses of the BR2+ transfer, and `QbGood` of the
walk `Ẑ` of `M̂_{n,∞}`).  Every directed path of `M_{0,∞}` from a vertex of `M̂_{n,∞}` stays in `M̂_{n,∞}`, so a
family `u` of vertices of `M_{0,∞}` that are vertices of `M̂_{n,∞}` reachable from its root has a Busemann function
in `M_{0,∞}` exactly when the same family has one in the quadrant map of `Ẑ` (QB1).

* `busemannExists_congr`: `BusemannExists` only depends on `u` on `K`;
* `busemannExists_of_hatVtx`: **existence and uniqueness** of the Busemann function of `M_{0,∞}` along a family of
  vertices of `M̂_{n,∞}` (QB1 for the quadrant map, transported by BR2+);
* `eastAdmissible_of_tails`: the right boundary `eastVtx` is an admissible sequence for a family of tails of active
  edges of `M_{0,∞}` (S16.5: every `λ_m^-` reaches all but finitely many right-boundary vertices).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant

/-- `BusemannExists` only depends on the family `u` on `K`. -/
theorem busemannExists_congr {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    {u u' : ℤ → V} (h : ∀ k ∈ K, u k = u' k) :
    BusemannExists X K h0 u ↔ BusemannExists X K h0 u' := by
  have hA : ∀ w : ℕ+ → V, Admissible K u w ↔ Admissible K u' w := fun w => by
    unfold Admissible
    refine and_congr Iff.rfl (forall₂_congr fun k hk => ?_)
    rw [h k hk]
  have hB : ∀ U : K → ℤ, IsBusemann X K h0 u U ↔ IsBusemann X K h0 u' U := fun U => by
    unfold IsBusemann
    refine and_congr Iff.rfl (forall_congr' fun w => ?_)
    rw [hA w]
    refine imp_congr_right fun _ => forall_congr' fun k => forall_congr' fun k' => ?_
    rw [h k k.2, h k' k'.2]
  unfold BusemannExists
  simp only [hA, hB]

variable {ξ : ℤ → Step} {n : ℕ}

/-- **QB1 transported to `M_{0,∞}`.**  A family `u` of vertices of `M_{0,∞}` that are vertices of `M̂_{n,∞}`
reachable from its root has a unique Busemann function in `M_{0,∞}`, and an admissible sequence exists. -/
theorem busemannExists_of_hatVtx (hx : HatCtx ξ n) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (hu : ∀ k ∈ K, HatVtx ξ n (hpNat (u k))) :
    BusemannExists (V := HalfPlane (shiftSeq ξ 0)) X K h0 u := by
  classical
  let uh : ℤ → UsedHP (Zhat (shiftSeq ξ (n : ℤ))) := fun k =>
    if h : k ∈ K then Classical.choose (hu k h) else hatRoot ξ n
  have huh : ∀ k ∈ K, HatReach ξ n (uh k) ∧ (hatToHalf0 ξ n (uh k)).1 = hpNat (u k) := fun k hk => by
    have := Classical.choose_spec (hu k hk)
    simpa only [uh, dif_pos hk] using this
  have hq := qb_existsUnique_isBusemann hx.hg X K h0 (fun k => (uh k).1)
    (fun k _ => qbCreated_of_used (uh k))
  have h1 : BusemannExists (V := HalfPlane (Zhat (shiftSeq ξ (n : ℤ)))) X K h0
      (fun k => (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).f (uh k)) := hq
  have h2 := ((usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).busemannExists_iff X K h0 uh).1 h1
  have h3 := (hat_busemannExists_half0 hx.hL hx.hR hx.hlink hx.hO hx.hV hx.hA hx.h213 hx.hmin X K h0 uh
    (fun k hk => (huh k hk).1)).1 h2
  exact (busemannExists_congr X K h0 (fun k hk => (huh k hk).2)).1 h3

/-- **The right boundary is admissible for a family of tails of active edges.**  Almost surely, if
`u k` is the tail `λ_{m_k}^-` of an active edge for each `k ∈ K`, then `eastVtx` is an admissible sequence for `u`. -/
theorem ae_east_admissible_tails (W : Weights) : ∀ᵐ ξ ∂W.lawZ,
    ∀ (K : Set ℤ) (u : ℤ → HalfPlane (shiftSeq ξ 0)),
      (∀ k ∈ K, ∃ m : ℕ, hpNat (u k) = endId (shiftSeq ξ 0) m false) →
        Admissible K u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) := by
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W, ae_east_reach W] with ξ hO hre K u hu
  have hR := hR_of_oscZ hO
  refine ⟨fun a b hab => ?_, fun k hk => ?_⟩
  · rw [seqOf_east_eq hR, seqOf_east_eq hR] at hab
    have h1 := eastVtx_eta hR (a : ℕ)
    have h2 := eastVtx_eta hR (b : ℕ)
    have h3 : endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) a) false =
        endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) b) false := hab
    rw [← h3] at h2
    exact PNat.coe_injective (BipolarBusemann.Internal.Quadrant.rightBdy_inj hR h1 h2)
  · obtain ⟨m, hm⟩ := hu k hk
    obtain ⟨m₀, -, hm₀⟩ := hre m
    rw [Filter.eventually_atTop]
    refine ⟨m₀.toPNat', fun j hj => ?_⟩
    have hj' : m₀ ≤ (j : ℕ) := by
      have := PNat.coe_le_coe _ _ |>.2 hj
      simp only [Nat.toPNat'_coe] at this
      split_ifs at this <;> omega
    rw [seqOf_east_eq hR]
    have hsrc : u k = hatSrc ξ m := by
      show hpOf (shiftSeq ξ 0) (hpNat (u k)) = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) m false)
      rw [hm]
    rw [hsrc]
    exact hm₀ j hj'

end BipolarBusemann.Internal.Section4

end
