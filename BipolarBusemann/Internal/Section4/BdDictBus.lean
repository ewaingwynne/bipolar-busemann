module

public import Mathlib
public import BipolarBusemann.Internal.Section4.BdDictLB
public import BipolarBusemann.Internal.Section4.Prop18YMain

/-!
# Busemann functions along the left boundary of the quadrant (packet BD-CORE)

`bd_busemann_quadrant_eq`: a Busemann function of `M_{0,∞}` along a family of vertices of `M̂_{n,∞}` is the
quadrant functional `qbBus` of the quadrant map `ẑ` along the corresponding family of vertices of `ẑ`.  The
quadrant has a Busemann function along every family of created vertices (`qb_isBusemann`); it transports to
`M_{0,∞}` by BR2+ (`hat_isBusemann_half0`) and Busemann functions are unique given an admissible sequence.
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Quadrant

/-- `IsBusemann` only depends on the family `u` on `K`. -/
theorem bd_isBusemann_congr {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    {u u' : ℤ → V} (h : ∀ k ∈ K, u k = u' k) (U : K → ℤ) :
    IsBusemann X K h0 u U ↔ IsBusemann X K h0 u' U := by
  have hA : ∀ w : ℕ+ → V, Admissible K u w ↔ Admissible K u' w := fun w => by
    unfold Admissible
    refine and_congr Iff.rfl (forall₂_congr fun k hk => ?_)
    rw [h k hk]
  unfold IsBusemann
  refine and_congr ?_ (forall_congr' fun w => ?_)
  · exact Iff.rfl
  · rw [hA w]
    refine imp_congr_right fun _ => forall_congr' fun k => forall_congr' fun k' => ?_
    rw [h k k.2, h k' k'.2]

variable {ξ : ℤ → Step} {n : ℕ}

theorem bd_busemann_quadrant_eq (hx : HatCtx ξ n) (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K)
    (uh : ℤ → UsedHP (Zhat (shiftSeq ξ (n : ℤ)))) (huh : ∀ k ∈ K, HatReach ξ n (uh k))
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (hu : ∀ k ∈ K, (hatToHalf0 ξ n (uh k)).1 = u k)
    (U : K → ℤ) (hU : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) X K h0 u U) :
    U = fun k : K => qbBus (Zhat (shiftSeq ξ (n : ℤ))) X (uh k).1 (uh 0).1 := by
  have hq := qb_isBusemann hx.hg X K h0 (fun k => (usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).f (uh k))
    (fun k _ => qbCreated_of_used (uh k))
  have h2 := ((usedHPEmbHalf (Zhat (shiftSeq ξ (n : ℤ)))).isBusemann_iff X K h0 uh
    (fun k : K => qbBus (Zhat (shiftSeq ξ (n : ℤ))) X (uh k).1 (uh 0).1)).1 hq
  have h3 := (hat_isBusemann_half0 hx.hL hx.hR hx.hlink hx.hO hx.hV hx.hA hx.h213 hx.hmin X K h0 uh
    (fun k : K => qbBus (Zhat (shiftSeq ξ (n : ℤ))) X (uh k).1 (uh 0).1)
    (fun k hk => huh k hk)).1 h2
  have h4 := (bd_isBusemann_congr X K h0 hu _).1 h3
  have hadm := (busemannExists_of_hatVtx hx X K h0 u (fun k hk =>
    ⟨uh k, huh k hk, hu k hk⟩)).1
  obtain ⟨w, hw⟩ := hadm
  exact qb_isBusemann_unique hw hU h4

end BipolarBusemann.Internal.Section4

end
