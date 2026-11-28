module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CompareGeo
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.leftVtxHalf
public import BipolarBusemann.Internal.Quadrant.InfGeodLink

/-!
# Comparison of `M_{0,∞}` and `M̂_{n,∞}` (packet C3a), part 3: the start vertices

`HatVtx ξ n v`: the vertex id `v` of `M_{0,∞}` is the image under `hatToHalf0` of a vertex of `M(ẑ)` reachable
from the root of `M̂_{n,∞}`.  It holds for

* `x_k` at `n = τ_k` (`hatVtx_xk`);
* `y_k`, `k ≥ 0`, at `n = 0` (`hatVtx_yVtx`);
* `z_k`, `k ≥ 0`, at `n = τ_{-1}` (`hatVtx_zVtx`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The vertex `v` of `M_{0,∞}` is a vertex of `M̂_{n,∞}` reachable from `λ_n^-` inside `M̂_{n,∞}`. -/
def HatVtx (ξ : ℤ → Step) (n : ℕ) (v : ℕ) : Prop :=
  ∃ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a ∧ (hatToHalf0 ξ n a).1 = v

variable {ξ : ℤ → Step} {n : ℕ}

theorem hatReach_root (hc : CmpCtx ξ n) : HatReach ξ n (usedEnd ξ n 0 false) := by
  unfold HatReach
  rw [hatPlaneVtx_eq hc.hL hc.hR (u := usedEnd ξ n 0 false) (i := 0) (σ := false) rfl, jdict_zero]
  simp only [Nat.cast_zero, add_zero]
  exact ReflTransGen.refl

theorem hatVtx_root (hc : CmpCtx ξ n) : HatVtx ξ n (endId (shiftSeq ξ 0) n false) := by
  refine ⟨usedEnd ξ n 0 false, hatReach_root hc, ?_⟩
  rw [hatToHalf0_endId hc (usedEnd ξ n 0 false) 0 false rfl, jdict_zero, add_zero]

include ξ in
/-- Following an edge of `M_{0,∞}` from a vertex of `M̂_{n,∞}` stays in `M̂_{n,∞}`. -/
theorem hatVtx_step (hc : CmpCtx ξ n) {u e w : ℕ} (hu : HatVtx ξ n u)
    (hact : IsActiveEdge (shiftSeq ξ 0) e) (htail : edgeEnd (shiftSeq ξ 0) e false = some u)
    (hhead : edgeEnd (shiftSeq ξ 0) e true = some w) :
    HatVtx ξ n w ∧ ∃ j, e = lamId (shiftSeq ξ 0) (n + jdict (shiftSeq ξ (n : ℤ)) j) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hact
  rw [edgeEnd_lamId] at htail hhead
  have hr : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false))
      (Quot.mk (Glue ξ) ((t : ℤ), false)) := by
    have e2 := hatToHalf0_plane hc.hL hc.hR a
    have e3 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f (hatToHalf0 ξ n a) =
        (Quot.mk (Glue ξ) ((t : ℤ), false) : Vtx ξ) := by
      show planeVtxOf ξ 0 (hatToHalf0 ξ n a).1 = _
      rw [← Option.some.inj htail, planeVtxOf_endId, zero_add]
    rw [e3] at e2
    have h' : ReflTransGen (HatStep ξ (n : ℤ)) (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ)
        (hatPlaneVtx ξ (n : ℤ) a : Vtx ξ) := ha
    rw [← e2] at h'
    exact h'
  obtain ⟨hn, ht⟩ := half_edge_in_hat hc hr
  obtain ⟨j, hj⟩ := exists_hatIdx hc hn ht
  subst hj
  have e1 : usedEnd ξ n j false = a := by
    have := hatToHalf0_endId hc (usedEnd ξ n j false) j false rfl
    exact hatToHalf0_inj hc.hL hc.hR (Subtype.ext (this.trans (Option.some.inj htail)))
  refine ⟨⟨usedEnd ξ n j true, ?_, ?_⟩, j, rfl⟩
  · exact hatReach_head hc ha (congrArg Subtype.val e1)
  · rw [hatToHalf0_endId hc (usedEnd ξ n j true) j true rfl]
    exact Option.some.inj hhead

include ξ in
theorem hatVtx_xk (hc : CmpCtx ξ n) {k : ℤ} {v : ℕ} (hn : tauK (shiftSeq ξ 0) k = some n)
    (hv : xk (shiftSeq ξ 0) k = some v) : HatVtx ξ n v := by
  obtain ⟨v', hv', hnv, -⟩ := tauK_spec hn
  have : v = v' := Option.some.inj (hv.symm.trans hv')
  subst this
  rw [← hnv]
  exact hatVtx_root hc

include ξ in
/-- The vertices of a leftmost path from a vertex of `M̂_{n,∞}` are vertices of `M̂_{n,∞}`. -/
theorem hatVtx_leftVtx (hc : CmpCtx ξ n) {v : ℕ} (hv : HatVtx ξ n v) :
    ∀ (k : ℕ) {w : ℕ}, leftVtxHalf (shiftSeq ξ 0) v k = some w → HatVtx ξ n w := by
  intro k
  induction k with
  | zero =>
    intro w hw
    have : v = w := Option.some.inj hw
    rwa [← this]
  | succ k ih =>
    intro w hw
    simp only [leftVtxHalf] at hw
    obtain ⟨u, hu, hw'⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨e, he, hw''⟩ := Option.bind_eq_some_iff.mp hw'
    obtain ⟨hact, htail⟩ := leftOutHalf_spec _ he
    exact (hatVtx_step hc (ih hu) hact htail hw'').1

include ξ in
theorem hatVtx_yVtx (hc : CmpCtx ξ 0) {k : ℕ} {w : ℕ} (hw : yVtx (shiftSeq ξ 0) k = some w) :
    HatVtx ξ 0 w :=
  hatVtx_leftVtx hc (hatVtx_root hc) k hw

include ξ in
theorem hatVtx_zVtx (hc : CmpCtx ξ n) (hn : tauK (shiftSeq ξ 0) (-1) = some n)
    {j : ℕ} {w : ℕ} (hw : zVtx (shiftSeq ξ 0) j = some w) : HatVtx ξ n w := by
  obtain ⟨u, hu, hw'⟩ := Option.bind_eq_some_iff.mp hw
  exact hatVtx_leftVtx hc (hatVtx_xk hc hn (by simpa [xk] using hu)) j hw'

end BipolarBusemann.Internal.Section4

end
