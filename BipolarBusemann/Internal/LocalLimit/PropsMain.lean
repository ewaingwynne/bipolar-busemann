module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Local.LocalMap_IsLocallyPlanar
public import BipolarBusemann.Frozen.Local.LocalMap_IsInfinite
public import BipolarBusemann.Frozen.Local.ballOfPlane
public import BipolarBusemann.Internal.KMSW.KMapPlanar
public import BipolarBusemann.Internal.LocalLimit.BallExhaust
public import BipolarBusemann.Internal.LocalLimit.PropsBall

/-!
# The whole-plane map is infinite and locally planar (packet LL-Q1, part 1)

On `VertexExh ξ` the plane map exists and its radius-`r` ball is the window ball `BFun K r ξ`, the ball class
of the finite stage `m_{-K,K}` rooted at `λ_0`, on the event `G_{K,r}` where all vertices within distance `r`
of the root are off the outer cycle of the stage.

* *locally planar*: the stage is planar (`kmap_isPlanar`) and the ball of a planar finite map is planar
  (`PropsBall.repOf_planar`);
* *infinite*: on `G_{K,r}` the outer dart is not within distance `r` of the root, so the ball has more than
  `r` darts (`PropsBall.card_keep`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann

namespace Internal.LocalLimit.PropsMain

open KState Internal.LocalLimit.Ball

theorem kRF_planar {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    (kRF s hs r0).toCombinatorialMap.IsPlanar := kmap_isPlanar hs

theorem kRF_connected {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) :
    (kRF s hs r0).toCombinatorialMap.IsConnected := Good.isConnected hs

/-- A stage ball has a planar representative on `Fin N`. -/
theorem stage_ball_planar {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ) :
    ∃ (N : ℕ) (B : RFMap N), B.cls = BS s hs r0 r ∧ B.toCombinatorialMap.IsPlanar :=
  ⟨_, PropsBall.repOf (kRF s hs r0) r, PropsBall.repOf_cls _ r,
    PropsBall.repOf_planar _ r (kRF_planar hs r0)⟩

/-- On `GS`, the ball of a stage has more than `r` darts. -/
theorem stage_ball_big {s : KState} (hs : Good s) (r0 : Fin (2 * s.E.length)) (r : ℕ)
    (hG : GS s hs r0 r) :
    ∃ (N : ℕ) (B : RFMap N), B.cls = BS s hs r0 r ∧ r < N := by
  refine ⟨_, PropsBall.repOf (kRF s hs r0) r, PropsBall.repOf_cls _ r, ?_⟩
  let o : Fin (2 * s.E.length) := ⟨2 * s.active, by
    have := hs.inv.wf.lt s.active (by simp [hs.inv.wf.active_mem]); omega⟩
  have ho : o ∉ (kRF s hs r0).Reach r := by
    intro h
    exact hG o h _ (active_dart_mem hs) rfl
  exact PropsBall.card_keep (kRF s hs r0) r (kRF_connected hs r0) o ho

theorem limit_planar {ξ : ℤ → Step} {K r : ℕ} {x : LocalMap} (hx : x.ball r = BFun K r ξ) :
    ∃ (N : ℕ) (B : RFMap N), B.cls = x.ball r ∧ B.toCombinatorialMap.IsPlanar := by
  rw [hx]
  exact stage_ball_planar _ _ r

theorem limit_big {ξ : ℤ → Step} {K r : ℕ} (hG : ξ ∈ GEv K r) {x : LocalMap}
    (hx : x.ball r = BFun K r ξ) :
    ∃ (N : ℕ) (B : RFMap N), B.cls = x.ball r ∧ r < N := by
  rw [hx]
  exact stage_ball_big _ _ r hG

/-- **The plane map exists, is locally planar and infinite**, on the almost sure event `VertexExh`. -/
theorem limit_exists_planar_infinite {ξ : ℤ → Step} (hV : VertexExh ξ) :
    ∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.IsLocallyPlanar ∧ x.IsInfinite := by
  obtain ⟨x, hx, K, hK⟩ := ballOfPlane_eq_some_of_vertexExh hV
  refine ⟨x, hx, fun r => limit_planar (hK r).2, fun m => ?_⟩
  obtain ⟨N, B, hB, hN⟩ := limit_big (hK m).1 (hK m).2
  exact ⟨m, N, B, hB, hN⟩

end Internal.LocalLimit.PropsMain

end BipolarBusemann

end
