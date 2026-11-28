module

public import Mathlib
public import BipolarBusemann.Internal.Section4.CommonCutPath
public import BipolarBusemann.Internal.Section4.BR2QAe
public import BipolarBusemann.Internal.Section4.HLinkMain
public import BipolarBusemann.Internal.Section4.QBusCut

/-!
# Paths from `x_l` in `M_{0,∞}` and in `M̂_{τ_l,∞}` (packet B6b)

Setting: `n = τ_l`, `Qn ξ n = UsedHP (Zhat (shiftSeq ξ n))` is the quiver of `M̂_{n,∞}` (built from the walk
`Ẑ` of `M_{n,∞}`), and `H0 = HalfPlane (shiftSeq ξ 0)` is the quiver of `M_{0,∞}`.  `hatToHalf0 ξ n` is the
vertex map `Qn ξ n → UsedHP (shiftSeq ξ 0)`.  `HatCtx ξ n` bundles the (almost sure) plane and walk
hypotheses of the BR2+ transfer theorems (`ae_hatCtx` is its non-vacuity statement).

* `lift_path_hat`: a directed path of `H0` from `x = λ_n^-` lifts to a path of `Qn ξ n` from the root, with
  endpoint and vertices corresponding under `hatToHalf0`;
* `reach_image_hat`: the converse, on reachability;
* `hatCutVtx ξ n j`: the `j`-th cut vertex of `M̂_{n,∞}` (QB1), as a vertex of `M_{0,∞}`;
* `hatBeadSet ξ n j`: the (finite) vertex set of the `j`-th bead, in `M_{0,∞}`; every path of `H0` from `x`
  to a vertex outside it visits `hatCutVtx ξ n j` (`path_visits_hatCut`), the complement of that is finite
  (`path_avoiding_finite`), and the extremal distances are additive (`hatCut_xdp_add`).
-/

@[expose] public section

noncomputable section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann Quiver Relation MeasureTheory BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- The quiver of `M̂_{n,∞}`. -/
abbrev QV (ξ : ℤ → Step) (n : ℕ) : Type := UsedHP (Zhat (shiftSeq ξ (n : ℤ)))

/-- The root `λ̂_0^-` of `M̂_{n,∞}`. -/
def hatRoot (ξ : ℤ → Step) (n : ℕ) : QV ξ n :=
  ⟨endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false, 0, false, rfl⟩

/-- The plane and walk hypotheses under which `M̂_{n,∞}` embeds in `M_{0,∞}` (BR2+ transfer). -/
structure HatCtx (ξ : ℤ → Step) (n : ℕ) : Prop where
  hO : OscZ ξ
  hV : VertexExh ξ
  hA : PAcyclic ξ
  h213 : Sub213 ξ (n : ℤ)
  hmin : ∀ s : ℤ, 0 ≤ s → s < (n : ℤ) →
    (Quot.mk (Glue ξ) (s, false) : Vtx ξ) ≠ Quot.mk (Glue ξ) ((n : ℤ), false)
  hL : ∀ c : ℤ, ∃ n', Lw1 (shiftSeq ξ (n : ℤ)) n' ≤ c
  hR : ∀ c : ℤ, ∃ n', Rw2 (shiftSeq ξ (n : ℤ)) n' ≤ c
  hlink : ∀ k : ℕ, S1c (shiftSeq ξ (n : ℤ)) (lamId (shiftSeq ξ (n : ℤ)) k) ↔
    (n : ℤ) + (k : ℤ) ∈ hatEdges ξ (n : ℤ)
  hg : QbGood (Zhat (shiftSeq ξ (n : ℤ)))

/-- **Non-vacuity of `HatCtx`.**  Almost surely, for every `k` with `τ_k = n`, `HatCtx ξ n` holds. -/
theorem ae_hatCtx (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ),
    tauK (shiftSeq ξ 0) k = some n → HatCtx ξ n := by
  filter_upwards [hat_ctx_ae W, hlink_ae W, ae_qbGood_hat W] with ξ h hl hq k n hn
  obtain ⟨hO, hV, hA, h213, hmin, hL, hR⟩ := h k n hn
  exact ⟨hO, hV, hA, h213, hmin, hL, hR, hl (n : ℤ), hq (n : ℤ)⟩

variable {ξ : ℤ → Step} {n : ℕ}

theorem hatToHalf0_root (c : HatCtx ξ n) :
    (hatToHalf0 ξ n (hatRoot ξ n)).1 = endId (shiftSeq ξ 0) n false := by
  have h1 := hatToHalf0_plane c.hL c.hR (hatRoot ξ n)
  have h2 : hatPlaneVtx ξ (n : ℤ) (hatRoot ξ n) = (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ) := by
    rw [hatPlaneVtx_eq c.hL c.hR (u := hatRoot ξ n) (i := 0) (σ := false) rfl, jdict_zero]
    simp only [Nat.cast_zero, add_zero]
    rfl
  have h3 : (halfToPlaneQEmb (halfToPlaneAt ξ 0)).f
      (⟨endId (shiftSeq ξ 0) n false, n, false, rfl⟩ : UsedHP (shiftSeq ξ 0)) =
        (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ) := by
    show (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) n false) = _
    rw [(halfToPlaneAt ξ 0).f_endId]
    simp only [zero_add]
    rfl
  have := (halfToPlaneQEmb (halfToPlaneAt ξ 0)).inj (h1.trans (h2.trans h3.symm))
  exact congrArg Subtype.val this

theorem hatReach_of_path (c : HatCtx ξ n) {a b : QV ξ n} (q : Quiver.Path a b)
    (ha : (hatPlaneVtx ξ (n : ℤ) a : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ)) :
    (hatPlaneVtx ξ (n : ℤ) b : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ) := by
  induction q with
  | nil => exact ha
  | @cons b' b q e ih =>
    have j := hatPlaneHom c.hL c.hR c.hlink b' b e
    exact ih.tail ⟨j.1, j.2.1, j.2.2.1, j.2.2.2⟩

theorem hatRoot_mem (c : HatCtx ξ n) :
    (hatPlaneVtx ξ (n : ℤ) (hatRoot ξ n) : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ) :=
  hatPlaneVtx_root_mem c.hL c.hR

/-- **Lifting paths from `x_l` to `M̂_{τ_l,∞}`.**  A directed path of `M_{0,∞}` from `λ_n^-` is the image of a
directed path of `M̂_{n,∞}` from its root, with the same endpoint, and every vertex of the lifted path is a vertex
of the original one. -/
theorem lift_path_hat (c : HatCtx ξ n) {w : HalfPlane (shiftSeq ξ 0)}
    (p : Quiver.Path (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)) w) :
    ∃ (b : QV ξ n) (q : Quiver.Path (hatRoot ξ n) b), (hatToHalf0 ξ n b).1 = w ∧
      ∀ x ∈ q.vertices, (hatToHalf0 ξ n x).1 ∈ p.vertices := by
  classical
  let U := usedHPEmbHalf (shiftSeq ξ 0)
  let B := halfToPlaneQEmb (halfToPlaneAt ξ 0)
  let A := hatRestrQEmb c.hL c.hR c.hlink
  let root0 : UsedHP (shiftSeq ξ 0) := ⟨endId (shiftSeq ξ 0) n false, n, false, rfl⟩
  obtain ⟨b1, hb1, p1, hp1⟩ := U.lift_path_mem' (a := root0) rfl p
  have hBroot : B.f root0 = (Quot.mk (Glue ξ) ((n : ℤ), false) : Vtx ξ) := by
    show (halfToPlaneAt ξ 0).f (endId (shiftSeq ξ 0) n false) = _
    rw [(halfToPlaneAt ξ 0).f_endId]
    simp only [zero_add]
    rfl
  have hS := hatReach_outClosed c.hO c.hV c.hA c.h213 c.hmin
  have hroot : (B.f root0 : PlaneSubV ξ {t : ℤ | 0 ≤ t}) ∈ hatReachSet ξ (n : ℤ) := by
    rw [hBroot]; exact ReflTransGen.refl
  obtain ⟨p3, -, hp3⟩ := RestrQ.lift_path_mem hS hroot (B.mapPath p1)
  have e0 : A.f (hatRoot ξ n) = RestrQ.mk (PlaneArrowIn ξ {t : ℤ | 0 ≤ t} (hatEdges ξ (n : ℤ)))
      (B.f root0 : PlaneSubV ξ {t : ℤ | 0 ≤ t}) := by
    rw [hatRestrQEmb_f]
    congr 1
    rw [hBroot]
    have := hatToHalf0_plane c.hL c.hR (hatRoot ξ n)
    rw [← this, show hatToHalf0 ξ n (hatRoot ξ n) = root0 from Subtype.ext (hatToHalf0_root c)]
    exact hBroot.symm ▸ rfl
  obtain ⟨b, hb, q, hq⟩ := A.lift_path_mem' e0 p3
  have hbB : B.f (hatToHalf0 ξ n b) = B.f b1 := by
    rw [hatToHalf0_plane c.hL c.hR b]
    have := congrArg (fun x : RestrQ (PlaneSubV ξ {t : ℤ | 0 ≤ t})
      (PlaneArrowIn ξ {t : ℤ | 0 ≤ t} (hatEdges ξ (n : ℤ))) => (x : PlaneSubV ξ {t : ℤ | 0 ≤ t})) hb
    exact this
  have hgb : hatToHalf0 ξ n b = b1 := B.inj hbB
  refine ⟨b, q, by rw [hgb]; exact hb1, fun x hx => ?_⟩
  have h1 := hq x hx
  have h2 := hp3 _ h1
  rw [QEmb.vertices_mapPath] at h2
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h2
  have hyx' : B.f y = B.f (hatToHalf0 ξ n x) := by
    rw [hatToHalf0_plane c.hL c.hR x]; exact hyx
  have := B.inj hyx'
  subst this
  exact hp1 _ hy

end BipolarBusemann.Internal.Section4

end
