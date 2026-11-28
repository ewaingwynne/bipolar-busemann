# Interface for the boundary dictionary M̂ ↔ M_{0,∞} (packets C3a-G1, C3a-G2, B12a-Z, B12a-LB)

Status: design only. Every Lean block in this file was elaborated in one probe (`.lake/probes/bdict/Interface.lean`, deleted afterwards),
importing `CompareMain`, `Prop18YZ`, `PlaneDictBeta`; all statements compile with only `sorry` warnings (14 warnings, 0 errors), and the
last block (`prop18_z_unconditional := ae_prop18_z_of_exists W X (ae_zVtx_isSome W)`) typechecks. Probe preamble:

```lean
import BipolarBusemann.Internal.Section4.CompareMain
import BipolarBusemann.Internal.Section4.Prop18YZ
import BipolarBusemann.Internal.Section4.PlaneDictBeta
open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball
```
Notation: `ẑ = Zhat (shiftSeq ξ n)`, `ζ' = shiftSeq ξ n`, `ζ₀ = shiftSeq ξ 0`; `ι = hatEdgeId ξ n`; `HasOut ζ v = ∃ k, endId ζ k false = v` (frozen).

## 0. Findings that shape the design

1. **All four gaps are one fact about out-selectors, plus one planar closure fact (G2).** Oracle (section 5): at every stable vertex of M̂
   (root, left boundary, right boundary, both, on ∂M_{0,∞}, interior), `leftOut`/`rightOut` of M_{0,∞} equal ι of those of the quadrant
   map, and both are defined. Reason: the out-darts of a vertex of M̂ are all M̂-darts (`hatVtx_step`; `hmin` in `CmpCtx` rules out
   out-edges before time n at the root), they form a contiguous block in the rotation, and a gap between consecutive M̂-darts that
   contains non-M̂ darts is an *external* corner of M̂.
2. **Do not compare ẑ with ζ₀ directly at stage level.** Use the plane as the common reference: ẑ → ζ' (same n, `StageMatch` first
   return) and ζ' → plane, ζ₀ → plane (both the same new lemma N1, shifts n and 0). Reason: the plane lemma `rightOutPlane_isSome`
   gives definedness for free, which is exactly what `leftOut_half_plane` lacks (its hypothesis `hh`) and what Z needs.
3. **LB needs no `ulEntry`/`leftBdyVtx` combinatorics.** `yVtx ζ k` is `leftVtxHalf ζ (endId ζ 0 false) k` for any ζ, so
   `yVtx ẑ` *is* the left boundary of the quadrant, and LB is an induction on the core theorem. (`yVtx_eq_bvtx` cannot be used for ẑ:
   it needs `Lw1` unbounded below, false for the conditioned walk.)
4. **G2 is true for any directed path q of ẑ from a, not only geodesics** (oracle, 158,753 regions). Recommended route: dual-closure
   induction in M_{0,∞} with a closure lemma proved *inside the quadrant ẑ* by `regionFacesC_not_outer` on ẑ's bead frames. No bead frames
   of ζ₀ are needed (this differs from the earlier suggestion).

## 1. Shared core

Composition for the **left** selector at a vertex `a` of M(ẑ) (right is identical with `rightOut`, `isRightOut`, `rightNb`):

```
 leftOutHalf ẑ a  --N2 (stage first return, ι∘jdict)-->  leftOutHalf ζ' (endId ζ' (jdict i) σ)
                                                          --N1 at shift n (plane time t ≥ n)--> leftOutPlane ξ (n+jdict i) σ = some t
 leftOutHalf ζ₀ (hatToHalf0 a).1  <--N1 at shift 0 (t ≥ 0)-- same plane point  (hatToHalf0_endId: endId ζ₀ (n+jdict i) σ)
```
Plane time bound for both uses: `hat_reach_no_past` (ContainPath) + `hatReach_pStep` give: out-edges at a reachable vertex have time ≥ n.

### N1 (new, about 500–800 lines): half-plane selector = plane selector, no definedness hypothesis
```lean
theorem leftOut_half_plane_nodef {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {m : ℤ} {i : ℕ}
    {σ : Bool} {t : ℤ} (hp : leftOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    leftOutHalf (shiftSeq ξ m) (endId (shiftSeq ξ m) i σ) = some (lamId (shiftSeq ξ m) (t - m).toNat)
theorem rightOut_half_plane_nodef {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) {m : ℤ} {i : ℕ}
    {σ : Bool} {t : ℤ} (hp : rightOutPlane ξ (m + (i : ℤ)) σ = some t) (hmt : m ≤ t) :
    rightOutHalf (shiftSeq ξ m) (endId (shiftSeq ξ m) i σ) = some (lamId (shiftSeq ξ m) (t - m).toNat)
```
Reuse: copy the skeleton of `PlaneDictBeta.leftOut_half_plane` (exists_int_point, `leftOutPlane_eq_of_interior`, `EmbV.run`, `endId_embV`,
`Loc`, `leftNb_transport`, `Loc.isLeftOut_eq`, `Loc.isRightOut_eq`). The only change: the plane dart `d*` (time t ≥ m) is the image of an
s-dart; show `s.isLeftOut d` for it **and** that no other s-out-dart at the vertex is `isLeftOut` (so `leftOut = some`), instead of
assuming `hh` and using uniqueness. New stage ingredient: the corner after `d*` in `s` either has an s-neighbour that is not a present
out-dart (plane order: out-block contiguous, `d*` leftmost) or its gap contains only non-s plane darts, in which case `d* ∈ s.outerCycle`
(the s-face there contains past edges, so it is the external face). This is `EmbV.rot_firstRet` (PlaneRotMain) read at outer corners plus
the characterisation `d ∈ outerCycle ⇔ d lies in no recorded face` (`phiInv?` in `KState_phiInv_opt`). Other out-darts: their ccw neighbour
is the next plane out-dart, either in `s` (not left-out) or skipped only if it has negative time, which lies to the right of `d*`.
Hypothesis `hmt` is necessary: at boundary vertices of M_{m,∞} on β_m^R the plane rightmost out-edge has past time (oracle: 3,431 such
vertices excluded, never on the left selector).

### N2 (new, about 600–900 lines): quadrant selector = M_{n,∞} selector
```lean
theorem leftOut_hat_prime (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool}
    (hr : HatReach ξ n (usedEnd ξ n i σ)) (ht : HasOut ẑ (endId ẑ i σ)) :
    ∃ j, leftOutHalf ẑ (endId ẑ i σ) = some (lamId ẑ j) ∧
      leftOutHalf ζ' (endId ζ' (jdict ζ' i) σ) = some (lamId ζ' (jdict ζ' j))
-- rightOut_hat_prime: same with rightOutHalf
```
(ẑ, ζ' abbreviate `Zhat (shiftSeq ξ (n:ℤ))`, `shiftSeq ξ (n:ℤ)`; full text is in section 6.)
Proof plan. (i) Stage level, for the pair `s = stageN ζ' (nS ζ' k)`, `ŝ = stageN ẑ k` with `StageMatch s ŝ D ι` and `DictB`
(`canon_at`, as used in `faceSide_hat_to_prime`): for every ŝ-dart `d` at a vertex `v` all of whose s-out-darts have edges in `D`,
`ŝ.isLeftOut d = s.isLeftOut (dPhi ι d)` and `isRightOut` likewise. Cases: (a) `s.leftNb (dPhi d)` is the image of `ŝ.leftNb d` (first
return of length 1): equal by `presentFwd` preservation (`StageMatch.flag`). (b) the first return skips non-D darts `x`: out-darts at a
v-closed vertex are all in D, so `x` is not present-fwd, hence `s.isLeftOut (dPhi d)` holds by the `!presentFwd` clause; on the ŝ side
`d ∈ ŝ.outerCycle` must be shown: if `d` were in a recorded ŝ-face, `DictB.faces` + `faceCycle_map` (Lemma413Rot) puts its
φ-predecessor, which is `x^1`, in `dPhi ι (ŝ-darts)`, contradiction. (c) converse: `d ∈ ŝ.outerCycle` and the next ŝ-dart `y` present-out:
then ŝ says "left-out" while s sees `dPhi y` as neighbour; this case is excluded because an ŝ-outer corner between two consecutive
D-darts forces non-D darts between them in s (otherwise the s-face at that corner has all its edges reachable from the common source
vertex, hence in D, hence is the image of an ŝ-face). This is the "outer-corner clause" the C3a worker reported. (ii) Limit: `evLim`
along `k → ∞` of the ŝ selector equals the evLim along `nS ζ' k` of the s selector, which exists by N1 (definedness!) and is `some`;
uniqueness of the ŝ candidate follows from the iff of (i).

### Core (assembled, about 250 lines)
```lean
theorem leftOut_hat_half (hc : CmpCtx ξ n) (a : UsedHP ẑ) (ha : HatReach ξ n a) (ht : HasOut ẑ a.1) :
    ∃ e, leftOutHalf ẑ a.1 = some e ∧ leftOutHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 = some (hatEdgeId ξ n e)
-- rightOut_hat_half: same
```
Proof: pick `i σ` with `endId ẑ i σ = a.1` (`a.2`), `hatToHalf0_endId`, N2 at `(i,σ)`, then plane point `(n + jdict i, σ)`:
`leftOutPlane_isSome` gives `t`; `t ≥ n` from `hat_reach_no_past` (via `hatPlaneVtx_eq`, `hatReach_pStep`); N1 at `m = n` and `m = 0`
(`lamId ζ' (jdict j)` and `lamId ζ₀ (n + jdict j)` both correspond to time `n + jdict j`; `hatEdgeId_lam`).
Non-vacuity: hypotheses are satisfied for `n = τ_k` a.s. (`cmpCtx_ae`); `HasOut` for heads: next lemma.
```lean
theorem ae_hat_hasOut (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
    ∀ i, HasOut ẑ (endId ẑ i true)
```
Size about 100 lines: `Quadrant/StructureG0` (`∀ᵐ ζ ∂μ, ∀ v, (∃ k, v < (stageN ζ k).nv) → HasOut ζ v`) transported by `law_hat_tau_isQuadrantLaw`
exactly as `ae_qmost_hat_tau` does; the `n = 0` case is a single instance with `zl_br1_isQuadrantLaw`.

## 2. The four targets

### G1: barrier equality (`hB` of `isQMost_hat_to_half_of_barrier`), about 150 lines
```lean
theorem leftVtx_hat_half (hc : CmpCtx ξ n) (hout : ∀ i, HasOut ẑ (endId ẑ i true)) (a : UsedHP ẑ) (ha : HatReach ξ n a)
    (ht : HasOut ẑ a.1) (k : ℕ) :
    ∃ a' : UsedHP ẑ, HatReach ξ n a' ∧ leftVtxHalf ẑ a.1 k = some a'.1 ∧
      leftVtxHalf (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 k = some (hatToHalf0 ξ n a').1
theorem barrier_hat_eq (hc : CmpCtx ξ n) (hout : ∀ i, HasOut ẑ (endId ẑ i true)) (left : Bool) (a : UsedHP ẑ)
    (ha : HatReach ξ n a) (ht : HasOut ẑ a.1) :
    barEdges left (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 = hatEdgeId ξ n '' barEdges left ẑ a.1
```
Proof: induction on the path index (`rightPathHalf`/`leftPathHalf` unfold to `rightOutHalf` then head, then recurse): Core gives the edge,
`edgeEnd_lamId` + `hatToHalf0_endId` + `hatReach_head` (CompareGeo) the head vertex, `hout` the next `HasOut`. `leftVtx_hat_half` is the
same induction for `leftVtxHalf`. Consumer: `isQMost_hat_to_half_of_barrier` (`hB` is exactly `barrier_hat_eq`) for `a = x_k` (n = τ_k),
`y_k` (n = 0), `z_k` (n = τ_{-1}); the hypotheses come from `hatVtx_xk`, `hatVtx_yVtx`, `hatVtx_zVtx` (they give `HatVtx`, i.e. such an `a` with
`HatReach`; `HasOut a.1` holds since `a.1` is a tail by `yVtx_tail`/`zVtx_tail_of_succ`, or because `a` is `endId` of a tail).

### G2: no leak (`hNL` of `isQMost_half_to_hat_of_noLeak`), about 1000–1600 lines
```lean
theorem noLeak_hat (hc : CmpCtx ξ n) (hout : ∀ i, HasOut ẑ (endId ẑ i true)) (left : Bool) (X : XDPKind) (a : UsedHP ẑ)
    (ha : HatReach ξ n a) (ht : HasOut ẑ a.1) :
    ∀ q : ℕ → ℕ, IsInfGeodesic X ẑ a.1 q → ∀ e, IsActiveEdge ẑ e →
      hatEdgeId ξ n e ∈ BetweenEdgesHalf ζ₀ (hatEdgeId ξ n '' Set.range q) (barEdges left ζ₀ (hatToHalf0 ξ n a).1) (!left) →
      e ∈ BetweenEdgesHalf ẑ (Set.range q) (barEdges left ẑ a.1) (!left)
```
It is true as stated (oracle) and the geodesic hypothesis is not used by the argument (a directed path of M(ẑ) from a suffices); keep it
only to match `hNL`. **No weaker statement is needed**; an antisymmetry route (two q-most geodesics lie in each other's region ⇒ equal)
needs the same Jordan input and is not easier. Route (recommended):
1. Rewrite the barrier by `barrier_hat_eq`. Unfold `BetweenEdgesHalf`: the cases `e ∈ range q`, `e ∈ barrier` are immediate by `hatEdgeId_inj`.
2. Face case: `ι e` borders `f ∈ BetweenFacesHalf ζ₀ (ι q) (ι B̂) (!left)`. Prove by `ReflTransGen` induction that every such `f` is
   `ι f̂` with `f̂ ∈ BetweenFacesHalf ẑ q B̂ (!left)` (invariant). Seeds: the ζ₀-face on the `!left` side of `ι e'`, `e' ∈ q ∖ B̂`, is the
   image of the ẑ-face on that side (needs **(CL-seed)**: that side is not external in ẑ). Step across `e'' ∉ q ∪ B̂`: `e''` lies on the
   boundary of an ẑ-face, so is an ẑ-edge (**FI**), and the other side is an ẑ-face (**CL**) whose image is the new ζ₀-face
   (`faceSide_hat_to_half0`); `FaceAdjHalf` transfers.
3. **FI (new, about 200 lines)**: if the ζ₀-face `ι f̂` is on side `s` of an edge `e'`, then `e' = ι ê` with `faceSideHalf ẑ ê s = some f̂`.
   From `DictB.faces` (recorded faces map to recorded faces, whole cycle) + `faceSide_origin`/`faceSide_newFace` as in `CompareFace`; injectivity of face ids is
   `lamId_inj` for the creating edge.
4. **CL / CL-seed (new, the heart, about 600–1000 lines)**: a face of `BetweenFacesHalf ẑ q B̂ c` has no edge `ê ∉ q ∪ B̂` with an external
   side. In ẑ this is `Quadrant/InfGeodRegion.regionFacesC_not_outer` ("region faces have no outer dart outside g ∪ R") applied in a bead
   frame of ẑ (`InfGeodFrame.exists_frame`, `InfGeodBetween.between_iff`, `InfGeodSides.sides_localise`), where `q` and `B̂` are cut by a bead
   cut vertex: pass from the frozen `BetweenEdgesHalf` to `RegionFacesC M c g R` of the finite bead map and use that external darts of the
   bead map outside `g ∪ R` are external in ẑ, and conversely that an ẑ-external side of `ê` is an outer dart of every bead containing `ê`
   (`BeadStageLink`, `leftBdyEdges_at_cut`, `rightBdyEdges_at_cut`). `seed_mem` already isolates the hypothesis `¬ M.IsOuter (M.edgeInv d)`
   needed for seeds.
Fallback if CL resists: a plane Jordan argument with `jordan_ae`/`GeoCmp` (`RightFacesPlane` of the doubly infinite path through M̂) — larger.
Consumer: `existsUnique_half_of_hat` takes `hNL := noLeak_hat …`.

### Z: every z_k exists (B12a), about 80 lines after Core
```lean
theorem ae_zVtx_isSome (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, (zVtx (shiftSeq ξ 0) k).isSome
```
Assembly: `filter_upwards [cmpCtx_ae W, ae_tauK_isSome W, ae_hat_hasOut W]`; with `n = τ_{-1}` (`htau (-1)`), `ae_lb_z` below gives `zVtx ζ₀ k = some _`.
Client: `ae_prop18_z_of_exists W X (ae_zVtx_isSome W)` (typechecks in the probe as `prop18_z_unconditional`), which yields `prop_1_8_exists_z`
by the existing provider pattern used for `prop_1_8_exists_y` (measurable `Y₁ = busLimZ`, `measurable_busLimZ_shift`).

### LB: left-boundary dictionary (B12a), about 120 lines after Core
```lean
theorem ae_lb_y (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, ∃ a : UsedHP (Zhat (shiftSeq ξ ((0:ℕ):ℤ))),
    HatReach ξ 0 a ∧ yVtx (Zhat (shiftSeq ξ ((0:ℕ):ℤ))) k = some a.1 ∧ yVtx (shiftSeq ξ 0) k = some (hatToHalf0 ξ 0 a).1
theorem ae_lb_z (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, tauK (shiftSeq ξ 0) (-1) = some n → ∀ k : ℕ,
    ∃ a : UsedHP (Zhat (shiftSeq ξ (n:ℤ))), HatReach ξ n a ∧ yVtx (Zhat (shiftSeq ξ (n:ℤ))) k = some a.1 ∧
      zVtx (shiftSeq ξ 0) k = some (hatToHalf0 ξ n a).1
```
Proof: `leftVtx_hat_half` from `a = hatRoot ξ n` (`hatReach_root`, `hatToHalf0_endId` with `jdict_zero`: image `endId ζ₀ n false`);
`yVtx ẑ = leftVtxHalf ẑ (endId ẑ 0 false)` by definition; for `z_k`: `xk ζ₀ (-1) = xWest ζ₀ 1` (`xk` unfolds with `-(-1)`), and
`hatVtx_xk` identifies that vertex with `endId ζ₀ τ_{-1} false`. This is stated in terms of the *quadrant's own `yVtx`*, which is the form
`busLimY X ẑ` consumes (`busLimY X ζ k = busAlong X ζ (eastVtx ζ) (yVtx ζ k) (yVtx ζ 0)` for any ζ).

## 3. Assemblies

**Lemma 4.4 / 4.10 in M_{0,∞} (`∃!` for x_k, y_k, z_k).** For `x ∈ {x_k, y_k, z_k}` obtain `a` with `HatReach`, `(hatToHalf0 a).1 = x`
(`hatVtx_xk`, `hatVtx_yVtx` at `n = 0`, `hatVtx_zVtx` at `n = τ_{-1}`; `HatVtx` is literally `∃ a, HatReach ∧ …`). Quadrant `∃!` is
`ae_qmost_hat_tau`/`ae_qmost_hat_zero` (sealed `lemma_3_6`). Then `existsUnique_half_of_hat hc left X a ha (barrier_hat_eq …) (noLeak_hat …) hex`.
The probe records the packaged form `existsUnique_qmost_half` (a.s., all `τ_k`, all reachable `a`); at `n = 0` use `cmpCtx_zero_ae` and `ae_qmost_hat_zero`.
Suffix property etc. (B8a) then consumes `IsQMostGeodesic` in M_{0,∞} only.

**`prop_1_8_exists_z`.** `ae_zVtx_isSome` ⇒ `ae_prop18_z_of_exists` (existing). Then repeat the provider pattern of `prop_1_8_exists_y` (`Internal/Anchors/prop_1_8_exists_y.lean`).

**`prop_1_8_law_z`.** Given `Y, Y₁` with `hBY, hBY₁`:
1. `Y ξ k = busLimY X ζ₀ k` a.s. and `Y₁ ξ k = busLimZ X ζ₀ k` a.s.: `ae_prop18_y`, `ae_prop18_z_of_exists`+Z, uniqueness of Busemann functions along an admissible sequence (`busemannExists_of_hatVtx` gives uniqueness in M_{0,∞}).
2. For `n ∈ {0, τ_{-1}}`: the family `u k = a_k` (from LB) is a family of vertices of M(ẑ); `hat_isBusemann_half0` (BR2QFinal) turns `IsBusemann` in M_{0,∞} along `y_k` (resp. `z_k`) into `IsBusemann` in M(ẑ) along `a_k = yVtx ẑ k`;
   in the quadrant the function `busLimY X ẑ` is also `IsBusemann` along `yVtx ẑ k` (`isBusemann_busAlong`, east admissibility of the quadrant: the quadrant analogue
   of `ae_east_admissible_tails`, from `QBusAe`/`QbGood`), and `qb_isBusemann_unique` (QBusFin) gives `Y ξ = busLimY X (Zhat (shiftSeq ξ 0))` and
   `Y₁ ξ = busLimY X (Zhat (shiftSeq ξ τ_{-1}))` a.s.
3. `IdentDistrib`: both are `F ∘ (Zhat ∘ shiftSeq ∘ τ)` with `F = fun ζ k => busLimY X ζ k` measurable (`measurable_busLimY`); the two laws are equal by `law_hat_tau (-1)`
   (`W.lawZ.map (Zhat ∘ shift τ_{-1}) = W.lawZ.map (Zhat ∘ shift 0)`), measurability of `ξ ↦ Zhat (shiftSeq ξ τ)` as in `ae_qmost_hat_tau` (`hae`).
   Step 2 is the only new deterministic content (about 200 lines); its `hu` hypotheses are `HatReach` from LB.

## 4. Estimates and risks

| item | lines | confidence |
|---|---|---|
| N1 (left, right) | 500–800 | 75% that the stage argument closes as sketched; hardest part is the outer corner at boundary vertices of M_{m,∞} |
| N2 (left, right) | 600–900 | 70%; stage iff in cases (a)–(c), plus transfer along `nS` |
| Core, `ae_hat_hasOut`, `leftVtx_hat_half`, `barrier_hat_eq` | 500 | 90% |
| Z + LB + exists_z provider | 250 | 90% |
| law_z step 2–3 | 300 | 80% (quadrant east admissibility may need a small transfer) |
| G2: FI + step 2 induction | 400 | 80% |
| G2: CL / CL-seed | 600–1000 | 60% (bead-frame identification of external sides is new) |
| Lemma 4.4/4.10 assembly | 150 | 90% |
| total | about 3300–4800 | G1+Z+LB ≈ 1600–2200 (one worker); G2 ≈ 1000–1600 (one worker, Fable candidate if Sonnet stalls) |

Packets: (1) N1 → (2) N2 → (3) Core/G1/Z/LB (these three are one Sonnet or Fable chain; N1 and N2 are independent of each other and can be parallel) ; (4) G2 independent of N1/N2 except `barrier_hat_eq` (only for rewriting the barrier; can start with `hB` as hypothesis).

Statements I am not certain are true as written (all passed the oracle, but each has a caveat):
* N1 with `m < 0` has not been used by clients (only `m = 0, n`); the oracle covered `m ∈ {0, 3, -2}`.
* Core assumes `HasOut ẑ a.1`; for vertices without out-edges (sinks) it is vacuous, which is why the hypothesis is present. Hypothesis `hout` of the path lemmas is the quadrant property from `StructureG0`; it needs the `ae_hat_hasOut` transfer.
* `ae_lb_z` quantifies over every `n` with `tauK ζ₀ (-1) = some n` (unique), matching `cmpCtx_ae`.
* The `CmpCtx.hmin` field is essential (see the control below).

## 5. Oracle evidence (scripts were in `.lake/probes/bdict/`, deleted; built on `tools/ref/{kmsw,walksim,quadrant,locallimit}.py` and `tools/ref/oracles/geo_oracle.py`)

All checks use the exact Lean selector definitions (`isLeftOut`: present-fwd and (dart in outer cycle, or leftNb = d, or leftNb not present-fwd); `isRightOut` with `phi(d^1)` and `d^1 ∈ outerCycle`).
Only vertices stable between two window lengths (100 vs 170 steps, or the full window) are compared.

* **Core (ẑ vs ζ₀ selectors), laws A, C, F, 3 seeds each, 40 walks, shifts n = 0 and every n with hat-set = reachable set and `hmin` (n = τ_k).**
  Valid shifts: 18 with n = 0 and 366 with n > 0 (law C sample). **62,966 selector comparisons, 0 failures, 0 undefined, 0 definedness mismatches**, in the categories
  root (2,819), root on ∂M_{0,∞} , left boundary, right boundary, both, on ∂M_{0,∞}, interior (24,742). Out-degrees equal at every checked vertex.
  Negative control: dropping the `hmin` condition makes the root fail (33 + 36 root vertices, out-degree and right selector, in 20 walks).
* **N1 (half-plane vs plane selectors)**: plane windows [-T, T], T = 70, laws A, C, F, 3 seeds, 60 walks, shifts m ∈ {0, 3, -2}: about **68,190 comparisons, 0 failures** (left: 26,881 interior + 8,918 on ∂M_{m,∞};
  right: 26,881 + 5,511). 3,431 right-selector vertices on ∂M_{m,∞} were correctly excluded by the hypothesis `m ≤ t` (plane rightmost out-edge of past time); the left selector never needed exclusion.
* **G2 (no leak)**: random directed path P from a to a vertex t of the barrier path B (both in M̂), both orientations (barrier = rightmost / leftmost path), regions computed by dual closure in the window of ζ₀ and in the window of ẑ;
  equality `Region_ζ₀ = ι Region_ẑ` (so in particular no leak). **158,753 regions, 30,633 strictly larger than P ∪ B, 0 failures**; regions touching non-final vertices were skipped (none occurred for the correct side;
  wrong-side control produced 3,364 such leaking regions, so the check can detect leaks).

## 6. Full probed text of the abbreviated statements

`ẑ := Zhat (shiftSeq ξ (n:ℤ))`, `ζ' := shiftSeq ξ (n:ℤ)`:

```lean
theorem leftOut_hat_prime (hc : CmpCtx ξ n) {i : ℕ} {σ : Bool}
    (hr : HatReach ξ n (usedEnd ξ n i σ)) (ht : HasOut (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ)) :
    ∃ j, leftOutHalf (Zhat (shiftSeq ξ (n : ℤ))) (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ) =
        some (lamId (Zhat (shiftSeq ξ (n : ℤ))) j) ∧
      leftOutHalf (shiftSeq ξ (n : ℤ)) (endId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) i) σ) =
        some (lamId (shiftSeq ξ (n : ℤ)) (jdict (shiftSeq ξ (n : ℤ)) j))
theorem existsUnique_qmost_half (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
      ∀ a : UsedHP (Zhat (shiftSeq ξ (n : ℤ))), HatReach ξ n a →
        ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) (hatToHalf0 ξ n a).1 p
```
(`n = 0` is not a `tauK` value; use `cmpCtx_zero_ae`/`ae_qmost_hat_zero` with the same proof.) All other statements are written in full in section 2.
