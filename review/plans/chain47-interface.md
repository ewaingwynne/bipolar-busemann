# Interface for the chain to `lemma_4_7`: packets B8a, B8b, C3b, B9a, B9b, and the S17.1 constant for B10a

Status: design only. Every Lean block below is the verbatim text of one probe (`.lake/probes/chain47/Interface.lean`, deleted afterwards) importing
`CompareAe`, `CompareMain`, `CommonCut`, `Thm16Main`, `Indep41Main`, `RecoverFinal`, `BdLeakAe`, `ContainTau`, the sealed `prop_3_7`, `lemma_3_6`,
the frozen `sliceG/thetaX/qGeodY/qSideMap/leftLen/rightLen`, and DLQG1 `CutIndependence`. **Result: 0 errors, 47 `sorry` warnings** (one per stated item).
Two downstream `example`s at the end of section 6 (the cut-independence assembly of `iIndepFun` and the stationarity of `G_k`, `k >= 1`) typecheck with no
`sorry` of their own, so the statements compose. No name in the probe clashes with an existing declaration (checked by grep). Names live in
`BipolarBusemann.Interface` in the probe; real files use `BipolarBusemann.Internal.Section4` (new files `Coal*`, `Slice*`, `Side*`, `Lemma45*`).
Probe preamble (opens): `open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory`.
Notation: `ζ₀ = shiftSeq ξ 0`, `ẑ = Zhat (shiftSeq ξ n)`, `ι = hatEdgeId ξ n`. Line counts are +-40%.

## 0. Findings that change the design

1. **`slices_determined` of `prop41-design.md` §3.8 is too weak and is replaced.** There `ΦL ΦR` depend on `k`, so `G_k` (`k >= 1`) = `ΦR^{(k-1)}(M̊^R_{x_{k-1}})` and
   `G_1` = `ΦR^{(0)}(M̊^R_{x_0}))` use different functions, and `IdentDistrib` does not follow. The probed form below is **uniform**: `ΦL d`, `ΦR d`
   (`d : ℕ`) do not depend on `m`, `G_{m-d} = ΦL d (M̊^L_{x_m})`, `G_{m+1+d} = ΦR d (M̊^R_{x_m})`. It gives both the cut independence (`d = m - j`) and the
   stationarity (`d = 0`, `m = k-1` resp. `m = k`); both consumers typecheck (§5).
2. **B8a needs more from C3a than `∃!` for `x_k`.** (i) `∃!` at every vertex `y` with `HatVtx ξ n y` (the suffix of `P_{x_k}` starts at such a `y`);
   `existsUnique_half_of_hat` already takes any `a : UsedHP` with `HatReach`, so this is `ae_existsUnique_reach` (a.s. over `tauK` and all `y`), no extra planar content.
   (ii) the **transfer lemmas** `isQMost_hat_to_half_of_barrier`, `isQMost_half_to_hat_of_noLeak` for arbitrary `a`, i.e. `barrier_hat_eq` and `noLeak_hat_of_barrier`
   (`BdLeakAe.ae_noLeak_hat_tau_of_barrier` has the form needed), because the suffix property is proved in the quadrant (finding 3) and moved back.
3. **The suffix property is a quadrant statement** (`qmost_suffix_quad`, hypothesis `BeadGood ẑ`, ae by `BdLeakAe.ae_beadGood_hat_tau`) plus transfer. Coalescence is NOT a
   single-quadrant statement (`x_k`, `x_k'` live in different quadrants `M̂_{τ_k}`, `M̂_{τ_k'}`); it uses the common cut vertices of `M_{0,∞}` (`CommonCut.common_cuts`,
   `FinSep`) and uniqueness at the merge vertex (`ae_qgeod_merge`).
4. **Lemma 4.8 holds for every Busemann function `U`** (`BusemannAlong` with `K = univ`), not only for `busLim`: take the admissible `w_j = head P^q_{x_0}(j)` and read
   `IsBusemann` directly; `ae_busemann_const` is not needed. This is the form `thm_1_7_i/ii` consume (`X` is given with `hB`).
5. **S17.1 is verified, and a stronger form holds** (§6): for the slice class `c = G_k`, `leftLen c = θ_k^-` and `rightLen c = θ_k + [k >= 1]`
   (5772 of 5772 oracle instances), hence `X(k) - X(k-1) = rightLen c - leftLen c - [k >= 1]`. The constant in the design was right.
6. **Measurability of `Φ` is not by ball events.** A radius lemma fails (whether a vertex is a cut vertex of the infinite map is not seen at finite radius). Route: rigidity on a
   measurable full-measure set + the abstract lemma `exists_measurable_factor_ae` (analytic image, Lusin separation `AnalyticSet.measurablySeparable`, `Option LocalMap` standard Borel).
   The alternative used by the sealed `Prop37Main.prop_3_7_of_identification` (`indepFun_of_ae_preimage`: preimages of measurable sets are a.e. preimages of measurable sets of the
   side) is weaker and also enough for the independence, but not for stationarity.
7. **`sliceMap` class existence for `k <= 0` has missing edges.** `CutGlue/Restrict.exists_restriction` assumes `∀ d, ¬ M.missing d`. The slices `G_k`, `k <= 0`, contain the
   missing lower-left edges, so that lemma has to be generalised (the restriction keeps flags, as `IsRestriction` already says).
8. **Sizes.** The design had B8a 1.5k, B8b 1.3k, C3b 1.8k, B9a 1.8k, B9b 1.5k (7.9k). The estimates below sum to about 9.5k to 12.7k (B9b is only 250; C3b and B9a grow).

## 1. What each consumer needs from C3a

C3a final theorem (assumed, form of the brief): `ae_existsUnique_xk`; the y analogue `ae_existsUnique_yk`; and, new, `ae_existsUnique_reach`:

```lean
theorem ae_existsUnique_reach (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∀ y : ℕ, HatVtx ξ n y →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) y p := by sorry
theorem ae_existsUnique_xk (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (x : ℕ), xk (shiftSeq ξ 0) k = some x →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) x p := by sorry
theorem ae_existsUnique_yk (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℕ) (y : ℕ), yVtx (shiftSeq ξ 0) k = some y →
      ∃! p : ℕ → ℕ, IsQMostGeodesic left X (shiftSeq ξ 0) y p := by sorry
```

`ae_existsUnique_xk` follows from `ae_existsUnique_reach` and `hatVtx_xk`; `ae_existsUnique_yk` from `hatVtx_yVtx` at `n = 0` with `cmpCtx_zero_ae`.

| consumer | needs `∃!` for `x_k` in `M_{0,∞}` | needs more | can be done in `ẑ` and transferred |
|---|---|---|---|
| `qmost_suffix_quad` / `ae_qmost_suffix_half` | no | `∃!` at HatVtx (reach form) + `barrier_hat_eq` + `noLeak_hat` | suffix property: prove in `ẑ` (`BeadGood`), transfer by `isQMost_hat_to_half_of_barrier` and `isQMost_half_to_hat_of_noLeak` |
| `ae_qgeod_merge`, `ae_qgeod_coalesce` | uses uniqueness at the merge vertex (reach form, any `n` that sees it) | `common_cuts`, `FinSep` | merge: no (two quadrants); the cut vertices are in `M_{0,∞}` |
| `ae_qGeod_isSome`, `ae_thetaX_isSome`, `ae_thetaX_spec` | yes (exactly `ae_existsUnique_xk` + `lemma_4_3_exists`) | none | no |
| `ae_lemma48_x/y`, `admissible_of_coalesce` | no (consumes `ae_thetaX_spec`) | none | no (the Busemann function lives in `M_{0,∞}`) |
| `ae_slice_region_finite`, `ae_sliceG_isSome` | yes (`qGeod` isSome) | for `k >= 1` the whole slice lies in `M̂_{τ_{k-1}}`: do finiteness and the class in the quadrant (`FinGeodBead*`, `BeadStageLink`) and transfer (`hatEdgeId`); for `k <= 0` the slice meets `M_{0,τ}`, no quadrant | partly |
| `slice_eq_of_side_eq_*`, `slices_determined` | yes, inside `SliceGood` | q-most geodesics computed inside the side = those of `M_{0,∞}` | no |
| `ae_qSide_right_eq_hat` (`k >= 0`) | yes: `P_{x_k} = ι ∘ P̂` is the transfer of the quadrant geodesic (`existsUnique_half_of_hat`) | `SideEdgesHalf` comparison, `BR2` for sub-edge-sets | **mostly in `ẑ`**: sealed `lemma_3_6`, `prop_3_7` on `μ = law (Zhat ∘ shiftSeq · τ_k)` (`law_hat_tau_isQuadrantLaw`) |
| `skeleton_indep`, `lemma45` | via `qSideMap` isSome (`prop_3_7` for `ẑ`) | `prop41_indep`/`prop_4_1` at `n = 0` for `lawN`, strong Markov | **yes**: everything in `ẑ` and `ζ'`; the only `M_{0,∞}` input is the glue functions `Γ` |
| `lemma_4_7_provider` | no | `lemma45`, `slices_determined`, `ae_sliceG_isSome` | assembly only |

## 2. B8a (about 1900 to 2600 lines; two files `CoalHelp.lean`, `CoalMain.lean`)

Outputs (deterministic helpers, used by B8b):

```lean
theorem isInfGeodesic_shift {X : XDPKind} {ζ : ℕ → Step} {x y : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (i : ℕ) (hy : edgeEnd ζ (p i) false = some y) :
    IsInfGeodesic X ζ y (fun t => p (i + t)) := by sorry
theorem isInfGeodesic_injective {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) : Function.Injective p := by sorry
theorem isInfGeodesic_head_injective {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) {i j v : ℕ} (hi : edgeEnd ζ (p i) true = some v)
    (hj : edgeEnd ζ (p j) true = some v) : i = j := by sorry
theorem reach_of_isInfGeodesic {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ x p) (i : ℕ) {v : ℕ} (hv : edgeEnd ζ (p i) true = some v) :
    Nonempty (Quiver.Path (hpOf ζ x) (hpOf ζ v)) := by sorry
theorem qGeodFrom_eq_some {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (h : IsQMostGeodesic left X ζ x p) (hu : ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) :
    qGeodFrom left X ζ x = some p := by sorry
theorem qGeodFrom_spec {left : Bool} {X : XDPKind} {ζ : ℕ → Step} {x : ℕ} {p : ℕ → ℕ}
    (h : qGeodFrom left X ζ x = some p) :
    IsQMostGeodesic left X ζ x p ∧ ∀ p', IsQMostGeodesic left X ζ x p' → p' = p := by sorry
theorem coalescence_isSome_of_injective {p q : ℕ → ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    (h : ∃ a b : ℕ, ∀ t, p (t + a) = q (t + b)) : ∃ θ : ℕ × ℕ, coalescence? p q = some θ := by sorry
theorem coalescence_spec {p q : ℕ → ℕ} {θ : ℕ × ℕ} (h : coalescence? p q = some θ) :
    (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by sorry
theorem hatVtx_of_path {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {x y : ℕ} (hx : HatVtx ξ n x)
    (r : Quiver.Path (hpOf (shiftSeq ξ 0) x) (hpOf (shiftSeq ξ 0) y)) : HatVtx ξ n y := by sorry
/-- (quadrant, planar; bead frames of `Quadrant/InfGeod*`) -/
theorem qmost_suffix_quad {ζ : ℕ → Step} (hg : BeadGood ζ) (left : Bool) (X : XDPKind) {x y : ℕ} {p : ℕ → ℕ}
    (hp : IsQMostGeodesic left X ζ x p) (i : ℕ) (hy : edgeEnd ζ (p i) false = some y) :
    IsQMostGeodesic left X ζ y (fun t => p (i + t)) := by sorry
```

Outputs (almost sure, consumed by B8b, B9b and later B11/T6bF):

```lean
theorem ae_qmost_suffix_half (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → ∀ (x : ℕ) (p : ℕ → ℕ),
      HatVtx ξ n x → IsQMostGeodesic left X (shiftSeq ξ 0) x p → ∀ (i y : ℕ),
        edgeEnd (shiftSeq ξ 0) (p i) false = some y →
          IsQMostGeodesic left X (shiftSeq ξ 0) y (fun t => p (i + t)) := by sorry
theorem ae_qgeod_merge (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' : ℤ) (x x' : ℕ) (p p' : ℕ → ℕ),
      xk (shiftSeq ξ 0) k = some x → xk (shiftSeq ξ 0) k' = some x' →
      IsQMostGeodesic left X (shiftSeq ξ 0) x p → IsQMostGeodesic left X (shiftSeq ξ 0) x' p' →
      ∀ (i j v : ℕ), edgeEnd (shiftSeq ξ 0) (p i) false = some v →
        edgeEnd (shiftSeq ξ 0) (p' j) false = some v → ∀ t, p (i + t) = p' (j + t) := by sorry
theorem ae_infGeodesic_visits_cut (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ K : ℕ, ∃ v : ℕ → HalfPlane (shiftSeq ξ 0), Function.Injective v ∧
      ∀ (l : ℤ) (x : ℕ), -(K : ℤ) ≤ l → l ≤ K → xk (shiftSeq ξ 0) l = some x →
        ∀ p : ℕ → ℕ, IsInfGeodesic X (shiftSeq ξ 0) x p →
          ∀ m : ℕ, ∃ i : ℕ, edgeEnd (shiftSeq ξ 0) (p i) true = some (hpNat (v m)) := by sorry
theorem ae_qgeod_coalesce (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' : ℤ) (x x' : ℕ) (p p' : ℕ → ℕ),
      xk (shiftSeq ξ 0) k = some x → xk (shiftSeq ξ 0) k' = some x' →
      IsQMostGeodesic left X (shiftSeq ξ 0) x p → IsQMostGeodesic left X (shiftSeq ξ 0) x' p' →
      ∃ a b : ℕ, ∀ t, p (t + a) = p' (t + b) := by sorry
theorem ae_qGeod_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (qGeod left X (shiftSeq ξ 0) k).isSome := by sorry
theorem ae_thetaX_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (thetaX left X (shiftSeq ξ 0) k).isSome := by sorry
theorem ae_thetaX_spec (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ), ∃ (x x' : ℕ) (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      xk (shiftSeq ξ 0) (k - 1) = some x ∧ xk (shiftSeq ξ 0) k = some x' ∧
      IsQMostGeodesic left X (shiftSeq ξ 0) x p ∧ IsQMostGeodesic left X (shiftSeq ξ 0) x' q ∧
      thetaX left X (shiftSeq ξ 0) k = some θ ∧ (∀ t, p (t + θ.1) = q (t + θ.2)) ∧
      ∀ θ' : ℕ × ℕ, (∀ t, p (t + θ'.1) = q (t + θ'.2)) → θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by sorry
theorem ae_qgeodY_coalesce (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k k' y y' : ℕ) (p p' : ℕ → ℕ),
      yVtx (shiftSeq ξ 0) k = some y → yVtx (shiftSeq ξ 0) k' = some y' →
      IsQMostGeodesic left X (shiftSeq ξ 0) y p → IsQMostGeodesic left X (shiftSeq ξ 0) y' p' →
      ∃ a b : ℕ, ∀ t, p (t + a) = p' (t + b) := by sorry
theorem ae_qGeodY_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, (qGeodY left X (shiftSeq ξ 0) k).isSome := by sorry
theorem ae_thetaY_spec (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, 1 ≤ k → ∃ (p q : ℕ → ℕ) (θ : ℕ × ℕ),
      qGeodY left X (shiftSeq ξ 0) (k - 1) = some p ∧ qGeodY left X (shiftSeq ξ 0) k = some q ∧
      coalescence? p q = some θ := by sorry
```

Committed dependencies: `CompareStart:hatVtx_step, hatVtx_xk, hatVtx_yVtx, hatVtx_root`; `CompareMain:existsUnique_half_of_hat, isQMost_hat_to_half_of_barrier,
isQMost_half_to_hat_of_noLeak, barrier_active`; `BdLeakAe:ae_beadGood_hat_tau, ae_noLeak_hat_tau_of_barrier`; `CompareBase:cmpCtx_ae`; `CommonCut:common_cuts`;
`CommonCutSep:FinSep, AvoidSet, eventually_visits_of_finite_avoid`; `CommonCutBead:path_visits_hatCut, hatCutVtx`; `ContainTau:ae_tauK_isSome`;
`Lemma43*:lemma_4_3_exists`; `Quadrant/InfGeod*` (frames, `BarrierLink`, `exists_unique_qmost_of_barrierLink`); `Quadrant/FinGeodPaths:dartGeodesic_split`.

New sub-lemmas and estimates:

| item | lines | route |
|---|---|---|
| `isInfGeodesic_shift/injective/head_injective`, `reach_of_isInfGeodesic`, `qGeodFrom_eq_some/spec`, `coalescence_*` | 350 | unfold; injectivity: `a = b` gives `dist(u_a, v_b) = 1`, but `b - a + 1 >= 2` if `a < b` and the edge repeats; `coalescence_isSome_of_injective`: valid pairs form `{(a0+s, b0+s)}` (S44.3), so the componentwise minimum exists |
| `hatVtx_of_path` | 60 | induction on the `Quiver.Path`, `hatVtx_step` per edge |
| **`qmost_suffix_quad`** | 700 to 1100 | **riskiest of B8a.** Route 1 (preferred): in a bead frame of `ẑ` (`InfGeodFrame.exists_frame`, `InfGeodBetween.between_iff`) `P` restricted to the bead is the leftmost geodesic of the finite bead map, and the finite statement "a suffix of the q-most geodesic is the q-most geodesic from its start" is a finite-map lemma next to `FinGeodPaths.dartGeodesic_split`; pass to the limit with `exists_infGeodesicHP_prefix`. Route 2: `p[:i] ++ P_y` is a geodesic from `x` (additivity through a cut vertex, `QBusCut`, `Prop37XdpAdd`), so `P_y` lies right of `p`; the suffix of `p` is a geodesic from `y` so lies right of `P_y`; antisymmetry (needs the same Jordan input as the C3a no-leak lemma) |
| `ae_qmost_suffix_half` | 250 | `p = ι ∘ q` by `existsUnique_half_of_hat`, suffix in `ẑ`, move back |
| `ae_qgeod_merge` | 150 | `v` is `HatVtx` for the `n` of `k` and of `k'` (`hatVtx_of_path`); both suffixes are q-most from `v`; uniqueness at `v` (reach form) |
| `ae_infGeodesic_visits_cut` | 150 | `common_cuts` gives `FinSep (x_l) (v m)`; the vertices of an infinite geodesic are pairwise distinct (`isInfGeodesic_head_injective`), the avoid-set is finite, so some vertex of `p` is outside it and `p` passes `v m` (`eventually_visits_of_finite_avoid`) |
| `ae_qgeod_coalesce`, `ae_qGeod_isSome`, `ae_thetaX_*` | 250 | cut vertex `v 0` from `K = max |k| |k'|`, `ae_qgeod_merge` at `(i+1, j+1)`; `qGeodFrom_eq_some` from `ae_existsUnique_xk` |
| y part (`ae_qgeodY_coalesce`, `ae_qGeodY_isSome`, `ae_thetaY_spec`) | 300 | all `y_k` are `HatVtx ξ 0`; cut vertices `hatCutVtx ξ 0 j` (`path_visits_hatCut`), the same merge with `n = 0`. Not needed by `lemma_4_7`; needed by B11 and T6bF, can be deferred |

## 3. B8b (about 2400 to 3200 lines; `Lemma48.lean`, `SliceRegion.lean`, `SliceClass.lean`)

Statements (deterministic part first, then the almost sure outputs):

```lean
theorem fin_diff_of_coalesce {X : XDPKind} {ζ : ℕ → Step} {xa xb : ℕ} {p q : ℕ → ℕ}
    (hp : IsInfGeodesic X ζ xa p) (hq : IsInfGeodesic X ζ xb q) {θ : ℕ × ℕ}
    (hθ : ∀ t, p (t + θ.1) = q (t + θ.2)) {j w : ℕ} (hw : edgeEnd ζ (p (θ.1 + j)) true = some w) :
    ∃ m n : ℕ, XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ xb) (hpOf ζ w) = some m ∧
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ xa) (hpOf ζ w) = some n ∧
      (m : ℤ) - n = (θ.2 : ℤ) - θ.1 := by sorry
theorem admissible_of_coalesce {X : XDPKind} {ζ : ℕ → Step} {x0 : ℕ} {p0 : ℕ → ℕ} {K : Set ℤ}
    {u : ℤ → HalfPlane ζ} (hp0 : IsInfGeodesic X ζ x0 p0)
    (hq : ∀ k ∈ K, ∃ (q : ℕ → ℕ) (a b : ℕ), IsInfGeodesic X ζ (hpNat (u k)) q ∧ ∀ t, p0 (t + a) = q (t + b)) :
    Admissible K u (fun j : ℕ+ => hpOf ζ ((edgeEnd ζ (p0 (j : ℕ)) true).getD 0)) := by sorry
theorem ae_lemma48_x (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, ∃ θ : ℕ × ℕ, thetaX left X (shiftSeq ξ 0) k = some θ ∧
        U k - U (k - 1) = (θ.2 : ℤ) - θ.1 := by sorry
theorem ae_lemma48_y (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ Y : ℕ → ℤ,
      BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y k.1.toNat) →
      ∀ k : ℕ, 1 ≤ k → ∃ (p q : ℕ → ℕ) (θ : ℕ × ℕ),
        qGeodY left X (shiftSeq ξ 0) (k - 1) = some p ∧ qGeodY left X (shiftSeq ξ 0) k = some q ∧
        coalescence? p q = some θ ∧ Y k - Y (k - 1) = (θ.2 : ℤ) - θ.1 := by sorry
theorem ae_slice_region_finite (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (p q : ℕ → ℕ),
      qGeod left X (shiftSeq ξ 0) (k - 1) = some p → qGeod left X (shiftSeq ξ 0) k = some q →
      (RightFacesHalf (shiftSeq ξ 0) (Set.range p) ∩ LeftFacesHalf (shiftSeq ξ 0) (Set.range q)).Finite := by sorry
theorem ae_sliceG_isSome (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left X (shiftSeq ξ 0) k).isSome := by sorry
```

Dependencies: B8a; `Thm16Core/Thm16Main:ae_thm16` (existence of the Busemann function, for `K = univ` along `xk`); `Quadrant/StructureCutXdp` (additivity);
`Prop37Side*:sideMapZ`, `Prop37SideKSub:ksubDM_comp`, `BeadStageLink`, `FinGeodBeadKSub` (the pattern for finite stage restrictions `MapWM.ofRel`).

| item | lines | route |
|---|---|---|
| `fin_diff_of_coalesce` | 150 | the head `w` of `p(θ.1 + j)` is also the head of `q(θ.2 + j)`; `IsInfGeodesic` at `(0, θ.1 + j)` and `(0, θ.2 + j)` gives distances `θ.1 + j + 1` and `θ.2 + j + 1`; `qb_fin_eq_some_iff` converts `dist` to `fin?` |
| `admissible_of_coalesce` | 150 | injectivity of `w_j` from `isInfGeodesic_head_injective`; reachability from `reach_of_isInfGeodesic` and the common tail |
| `ae_lemma48_x` | 250 | `BusemannAlong` gives `u` and `IsBusemann`; apply it to `w` of `admissible_of_coalesce` built from `P_{x_0}`; for large `j`, `head P_{x_0}(j)` lies on the common tail of `P_{x_{k-1}}`, `P_{x_k}`; subtract the two instances of `IsBusemann` (`U 0 = 0`); `fin?` is a function |
| `ae_lemma48_y` | 300 | the same along `yVtx`, `K = Ici 0`, `w` from `P_{y_0}` |
| `ae_slice_region_finite` | 500 to 800 | **Jordan-type.** `RightFacesHalf p ∩ LeftFacesHalf q` is finite when `p`, `q` merge. `k >= 1`: inside one finite bead of `M̂_{τ_{k-1}}` (bead frames, `FinGeodBead*`). `k <= 0`: the region lies between two merging paths; use `Prop37SideDet` (`DsetZ`, finite pieces `M̂^side_s`) for the part in the quadrants and the finite `M_{0,τ}` for the rest |
| `ae_sliceG_isSome` | 800 to 1100 | finite edge set `D ⊆ stage k` for large `k`; the restricted rotation is the induced cyclic order on old darts (new darts never reorder old ones: `SameStart` pattern of `geom-hreg-interface.md`), constant for large `k`; planarity and acyclicity of the restriction: sub-map of a planar map, connected; uniqueness of the class: `∃!` in `MapWM.ofRel`. **Generalise `CutGlue/Restrict.exists_restriction` to maps with missing edges** (finding 7) |

## 4. C3b (about 2200 to 3100 lines; `SliceRigid.lean`, `SliceFactor.lean`, `SliceMeas.lean`)

```lean
def SliceGood (left : Bool) (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  (∀ k : ℤ, ∃ x p, xk ζ k = some x ∧ IsQMostGeodesic left X ζ x p ∧
      ∀ p', IsQMostGeodesic left X ζ x p' → p' = p) ∧
    (∀ k : ℤ, (thetaX left X ζ k).isSome) ∧ (∀ k : ℤ, (sliceG left X ζ k).isSome) ∧
    (∀ k : ℤ, (qSideMap left X true ζ k).isSome ∧ (qSideMap left X false ζ k).isSome)
theorem ae_sliceGood (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, SliceGood left X (shiftSeq ξ 0) := by sorry
theorem slice_eq_of_side_eq_right {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step}
    (h : SliceGood left X ζ) (h' : SliceGood left X ζ') {m m' : ℤ}
    (hs : qSideMap left X false ζ m = qSideMap left X false ζ' m') (d : ℕ) :
    sliceG left X ζ (m + 1 + d) = sliceG left X ζ' (m' + 1 + d) := by sorry
theorem slice_eq_of_side_eq_left {left : Bool} {X : XDPKind} {ζ ζ' : ℕ → Step}
    (h : SliceGood left X ζ) (h' : SliceGood left X ζ') {m m' : ℤ}
    (hs : qSideMap left X true ζ m = qSideMap left X true ζ' m') (d : ℕ) :
    sliceG left X ζ (m - d) = sliceG left X ζ' (m' - d) := by sorry
/-- abstract factorisation (analytic sets + Lusin separation, `AnalyticSet.measurablySeparable`):
rigidity on a full-measure measurable set gives a Borel factor. -/
theorem exists_measurable_factor_ae {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : Ω → α} {G : Ω → β} (hq : Measurable q) (hG : Measurable G)
    (T : Set Ω) (hT : MeasurableSet T) (hT0 : μ Tᶜ = 0)
    (hrig : ∀ ω ∈ T, ∀ ω' ∈ T, q ω = q ω' → G ω = G ω') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ ω ∈ T, G ω = Φ (q ω) := by sorry
theorem slices_determined (W : Weights) (X : XDPKind) (left : Bool) :
    ∃ ΦL ΦR : ℕ → Option LocalMap → Option MapWM, (∀ d, Measurable (ΦL d)) ∧ (∀ d, Measurable (ΦR d)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ,
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m - d) = ΦL d (qSideMap left X true (shiftSeq ξ 0) m)) ∧
        (∀ d : ℕ, sliceG left X (shiftSeq ξ 0) (m + 1 + d) = ΦR d (qSideMap left X false (shiftSeq ξ 0) m)) := by
  sorry
```

The deterministic content is `slice_eq_of_side_eq_right/left`: two good sequences with the same side class have the same slices. Proof plan:

1. From `qSideMap … = qSideMap …` (equality in `LocalMap`, i.e. of all balls) build an isomorphism of the infinite side maps as rooted maps with flags (`PartIso`/window machinery of
   `LL-T4a/c`, `PlaneRot*`, `BR2Q*`: compatible families of ball isomorphisms; local finiteness gives the compactness step). It respects the external face, the flags (so the
   boundary `x_j`, `j > m`, i.e. the right boundary vertices with an outgoing edge, correspond) and `IsActiveEdge`.
2. In a side, distances to infinity and the q-most geodesics from the boundary vertices `x_j`, `j > m`, equal those of `M_{0,∞}` (a detour through the other side cannot be shorter/longer
   than the geodesic piece it replaces; non-crossing of q-most geodesics from the suffix property and coalescence). Hence `IsQMostGeodesic` is transported by the isomorphism.
3. `sliceMap` is defined from the finite data (`qGeod`, `coalescence?`, `RightFacesHalf ∩ LeftFacesHalf`) through stage restrictions, so it is invariant: `sliceMap_congr_iso`.
4. Measurable factor: apply `exists_measurable_factor_ae` on `Ω = (ℤ → Step) × ℤ` with the measure `W.lawZ ⊗ (summable weights on ℤ)`, `q (ξ, m) = qSideMap … m`,
   `G (ξ, m) = sliceG … (m + 1 + d)` (resp. `m - d`). Needs `(ξ, m) ↦ qSideMap …` and `↦ sliceG …` measurable up to a null set (`SliceMeas.lean`, EC pattern of `LocalLimit/MeasBall`:
   `measurable_ballOfSub` needs `∀ e, MeasurableSet {ζ | e ∈ D ζ}`; for `D = SideEdgesHalf …` this is the content of `Prop37Side*` identification `hid`; for `sliceG` the data `qGeod`, `coalescence?`
   are limits of measurable `evLim`s). `Option LocalMap` standard Borel: `LocalMap` is a closed subset of `ℕ → BallClass` with countable discrete factors (to be shown if not present, 100 lines).
   Fallback for the independence only: `indepFun_of_ae_preimage` (as in `prop_3_7_of_identification`), which avoids the Borel factor but gives no stationarity.

`SliceGood` is satisfiable: `ae_sliceGood` (the `qSideMap` isSome conjunct is `prop_3_7` for `μ = law ẑ` transferred by `ae_qSide_right_eq_hat`/`qSide_functions`; the others are B8a/B8b outputs).

## 5. B9a (about 2700 to 3200 lines; `Lemma45Skel.lean`, `Lemma45Side.lean`, `Lemma45Glue.lean`, `Lemma45Main.lean`)

```lean
noncomputable def pastOf (ξ : ℤ → Step) (k : ℤ) : List Step :=
  (List.range ((tauK (shiftSeq ξ 0) k).getD 0)).map (shiftSeq ξ 0)
theorem indep_past_future_tau (W : Weights) (k : ℤ) :
    Indep (MeasurableSpace.comap (fun ξ => pastOf ξ k) ⊤)
      (MeasurableSpace.comap (fun ξ => shiftSeq ξ (tauZ ξ k)) inferInstance) W.lawZ := by sorry
theorem ae_qSide_right_eq_hat (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k n : ℕ), tauK (shiftSeq ξ 0) (k : ℤ) = some n →
      qSideMap left X false (shiftSeq ξ 0) (k : ℤ) = qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0 := by
  sorry
theorem qSide_functions (W : Weights) (X : XDPKind) (left : Bool) :
    ∃ (Γ₁ : List Step → Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₂ : Option LocalMap → Option LocalMap → Option LocalMap)
      (Γ₃ : List Step → Option LocalMap → Option LocalMap),
      (∀ l, Measurable fun a : Option LocalMap × Option LocalMap => Γ₁ l a.1 a.2) ∧
      Measurable (fun a : Option LocalMap × Option LocalMap => Γ₂ a.1 a.2) ∧ (∀ l, Measurable (Γ₃ l)) ∧
      ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n →
        (0 ≤ k → qSideMap left X true (shiftSeq ξ 0) k =
          Γ₁ (pastOf ξ k) (qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0) (hatMap' (shiftSeq ξ (n : ℤ)))) ∧
        (k ≤ 0 → qSideMap left X true (shiftSeq ξ 0) k =
          Γ₂ (hatMap' (shiftSeq ξ (n : ℤ))) (qSideMap left X true (Zhat (shiftSeq ξ (n : ℤ))) 0)) ∧
        (k ≤ 0 → qSideMap left X false (shiftSeq ξ 0) k =
          Γ₃ (pastOf ξ k) (qSideMap left X false (Zhat (shiftSeq ξ (n : ℤ))) 0)) := by sorry
theorem skeleton_indep (W : Weights) (X : XDPKind) (left : Bool) (k : ℤ) :
    iIndep ![MeasurableSpace.comap (fun ξ => pastOf ξ k) ⊤,
      MeasurableSpace.comap (fun ξ => qSideMap left X true (Zhat (shiftSeq ξ (tauZ ξ k))) 0) inferInstance,
      MeasurableSpace.comap (fun ξ => qSideMap left X false (Zhat (shiftSeq ξ (tauZ ξ k))) 0) inferInstance,
      MeasurableSpace.comap (fun ξ => hatMap' (shiftSeq ξ (tauZ ξ k))) inferInstance] W.lawZ := by sorry
theorem lemma45 (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ) := by sorry
```

Dependencies (all committed or sealed): `ContainTau:map_shiftSeq_tau, law_hat_tau, ae_shiftSeq_tauZ, tauZ`; `ContainStop:map_shiftN_tau`; `StrongMarkov:strongMarkov_inter`;
sealed `prop_3_7` (sides of the quadrant, via `law_hat_tau_isQuadrantLaw`), sealed `prop_4_1` / `Indep41Main:prop41_indep` (`hatMap ⟂ hatMap'` for `lawN`);
`RecoverFinal:ae_phiHalf_hatMap` (W1: `Φ̂ (hatMap ζ) = ẑ`, so the quadrant sides are functions of `hatMap ζ'`); `Prop41Law*`, `Lemma413BR2` (`hatMap = ballOfHalf ∘ Zhat`).

| item | lines | route |
|---|---|---|
| `indep_past_future_tau` | 250 | strong Markov for the coordinate stopping time `tauStop k` (`strongMarkov_inter` with `A` determined below `τ`); `⊤` on `List Step` (countable) |
| `skeleton_indep` | 300 | under `lawN` for `ζ' = shiftSeq ξ τ_k`: `B = qSide false ẑ` and `A = qSide true ẑ` are independent (`prop_3_7` at `law ẑ`); `(A, B)` is a function of `hatMap ζ'` (W1, in the `indepFun_of_ae_preimage` form); `hatMap' ⟂ hatMap` (`prop41_indep`); so `A, B, C` are mutually independent; past `⟂ ζ'`; `iIndep` of four σ-algebras from pairwise steps |
| `ae_qSide_right_eq_hat` | 900 | `k >= 0`: `qGeod ζ₀ k = ι ∘ P̂`; `SideEdgesHalf ζ₀ (range (ι ∘ q)) false = ι '' SideEdgesHalf ẑ (range q) false` (everything right of `P` is right of `β_{τ_k}`, i.e. in `M̂`: `HLink*`, `HatMeasFace`); class equality `ballOfSub ζ₀ (ι '' D̂) ∅ (ι e0) = ballOfSub ẑ D̂ ∅ e0`: the generalisation of `Lemma413BR2` from `D̂ = univ` to closed edge sets (`BR2QRestr`, `BR2QTransfer`) |
| `qSide_functions` | 1000 to 1500 | the glue functions: `Γ₁` (`k >= 0`, left side from the past block, `M̂^L`, `M̂'`), `Γ₂` (`k <= 0`, left side from `M̂'`, `M̂^L`), `Γ₃` (`k <= 0`, right side from the past block, `M̂^R`). Per fixed list `l` they are measurable in the local topology: a radius-`r` ball of the glued map around `x_k` is determined by finite balls of the pieces at the glued boundary; the gluing is along `UL` of `M_{0,τ_k-1}` and the boundary of `M̂'` (Figure 8) |
| `lemma45` assembly | 300 | independence: `qSide true = Γ(past, A, C)` (σ-algebra `⊆ σ(past, A, C)`) and `qSide false` `∈ σ(B)` (resp. the reversed roles for `k <= 0`), `IndepFun` from `skeleton_indep` through grouping (`iIndep.indepFun_finset`/`indep_iSup_of_disjoint`). Stationarity: `qSide false (ẑ_k) 0 =d qSide false (ẑ_0) 0` by `law_hat_tau` (the map `ζ ↦ qSideMap … 0` is a.e. measurable: `Prop37Main`), and for `k <= 0` the law of `Γ₂(C, A)` is the push-forward of the product law, the same for all `k` |

## 6. B9b (about 250 lines; provider `Internal/Anchors/lemma_4_7.lean`)

```lean
theorem lemma_4_7_provider (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k)
      (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0) W.lawZ W.lawZ) := by sorry

/-- the consumers compose (typechecks the downstream use of `slices_determined` + `lemma45`) -/
example (W : Weights) (xdp : XDPKind) (left : Bool) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ := by
  obtain ⟨ΦL, ΦR, hΦL, hΦR, hdet⟩ := slices_determined W xdp left
  refine DirectedDistances.Probability.iIndepFun_of_indepFun_int_cuts (fun m => ?_)
  have hI := (lemma45 W xdp left m).2.1
  have hL : Measurable (fun L : Option LocalMap => fun j : {j : ℤ // j ≤ m} => ΦL (m - j.1).toNat L) :=
    Measurable.of_eval (fun j => hΦL _)
  have hR : Measurable (fun L : Option LocalMap => fun j : {j : ℤ // m + 1 ≤ j} => ΦR (j.1 - m - 1).toNat L) :=
    Measurable.of_eval (fun j => hΦR _)
  have h := hI.comp hL hR
  refine h.congr ?_ ?_
  · filter_upwards [hdet] with ξ hξ
    funext j
    have := (hξ m).1 (m - j.1).toNat
    simp only [Function.comp]
    rw [← this]; congr 1; have := j.2; omega
  · filter_upwards [hdet] with ξ hξ
    funext j
    have := (hξ m).2 (j.1 - m - 1).toNat
    simp only [Function.comp]
    rw [← this]; congr 1; have := j.2; omega


example (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ) (hk : 1 ≤ k) :
    IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1)
      W.lawZ W.lawZ := by
  obtain ⟨ΦL, ΦR, hΦL, hΦR, hdet⟩ := slices_determined W xdp left
  have h1 := (lemma45 W xdp left (k - 1)).2.2.1 (by omega)
  have h2 := h1.comp (hΦR 0)
  have e1 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) =ᵐ[W.lawZ]
      (ΦR 0 ∘ fun ξ => qSideMap left xdp false (shiftSeq ξ 0) (k - 1)) := by
    filter_upwards [hdet] with ξ hξ
    have := (hξ (k - 1)).2 0
    simpa [Function.comp, sub_add_cancel] using this
  have e2 : (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) =ᵐ[W.lawZ]
      (ΦR 0 ∘ fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) := by
    filter_upwards [hdet] with ξ hξ
    have := (hξ 0).2 0
    simpa [Function.comp] using this
  exact (IdentDistrib.of_ae_eq (h2.aemeasurable_fst.congr e1.symm) e1).trans
    (h2.trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd e2.symm))
```

Assembly (verified to typecheck in the probe, given `slices_determined`, `lemma45`): first conjunct = `ae_sliceG_isSome`; independence:
`DirectedDistances.Probability.iIndepFun_of_indepFun_int_cuts`; for each cut `m` the left family is `Ψ_L ∘ qSide true m` with `Ψ_L L = fun j => ΦL (m - j).toNat L`, the right family `Ψ_R ∘ qSide false m`,
`IndepFun.comp` with `lemma45 …`.2.1 and `IndepFun.congr` along the a.e. identity of `slices_determined`; identical distributions: `IdentDistrib.comp (ΦR 0)` with `lemma45 (k-1)`.2.2.1 resp.
`IdentDistrib.comp (ΦL 0)` with `lemma45 k`.2.2.2 (the second example in the probe does `k >= 1`).

## 7. The S17.1 constant (for B10a) and the oracle

Lean items (in the probe, section `S17.1`):

```lean
def mapLeftLen (c : MapWM) : ℕ := by sorry
def mapRightLen (c : MapWM) : ℕ := by sorry
theorem mapLeftLen_mk {N : ℕ} (M : DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) : mapLeftLen (MapWM.mk M h) = BipolarBusemann.leftLen M := by sorry
theorem mapRightLen_mk {N : ℕ} (M : DirectedDistances.PlanarMap.DirectedMapWithMissing (Fin N))
    (h : M.toCombinatorialMap.IsPlanar ∧ M.IsAcyclic) : mapRightLen (MapWM.mk M h) = BipolarBusemann.rightLen M := by sorry
theorem ae_sliceG_lengths (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, ∃ (θ : ℕ × ℕ) (c : MapWM), thetaX left X (shiftSeq ξ 0) k = some θ ∧
      sliceG left X (shiftSeq ξ 0) k = some c ∧ mapLeftLen c = θ.1 ∧
      mapRightLen c = θ.2 + (if 1 ≤ k then 1 else 0) := by sorry
def sliceIncr (k : ℤ) : Option MapWM → ℤ
  | none => 0
  | some c => (mapRightLen c : ℤ) - mapLeftLen c - (if 1 ≤ k then 1 else 0)
theorem measurable_sliceIncr (k : ℤ) : Measurable (sliceIncr k) := by sorry
theorem ae_increment_eq_slice (W : Weights) (X : XDPKind) (left : Bool) :
    ∀ᵐ ξ ∂W.lawZ, ∀ U : ℤ → ℤ,
      BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => U k.1) →
      ∀ k : ℤ, U k - U (k - 1) = sliceIncr k (sliceG left X (shiftSeq ξ 0) k) := by sorry
```

`mapLeftLen`, `mapRightLen` are `Quotient.lift` of `leftLen`, `rightLen` (iso invariance: `DIso` preserves `IsOuter`, `missing`, `tail`; compare `Mirror/Class:leftLen_mirror`); `MapWM` is a `def`, so
dot notation on it fails (probe finding): use plain functions. Measurability of `sliceIncr k` is free (`MapWM` has `⊤`, `Option MapWM` countable).
`ae_increment_eq_slice` follows from `ae_lemma48_x`, `ae_sliceG_lengths`, and `thetaX = some θ`.
`ae_sliceG_lengths` is the new planar content (about 800 to 1200 lines, in B10a): the external face of the slice map (the face of the dart `2 * p 0`) has as forward darts
exactly `p[0, θ^-)` and as backward darts exactly `q[0, θ)` plus, for `k >= 1`, the boundary edge `x_{k-1} → x_k`; for `k <= 0` the boundary edges between `x_{k-1}` and `x_k` are missing
and are not counted; if `p` and `q` shared a vertex before the coalescence they would coincide from there on (suffix property), so the slice is a simple cycle. The region faces are
interior, so no region edge adds to `leftLen`/`rightLen`.

**Oracle** `tools/ref/oracles/s171_oracle.py` (reads `tools/ref/{kmsw,walksim,quadrant}.py`; run `python3 -I tools/ref/oracles/s171_oracle.py --walks 1500 --seed 11 --N1 500 --N2 900 --K 5 --laws A,B,C,F`, about 2 minutes).
Setup: i.i.d. step windows `M_{0,N}` of the laws A, B, C, F of `walksim.py` (6000 walks, windows `N1 = 500`, `N2 = 900`). `x_k` from Lemma 4.3 (tail of `LR[k]`; west vertices of `LL` with an outgoing edge).
Direct Busemann increment: `D_k = XDP(x_k, w) - XDP(x_{k-1}, w)` over all window-stable cut vertices `w` (dominators of the window sink for `{x_{k}}`, common to both window lengths), required constant on the middle half of the
cut vertices and equal in both windows (`10` unstable walks per kind were discarded). The q-most geodesics are the greedy rule (leftmost/rightmost geodesic out-edge in the ccw out-block of the rotation) to a cut vertex, `θ` is the
longest common suffix (checked against a second cut vertex: `unstable theta` count 0), the slice is built by dual BFS (never crossing the segments, never entering the external face), its rotation is the restriction of the
window rotation, its Euler characteristic is checked to be 2 and the external face (face of dart `2 p_0`) is checked to contain all `q`-edges' right darts and all `p`-edges' left darts. `leftLen`, `rightLen` count present edges only (missing LL edges excluded).

| quantity | count |
|---|---|
| walks sampled (laws A, B, C, F, 1500 each) | 6000 |
| walks with stable Busemann increments on all `k ∈ [lo+1, hi]` (LDP / SDP) | 148 / 148 |
| slice instances checked (kind × q × k) | **5772** (LDP and SDP 2886 each; `L` and `R` 2886 each) |
| `k <= 0` / `k >= 1` | 2824 / 2948 (706 / 737 for each of the four (kind, q) combinations) |
| `X(k) - X(k-1) = rightLen - leftLen - [k >= 1]` | **5772 OK, 0 failures** |
| `θ_k - θ_k^- = D_k` (Lemma 4.8) | 5772 OK |
| `leftLen = θ^-` and `rightLen = θ + [k >= 1]` | 5772 OK |
| slices with at least one interior face / both segments nonempty / single edge | 3647 / 3332 / 2171 |
| controls: formula without the `-[k >= 1]` for `k >= 1`; with `-1` for `k <= 0` | 0 and 0 hold (the constant is detected) |
| slice leaks, non-planar slices, theta instabilities | 0 |

So the formula of the design is correct as stated; no correction. Earlier run (400 walks per law, seed 7): 1268 of 1268.

## 8. Risks (statements I am not sure are true, riskiest first)

| item | true? | provable in the estimate? |
|---|---|---|
| `slice_eq_of_side_eq_*` (rigidity) | 85%: the side class determines the position of `x_j` (flags + external face) and the q-most geodesic from `x_j` inside the side equals that in `M_{0,∞}`; the root-edge degenerate case `P(0)` on the boundary needs a check | 40%: the largest and least charted item (isomorphism from equality of all balls, geodesic transport, class invariance) |
| `qSide_functions` (`Γ₁`, per-list measurable in the local topology) | 90% | 50%: gluing continuity; the `k >= 0` left side with the past block is the hardest of the three |
| `qmost_suffix_quad` | 90% (barrier clause included; if the barrier clause misbehaves for an off-boundary `x`, restrict to starts on the external face, which is all that `ae_qmost_suffix_half` uses at `x_k`, but the suffix starts at an interior vertex) | 60% |
| `ae_slice_region_finite` and class existence with missing edges | 97% | 55% |
| `ae_qSide_right_eq_hat` (`BR2` for edge subsets) | 92% | 60% |
| `ae_sliceG_lengths` | 100% numerically (5772) | 55% |
| `ae_infGeodesic_visits_cut` | 90% | 80% |
| `lemma48`, `admissible_of_coalesce`, `ae_qgeod_merge` | 93% | 80% |
| `exists_measurable_factor_ae` with `Ω = (ℤ → Step) × ℤ` | 95% (analytic sets, Lusin) | 75%: `StandardBorelSpace (Option LocalMap)` may not be in the repo, and `qSideMap`/`sliceG` are only a.e. measurable (apply to measurable modifications on a measurable full-measure set) |
| dependency: C3a exports `barrier_hat_eq`, `noLeak` for all `HatReach a` (`BdCore*` in progress) | n/a | B8a-2 cannot start before it |
| `ae_qgeodY_coalesce` (y uses `hatCutVtx ξ 0`, not `common_cuts`) | 88% | 80% |

Statement-level caveats recorded: (a) `ae_thetaX_spec` states the minimality of `θ` explicitly (the frozen `coalescence?` is the componentwise-smallest pair, `none` when no smallest pair); (b) `ae_lemma48_x` is for all `U` with `hB`, which is
vacuous only if no Busemann function exists, and `ae_thm16` shows one does; (c) in `slices_determined`, `m - d` and `m + 1 + d` are integer expressions with `d` cast; (d) `lemma45` keeps the order `(true, false)` of §3.8,
`true` = left side; (e) the probe's `SliceGood` is a local `Prop` package and must come with `ae_sliceGood` (non-vacuity, rule 3).

## 9. Recommended order and parallelism (two workers)

* **Worker A:** B8a-1 (deterministic helpers, `qmost_suffix_quad`; independent of C3a) then B8a-2 (starts when C3a exports `barrier_hat_eq`, `noLeak`, `ae_existsUnique_reach`) then B8b (`fin_diff_of_coalesce`, `admissible_of_coalesce`, `ae_lemma48_x`, then region and class). The y parts last.
* **Worker B (independent of A, needs only C3a for the `ι ∘ P̂` identification and sealed anchors):** B9a: `indep_past_future_tau`, `skeleton_indep` (no `M_{0,∞}` geometry), then `ae_qSide_right_eq_hat`, then `qSide_functions`, then `lemma45`.
* **C3b** after B8b's statements (it can start with `SliceGood` as hypothesis): split `slice_eq_of_side_eq_*` (Fable candidate if a Sonnet attempt fails) from `exists_measurable_factor_ae` + measurability inputs (Sonnet, can start immediately, independent).
* **B9b** (250 lines) last, then **B10a** with `ae_sliceG_lengths` (S17.1 planar content), `ae_increment_eq_slice`, `thm_1_7_i/ii`.
* Critical path: B8a-1 -> B8a-2 -> B8b -> C3b rigidity -> B9b. B9a runs in parallel with B8; the first seal in the chain is `lemma_4_7`.

## 10. Probe record

`.lake/probes/chain47/Interface.lean` (282 lines, deleted): `lake env lean` gives no error; 47 `declaration uses sorry` warnings. The imports are listed at the top of this file. The full text of every Lean item above is that file, sectioned as in this document.
