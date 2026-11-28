# AU-P18a: audit of sealed anchors `prop_1_8_exists_y.v1`, `prop_1_8_iii.v2`, `prop_1_8_iv.v2` (Proposition 1.8, `{y_k}`)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-11-28.

## Verdict lines

### `BipolarBusemann.prop_1_8_exists_y`
DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

### `BipolarBusemann.prop_1_8_iii`
DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

### `BipolarBusemann.prop_1_8_iv`
DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

## 1. Pin

- Manifest entries (all state SEALED): `thm.prop_1_8_exists_y.v1` (`paper.txt:L445-452`), `thm.prop_1_8_iii.v2` (L456-457, supersedes v1),
  `thm.prop_1_8_iv.v2` (L480, supersedes v1). Frozen files `Frozen/Anchors/prop_1_8_{exists_y,iii,iv}.lean`.
- `leanprobe abi` equals the manifest `abi_sha256`: exists_y `be68cd8c...57e`, (iii) `ba87d457...0d0`, (iv) `00628809...ac7`.
- `git diff 2ac4754` of each frozen file: exactly one line changed, `by sorry` became `by exact BipolarBusemann.Internal.prop_1_8_<name> ...`.
  The working tree has no other change in `Frozen/`.
- `lake build` of the three anchor modules: success (long-line lint warnings only).
- `leanprobe axioms` for all three: `[propext, Classical.choice, Quot.sound]`, `nonstandard: []`.
- `python3 -I tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.
- Shared definitions (`Admissible`, `IsBusemann`, `BusemannExists`, `BusemannAlong`, `XDPKind.fin?`, `HalfPlane`, `instQuiverHalfPlane`) are the
  ones audited in AU-T16 and AU-T17 (same sealed `.v1` ids; I re-read the bodies and they match the AU-T16 description). I bind to those audits.
  New to this audit: `BusemannExistsAlong` (read in full, matches `BusemannAlong` with `BusemannExists` in place of `IsBusemann`) and `yVtx`.

## 2. Reconstruction (paper L437-490; the PDF statement agrees with the transcript)

Source: `β_0^V` is the leftmost directed path of `M_{0,∞}` from `x_0` to ∞, its vertices labelled in directed order `{y_k}_{k∈ℤ≥0}`, `y_0 = x_0`.
Prop 1.8: for XDP in {LDP, SDP}, a.s. the Busemann function `Y : ℤ≥0 → ℤ` along `{y_k}` exists in the sense of Def 1.5, and
(iii) LDP: `Y(k) - Y(k-1) ≤ -1` for all k ≥ 1; SDP: `≥ -1`. (iv) The support of `Y(1)` is not a singleton.

### Index set and `toNat` (adversarial)

- `K = Set.Ici 0 ⊆ ℤ` with `h0 := Set.mem_Ici.2 le_rfl`. The sub-interval `ℤ≥0` is the paper's index set (Def 1.5 allows a sub-interval of ℤ containing 0).
- `v k = yVtx ζ k.toNat`. For `k ∈ K` (so `k ≥ 0`) `Int.toNat k = k`, so the coercion is exact; for `k < 0` the value is `y_0`, but the
  clause `∀ k ∈ K, v k = some (u k)` and `Admissible`/`IsBusemann` only look at `k ∈ K`. Harmless.
- `U : K → ℤ` is `fun k => Y ξ k.1.toNat` (pp.explicit: `Y ξ (Subtype.val k).toNat`). The ℕ-indexed `Y ξ n` is thus the paper's `Y(n)`, `Y(0) = 0` is forced by `IsBusemann`.
- `yVtx ζ k = leftVtxHalf ζ (endId ζ 0 false) k`. `endId ζ 0 false` is the tail of the root edge `λ_0`, that is `x_0 = λ_0^-` (AU-M1-anchors L144 and
  `xk ζ 0 = xWest ζ 0`). `leftVtxHalf ζ v 0 = some v` (so `y_0 = x_0`) and `leftVtxHalf ζ v (k+1)` is the head of the leftmost outgoing edge `leftOutHalf` at `y_k`.
  So `y_k` is the k-th vertex of the leftmost directed path, as printed. `Option` values: `none` if the path ends; the existence clause
  `v k = some _ for all k ∈ K` forces all `y_k` to exist (AUTO-8), so a constant-`none` reading (AU-M1-defs I8) cannot satisfy conjunct 1 or `hB`.
- `ζ = shiftSeq ξ 0` as in `thm_1_6` (AUTO-3).

### Existence conjunct (non-vacuity; F2)

- Conjunct 1 is `BusemannExistsAlong`, which unfolds to `∃ u, (∀ k ∈ K, v k = some (u k)) ∧ BusemannExists`, and `BusemannExists` is
  `(∃ w, Admissible K u w) ∧ ∃! U, IsBusemann ...`. So it demands an admissible sequence and a unique Busemann function (Def 1.5 in full). Not vacuous.
- Conjunct 2 is the measurable-version strengthening, exactly as in `thm_1_6` (the docstring says so): `Y : (ℤ → Step) → ℕ → ℤ`, `Measurable Y`
  (pi σ-algebras, discrete on ℤ and `Step`), and a.s. `BusemannAlong`. It is conjoined with conjunct 1, whose a.s. event includes the admissible
  sequence, so `Y` is a.s. the unique Busemann function (by uniqueness in conjunct 1).
- Provider: `ae_prop18_y` (`Prop18YMain`) provides both; the explicit measurable version is `busLimY` (`measurable_busLimY_shift`).
- Both XDP kinds are covered since `xdp` is a variable.

### (iii) sign conventions, `ℕ+`, natural subtraction (adversarial)

- Lean: `∀ᵐ ξ, ∀ k : ℕ+, (xdp = ldp → Y ξ k - Y ξ ((k:ℕ) - 1) ≤ -1) ∧ (xdp = sdp → -1 ≤ Y ξ k - Y ξ ((k:ℕ) - 1))`.
  pp.explicit: `Y ξ ↑k` with `↑k : ℕ` the `PNat` coercion, and `Y ξ (↑k - 1)` with `HSub ℕ ℕ ℕ`. Since `k ≥ 1`, `(k:ℕ) - 1 + 1 = (k:ℕ)` (compiled check
  `Nat.sub_add_cancel k.pos`), so the natural subtraction is exact and never truncates. The difference `Y ξ k - Y ξ (k-1)` is in ℤ.
  The range `k : ℕ+` is exactly `k ≥ 1`. The a.s. quantifier is outside `∀ k`, so all k hold simultaneously, as the paper states.
- Signs: `IsBusemann` gives `U k' - U k = XDP(u_{k'}, w_j) - XDP(u_k, w_j)`. With `k' = k` (i.e. `y_k`, head) and `k = k-1` (tail) over an edge
  `y_{k-1} → y_k`, LDP gives `LDP(y_{k-1}, w) ≥ 1 + LDP(y_k, w)` so `Y(k) - Y(k-1) ≤ -1`; SDP gives `SDP(y_{k-1}, w) ≤ 1 + SDP(y_k, w)`, so `≥ -1`.
  This is the same orientation as the sealed `thm_1_7_iii` (AU-T17). The provider uses `t17_dist_edge` (the same lemma) with the edge `y_{k-1} → y_k`
  of the leftmost path (`yVtx_eq_bvtx`; `Prop18BIncr`). The guards `xdp = ldp` / `xdp = sdp` are not vacuous.

### (iv) degeneracy (adversarial)

- `¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c}`. `Y ξ 1` is `Y(1)` (the index `1 : ℕ`; `toNat 1 = 1`). `ℤ` carries the discrete topology, so the
  support is the set of atoms (AU-T17 probe: `x ∈ μ.support ↔ 0 < μ {x}`).
- Degeneracy would arise if the pushforward were the zero measure (empty support makes `¬ ∃ c, support = {c}` trivially true), which happens only if
  `ξ ↦ Y ξ 1` is non-measurable. Here `hY : Measurable Y` gives measurability of `ξ ↦ Y ξ 1` (`(measurable_pi_apply 1).comp hY`), so the pushforward of the
  probability measure `W.lawZ` (`instIsProbabilityMeasureLawZ`) is a probability measure with nonempty support. The statement therefore means "at least two atoms".
  (I did not re-derive nonemptiness in a new probe; I rely on the identical shape in AU-T17 plus this measurability remark.)
- `hB` forces `Y` to be a.s. the Busemann function only through `IsBusemann` (see F2 below). It cannot make (iv) hold degenerately because the proof derives a
  contradiction from `support = {c}` (a.s. `Y(1) = c`) using two explicit positive-probability events (section 5).
- "Not a singleton" is the Set statement for all `c ∈ ℤ`; faithful to the paper (note the paper's `Y(1)` is the same variable; the law is for the walk indexed by `ℤ → Step`, AUTO-3).

### Carrier (R6)

`pp.explicit` of the compiled `prop_1_8_iii` shows `BusemannAlong xdp (Set.Ici 0) _ (shiftSeq ξ 0) (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ (↑k).toNat)`;
the definitions bind the quiver to `HalfPlane ζ` with `instQuiverHalfPlane` (AU-T16 section 2 pp.explicit check; `BusemannExistsAlong` has the same
shape: `∃ u : ℤ → HalfPlane ζ, ... ∧ BusemannExists ...` at `V := HalfPlane ζ`). The scan reports 0 suspicious occurrences; no order-category-on-ℕ fallback.

## 3. Five-bin binder tables

### `prop_1_8_exists_y`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (fields `ω, η, η_pos, nonDiag, sum_left, sum_right, moment`) | STANDING | (1.3)-(1.5), AUTO-7 |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |

SOURCE 1, STANDING 1, TYPING 0, RULED 0, EXCESS 0. (The conjunct-2 strengthening is on the conclusion side: AUTO-5/AUTO-8, as for `thm_1_6`.)

### `prop_1_8_iii` and `prop_1_8_iv` (same binders)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5), AUTO-7 |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |
| 3 | `Y : (ℤ → Step) → ℕ → ℤ` | TYPING | the Busemann function as a function of the walk and k (AUTO-8) |
| 4 | `hY : Measurable Y` | RULED | AUTO-5 / AUTO-8 (measurable version) |
| 5 | `hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong ...` | SOURCE | "Y is the Busemann function of `M_{0,∞}` along `{y_k}`" (weaker than Def 1.5, see F2); AUTO-5 |
| 6 | instances | TYPING | from definitions; no logical content |

Counts for each of (iii), (iv): SOURCE 2, STANDING 1, TYPING 2, RULED 1, EXCESS 0. `BusemannAlong` expands to the existence of the `y_k` and `IsBusemann`;
no hidden admissible-sequence, cut-vertex, `HatCtx` or finiteness premise.

## 4. Inhabitation

- `Weights` is inhabited (`exampleWeights`), `W.lawZ` is a probability measure (AU-T16 section 4).
- Term-level composition (compiled in a transient probe, no sorry, deleted):
  `obtain ⟨Y, hY, hB⟩ := (prop_1_8_exists_y W xdp).2; have := prop_1_8_iii W xdp Y hY hB; have := prop_1_8_iv W xdp Y hY hB` elaborates for arbitrary `W xdp`.
  So the hypotheses of (iii) and (iv) are satisfiable through conjunct 2, and the chain from the existence anchor to both consumers type-checks.

## 5. Provider sanity

- `Internal/Anchors/prop_1_8_exists_y.lean`: `ae_prop18_y W xdp` (a.s. unconditional, `W : Weights` only) gives both conjuncts; the measurable version is
  `busLimY` with `measurable_busLimY_shift`.
- `Internal/Anchors/prop_1_8_iii.lean`: filters `ae_prop18_iii` (`Prop18BIncr`) with `hB`. `ae_prop18_iii` quantifies over all `Y'` satisfying `BusemannAlong`;
  it uses `ae_east_admissible_tails` and `t17_dist_edge`, with the edge `y_{k-1} → y_k` from `yVtx_eq_bvtx`.
- `Internal/Anchors/prop_1_8_iv.lean`: `Prop18BMain.p18_iv`. From `support = {c}` it gets a.s. `Y(1) = c`; the event "first bead is a single edge" (`t17_prob_one_pos`) gives
  `Y(1) = -1`; the event "first bead is a single face `(a,b)` with `ω_{a,b} ≠ 0`" with `a < b` (LDP) / `a > b` (SDP) (`t17_wts_lt` / `t17_wts_gt`, `t17_prob_pos`)
  gives `Y(1) ≠ -1` (`ae_p18_values`). I read `Prop18BMain` lines 196-240 and checked the weights witnesses are `Thm17Wts`, which AU-T17 verified to use only `W.nonDiag`,
  `W.sum_left`, `W.sum_right` (frozen `Weights` fields (1.3), (1.4)). The a.s. ingredient `ae_p18_values` is unconditional in `W`.
- `ae_prop18_z_of_exists` (`Prop18YZ.lean`) is a distinct, conditional helper. A textual import crawl from the three `Internal/Anchors/prop_1_8_*` modules
  (851 `BipolarBusemann` modules) does NOT reach `Prop18YZ`: `Prop18YZ` imports `Prop18YMain`, not conversely. It is not on any of these chains.
- The same crawl finds, among frozen anchors, only `exists_unique_quadrantLaw`, `lemma_2_13_submap`, `lemma_2_15_right`, `lemma_2_19_leftmost`,
  `lemma_2_19_rightmost`, `prop_2_11_exists`, `prop_2_11_limit`, `prop_2_11_limit_properties` and the three anchors under audit; all listed SEALED in the manifest. No DRAFT_SORRY anchor or provider.
  (`thm_1_6` and `thm_1_7_*` are not in the closure.) `grep -w 'sorry|admit|axiom'` over `Internal/Section4/Prop18*.lean`: no hit.
- Not verified: I did not read all 1253 lines of `Prop18*.lean` line by line (read `Prop18BMain` 196-240, the three anchor providers, and the headers of the others);
  I relied on the build and `#print axioms` (no `sorryAx`). The closure is textual. The nonemptiness of the support was not re-probed (see section 2).

## 6. Findings

1. No defect. No EXCESS binder, no quiver-carrier defect, no `sorryAx` or project axiom, no proof-body change other than the seal line.
2. Note (F2, as in AU-T16/AU-T17): `hB` uses the bare `BusemannAlong`, which does not carry the Def 1.5 (1) existence of an admissible sequence. This makes (iii)/(iv)
   stronger than the paper; the provider supplies the admissible sequence itself. No action.
3. Note: the `toNat` encoding is exact on `K = Set.Ici 0`; negative integers never occur in the Busemann predicate or in `Y`'s indices.
4. Note: the second conjunct of `prop_1_8_exists_y` strengthens the paper (measurable version), as documented in its docstring and ruled by AUTO-5/AUTO-8.
5. Minor: frozen lines exceeding 100 characters (lint only).
