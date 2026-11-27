# AU-Q: audit of sealed anchor `BipolarBusemann.prop_3_3` (Prop 3.3)

Auditor: fresh Sonnet, read-only (this file is the only write). Probes in `.lake/probes/AU-Q/`, deleted afterwards.

```
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 1 (hμ) | STANDING 7 (Weights fields) | TYPING 2 (W, μ) | RULED 0 | EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS  (propext, Classical.choice, Quot.sound; nonstandard [])
STATUS: PROVED
```

## 1. Pin

- Manifest `thm.prop_3_3.v1`, kind theorem, state `SEALED`, path `BipolarBusemann/Frozen/Anchors/prop_3_3.lean`,
  export `BipolarBusemann.prop_3_3`, provider `BipolarBusemann.Internal.prop_3_3` in `Internal.Anchors.prop_3_3`.
  Source `paper.txt:L1559-1562`; author approval 2026-11-26, ref `review/approvals/M1-M2.md`, R4.
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.prop_3_3 BipolarBusemann.prop_3_3` gives
  `abi_sha256 8f01172a087e0f633e2ec1c31fba9fa195db88349d12fa3501ea7efc963849e4`, equal to the manifest.
- A Python recomputation of the sha256 of all 32 `definition_closure` files matched the manifest (32 of 32 True).
  `git diff --stat 8d25a12 HEAD -- BipolarBusemann/Frozen` touches only 6 `Anchors/*.lean` files (proof bodies), so every
  definition used is byte-identical to the baseline that AU-M1-defs audited. I bind to AU-M1-defs for them, and I
  re-read `CutVertex`, `leftBdyVtx`, `eastVtx`, `ulEntry`, `lrEntry`, `edgeEnd`, `endId`, `evLim`, `stageN`,
  `KState.*` in full (section 3).
- `leanprobe.py regions` on the anchor gives the manifest prefix and suffix hashes
  (`139cdf2d…735a`, `daaf1afc…f448`); `tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json`
  prints `FROZEN-ANCHOR GUARD OK`.

## 2. Source reconstruction

- Def 3.1 (L1470-1545): the quadrant map is the increasing union of the stage maps `M̂_{0,k}` built by KMSW from
  `Ẑ|[0,k]` under `P̂_{(0,0)}`. Its left boundary is the set of edges of `∂^L M̂_{0,j}` that stay for all large `j`
  (L1536-1540), and its right boundary is the increasing limit of the lower-right boundaries.
- Def 3.2 (L1548-1556): `v` is a cut vertex iff `v` lies on both boundaries.
- Prop 3.3: under `P̂_{(0,0)}`, a.s. infinitely many cut vertices.
- `P̂_{(0,0)}` is the h-transform law of (3.3)/(3.4). It is pinned by finite cylinders, and its existence and uniqueness
  are the sealed `exists_unique_quadrantLaw`.
- Premise `ν` satisfies (1.3)-(1.5): STANDING, carried by `Weights`.

Lean: `∀ (W) (μ), IsQuadrantLaw W 0 μ → ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite`. The quantifier order is
(weights, law, a.s. step sequence), as in the source.

## 3. Five-bin table (expanded binders)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (as a whole) | TYPING | the set `Ω` of the standing assumptions |
| 1a | `W.ω : ℕ+ → ℕ+ → ℝ≥0` | STANDING | (1.1), L185-229 |
| 1b | `W.η : ℝ` | STANDING | the constant of (1.5) |
| 1c | `W.η_pos : 0 < η` | STANDING | (1.5) |
| 1d | `W.nonDiag` | STANDING | (1.3) |
| 1e | `W.sum_left` | STANDING | (1.4) |
| 1f | `W.sum_right` | STANDING | (1.4) |
| 1g | `W.moment` | STANDING | (1.5) |
| 2 | `μ : Measure (ℕ → Step)` | TYPING | the law symbol `P̂_{(0,0)}` ranges over measures on step sequences |
| 3 | `hμ : IsQuadrantLaw W 0 μ` | SOURCE | `∀ w` (cylinder): `μ[w] = ∏ν(w_i)·U(L_w(n))/U(0)·1{L_w(j) ≥ 0 ∀ j ≤ n}`, i.e. (3.3)/(3.4) at `x = 0` |

The `0` (start height) is the literal `(0,0)`. `y` is irrelevant to the step law, as stated in the docstring and checked
in AU-M1-defs. Probability is not assumed: the provider derives `IsProbabilityMeasure μ` from `hμ` (`Law.lean:
isProbabilityMeasure_of_quadrantLaw`, by `hμ []`).

Counts: SOURCE 1, STANDING 7, TYPING 2, RULED 0, EXCESS 0. There are no instance binders and no hidden bundles
(`IsQuadrantLaw` is one `∀ w` formula, expanded above, with no extra premise).

## 4. Crucial check: do vertex ids count real vertices? (aliasing)

`CutVertex ζ v` is a statement about `ℕ` ids, so the conclusion is non-inflated only if distinct ids are distinct
vertices of the quadrant map.

1. **By construction** (`Frozen/KMSW/KState_stepEast`, `_stepFace`). Ids are issued from the counter `nv`. In `stepEast`
   case (b) there is one new vertex `nv`. In `stepFace` the `m = x - s` and `y` new vertices get fresh ids
   `nv, nv+1, …`, and the only reused ids are the glued old vertices `uOld`, `told`. Edge endpoints are never rewritten
   (`E.set` changes only `missing`; see `stepEast_edge_old`, `edgeEnd_eq`), and ids are never merged. So an id denotes
   one vertex of every later stage, matching Lemma 2.7(3).
2. **Machine check** (a probe, not a Lean proof; there is no Lean theorem identifying ids with rotation cycles, because
   `KIso` links darts, not ids). For 59 pseudo-random step sequences (length 25, a mix of east and face steps) and every
   stage `k ∈ [0, 25]` (1534 stage states), `dartVtx` is constant along `leftNb` (= rot) orbits and the number of
   distinct ids equals the number of rot-orbits (= vertices of the map): `#eval` returned `(0, 1534)` (0 failures of
   1534). The nontrivial stage at seed 7 has `nv = 33`, `|E| = 49`, 33 orbits and 33 ids. A deliberately aliased
   state (`head 3 ↦ 2`) is flagged `(false, 33, 33)`, so the check discriminates.
3. **In the final proof the count is made on endpoints that are provably distinct ids.** `lemma_3_8_forward` also
   proves `∀ j < n, endId ζ j false ≠ endId ζ n false`, via `hS.snk_pres` (the new tail is the old sink; old tails are
   not sinks). `prop_3_3` then uses `Set.InjOn (n ↦ endId ζ n false)` on `{n | 1 ≤ n ∧ A_n ∧ B_n}`, so the image has
   the cardinality of an infinite set. The infinitude is therefore of ids, and these ids are pairwise distinct,
   hence (by 1) distinct vertices. This is a Lean-proved injectivity, not an appeal to naming.

Finding F1 (informational, not a failure): the semantic identification "id = vertex of the quadrant map" is carried by
the construction (point 1) and the probe (point 2), not by a Lean theorem. The sealed statement is still a faithful
reading, since ids are the project's carrier for vertices (carriers.md D6, §4), and the proof itself exhibits an
injective family. Strengthening this to a theorem is not needed for the seal.

## 5. Boundary reading and false positives

- `leftBdyVtx ζ 0 = some (endId ζ 0 false)`; `i+1` is the head of `ulEntry ζ i`. `eastVtx` is the same with `lrEntry`.
  `CutVertex ζ v` is `(∃ i, leftBdyVtx ζ i = some v) ∧ ∃ j, eastVtx ζ j = some v`, i.e. "v on both boundaries"
  (S3-P5).
- `evLim f` is `some c` iff `f k = some c` eventually, and `none` otherwise. A `none` entry gives `leftBdyVtx = none`
  (the `Option.bind` fails), so a position with no eventual value contributes no vertex. A non-stable or non-existent
  entry can never make `some v` hold, so it cannot create a spurious cut vertex. `none` only removes candidates, which
  could harm only the true-positive count, and the proof exhibits infinitely many `some`.
- `UL` edge entries that stay at position `m` for all large `k`: edges are never reused (fresh ids), and `UL` is
  modified only by appending and truncating at the end, so a stable entry at `m` stabilises the whole prefix `0..m-1`;
  stable entries are exactly the edges staying on `∂^L` for all large `k`, as in L1536-1540. Heads of edges are
  eventual constants (endpoints never change). `LR` only grows (`stepEast` appends, `stepFace` keeps it), so
  `lrEntry` is the limit of the increasing lower-right boundaries (L868-876).
- The lower-left boundary is empty a.s. (`L̂ ≥ 0`), so the first left edge starts at the source, whose id is `0`
  (`endId_zero_false`). The vertex `λ̂_0^-` is defined as on both boundaries, as in Def 3.2 ("either `v` is the source").
- No default branch: `KState.edge`/`active` have `getD` defaults but are fenced by `KState.wf` (preserved by `step`,
  AU-M1-defs I1), which the provider uses via `inv_stageN`.

## 6. Inhabitation

Probe `Exact.lean` compiled:
- `example … : ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite := BipolarBusemann.prop_3_3 W μ hμ` at the independently
  reconstructed type (exact term, no output, i.e. success).
- `#check exists_unique_quadrantLaw : ∀ (W : Weights) (x : ℕ), ∃! μ, IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ` (sealed,
  axioms clean).
- `example (W) : ∃ μ, IsProbabilityMeasure μ ∧ IsQuadrantLaw W 0 μ ∧ ∀ᵐ ζ ∂μ, {v | CutVertex ζ v}.Infinite` compiled, via
  `exists_unique_quadrantLaw` and `prop_3_3`. So `hμ` is satisfiable for every `W` and the conclusion is about a real
  probability measure.
- The conclusion is not vacuous: `Set.Infinite` of a set of ids; the proof gives an injective image of the infinite set
  of cut times (section 4 point 3). `CutVertex` is not trivially true: `lemma_3_8_forward` needs `A_n ∩ B_n`.

## 7. Seal

- `git diff 8d25a12 17c8dea -- BipolarBusemann/Frozen/Anchors/prop_3_3.lean`: the only change is `by sorry` ->
  `by exact BipolarBusemann.Internal.prop_3_3 W μ hμ` (one hunk, proof body only).
- `lake build BipolarBusemann.Frozen.Anchors.prop_3_3`: `Build completed successfully (18408 jobs)` (only a long-line
  style warning in the frozen docstring).
- `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.prop_3_3 BipolarBusemann.prop_3_3` gives
  `["propext","Classical.choice","Quot.sound"], "nonstandard": []`. Axioms of `exists_unique_quadrantLaw` are the same.

## 8. Provider sanity (no smuggling)

- `Internal/Anchors/prop_3_3.lean` is a one-line forward to `Internal.Quadrant.prop_3_3` (same statement, no extra
  binder).
- `Internal/Quadrant/Assembly.lean`:
  - `ae_infinite_AB` rewrites `μ` to `Phat W.nu Lstep 0` by the sealed uniqueness (`exists_unique_quadrantLaw`) and
    applies the generic `ae_infinite_cutTimes` with `rstepData_nu W`, `W.η_pos`, `integrable_Rstep_moment W`, all
    theorems proved from `Weights` fields (STANDING). `RStepData` (Drift.lean) is a Prop structure proved for `ν`,
    not assumed.
  - `ae_L_nonneg` is proved from `hμ` alone: the sets `{L̂(j) < 0}` are covered by countably many cylinders, each null
    by `hμ w` (the `if` fails branch gives 0). This is the only a.s. walk condition used.
  - Hence no source-proved fact is assumed.
- `Forward.lean` `lemma_3_8_forward` (deterministic on `hL`) matches the source (L1700-1730):
  - `A_n` gives `UR` empty at stage `m`, hence the step `m→m+1` is east (the `R` increment is `-1`, from `quadA`) in
    case (b): a new vertex `w = head λ_m`, with `λ̂_{m+1}^- = w`;
  - `B_n` and `hL` give `UL_stable` with `UL[i]` stable at the position `i = L̂(n) - 1` whose head is `w`
    (`qinv ulchain`), so `w` is on the left boundary (index `i+1`);
  - `w` is the head of the last `LR` entry (`lrend`), so it is on the right boundary (index `q+1`);
  - distinctness from the earlier `λ̂_j^-` by `snk_pres`.
  - The case `n = 0` is `⟨0, rfl⟩`.
- Imports: only `Frozen.Anchors.exists_unique_quadrantLaw` (SEALED) among `Frozen.Anchors.*` in
  `Internal/Quadrant`, `Internal/KMSW`, `Internal/Walk`, `Internal/Infinite`, `Infrastructure`. No `DRAFT_SORRY` anchor
  or provider. `grep` for `sorry|admit|native_decide|axiom|DRAFT` in `Internal/Quadrant` and `Lemma312`: no hits.
  The axiom check above is clean (a draft import would show `sorryAx`).

## Findings

- F1 (informational): the id-to-vertex identification is by construction plus an empirical probe, not by a Lean theorem
  (section 4). No action needed for the seal.
- No failing finding. The linter long-line warning on the frozen docstring (line 33) is cosmetic; the frozen file must
  not be edited.

Probe files `.lake/probes/AU-Q/` deleted. No other file edited, no commit, no background processes. Ignored the
untracked `Internal/LocalLimit/BallEmbed.lean` (other worker).
