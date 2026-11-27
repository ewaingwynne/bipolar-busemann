# Brief LL-C3 — Lemma 2.14: the reflection of the plane law (provider of `lemma_2_14`)

## Goal

Prove the frozen anchor `lemma_2_14` (`BipolarBusemann/Frozen/Anchors/lemma_2_14.lean`) in its registered provider.
- Module: `BipolarBusemann.Internal.Anchors.lemma_2_14`.
- Export: `BipolarBusemann.Internal.lemma_2_14`.
- Statement: exactly the anchor's statement:

```lean
theorem lemma_2_14 (W : Weights) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ) (hμ' : W.dual.IsPlaneLaw μ') :
    μ.map LocalMap.mirror = μ'
```

Read `review/plans/local-limit-design.md` §3, steps 1–5 (the route).

## Ingredients (all committed and sealed)

- `prop_2_11_limit` (SEALED; provider chain `Internal/LocalLimit/Limit*`):
  - for `W` and for `W.dual`, a plane law `μ^Ω` exists, and `lawMnRooted (n k) ℓ r → μ^Ω` along every admissible sequence;
  - `isPlaneLaw_unique_prob` and `isPlaneLaw_unique` (`LimitCompat.lean`).
- `Internal/Mirror/*`:
  - `lawMnRooted_dual : (W.lawMnRooted n ℓ r).map LocalMap.mirror = W.dual.lawMnRooted n r ℓ`;
  - `prop_2_11_exists_pair`, which gives an admissible `(ℓ, r, n_k)` for `W` whose swap `(r, ℓ, n_k)` is admissible for
    `W.dual`;
  - `LocalMap.continuous_mirror`, `mirrorHomeo`, `measurable_mirror`.
- Mathlib: `ProbabilityMeasure.map` and continuity of push-forward under a continuous map
  (`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous`, or the equivalent name at the pin);
  `T2Space (ProbabilityMeasure LocalMap)`. Check whether `LocalMap` has the instances it needs, for example
  `HasOuterApproxClosed`. If T2 is not available, use `isPlaneLaw_unique` on cylinders instead: compute the cylinder
  probabilities of both limits directly. DLQG1 has a `map_eq_of_tendsto_of_map_eq` pattern; you may copy it with
  attribution (AUTO-21).

## Route

1. Pick admissible `(ℓ, r, n_k)` from `prop_2_11_exists_pair`. Then:
   - `ν_k := lawMnRooted (n k) ℓ r` converges to `μ^Ω` (for `W`);
   - `ν'_k := W.dual.lawMnRooted (n k) r ℓ` converges to `μ^{Ω*}`;
   - `ν_k.map mirror = ν'_k` by `lawMnRooted_dual`.
2. By continuity, `ν_k.map mirror → μ^Ω.map mirror`. Uniqueness of limits then gives `μ^Ω.map mirror = μ^{Ω*}`.
3. For arbitrary `μ`, `μ'` satisfying `IsPlaneLaw`:
   - `μ = μ^Ω` and `μ' = μ^{Ω*}`, by `isPlaneLaw_unique` and the fact that `IsPlaneLaw` forces total mass 1;
   - hence the claim.

   Check carefully: the anchor quantifies over `Measure LocalMap` (not `ProbabilityMeasure`). `IsPlaneLaw μ` at radius 0
   gives `μ univ = 1` only if `ballOfPlane ≠ none` a.s. (`ae_ballOfPlane_ne_none`); use that.

## Placement and validation

- **Placement.**
  - New modules `BipolarBusemann/Internal/LocalLimit/Reflect*.lean`.
  - The provider stub `Internal/Anchors/lemma_2_14.lean`: replace its body. It is the ONLY existing file you may edit.
  - Limit: 1500 lines per file, with module headers.
- **Imports.** Sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or another
  provider.
- **Validation.**
  - `lake build` per module and of the provider.
  - A probe copy of the frozen anchor, with body `Internal.lemma_2_14 W μ μ' hμ hμ'`, must elaborate.
  - `#print axioms`.
  - Grep for forbidden constructs.
  - Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/LocalLimit/Reflect*.lean`, `Internal/Anchors/lemma_2_14.lean`, and `.lake/probes/llc3/`. Another
worker writes `Internal/CutGlue/*`.

## Stop condition and report

Stop when the provider is proved, or after 3 hours. Report: files, signatures, approach, commands and outputs, axioms.
