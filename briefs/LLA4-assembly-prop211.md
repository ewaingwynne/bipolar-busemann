# Brief LL-A4 — assemble Lemma A.1 (A.5) and prove the frozen anchor `prop_2_11_exists`

## Goal

This is packet LL-A4 of `review/plans/local-limit-design.md`; read §1.3 (M7) and the packet table. It has two parts:
1. Assemble (A.5) of Lemma A.1 for every `n = m + kd` with `k ≥ 0`.
2. Prove the frozen anchor `prop_2_11_exists` (`BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`, the first
   statement of Prop 2.11) in its registered provider:
   - module `BipolarBusemann.Internal.Anchors.prop_2_11_exists`;
   - export `BipolarBusemann.Internal.prop_2_11_exists`, with exactly the anchor's statement.

The anchor is a statement about the walk law only: `W.lawZ (coneEvent (n k) ℓ r)` for the frozen
`coneEvent` / `Zwalk` / `incr` / `lawZ`. No map theory is needed. The orchestrator seals it after an independent audit.

## Existing material (read; do not edit)

- **LL-A2** (`Internal/LocalLimit/Paths*.lean`, `Infrastructure/Walk/FixedPath.lean`):
  - `PathNums`, `Supported`, `exists_pathNums`, `q0`;
  - `list4_prob` ((A.4) with probability `≥ q₀^n`);
  - `phase12`, `phase45`, `zpt`, `phases_gap_prob`, `mid_length`;
  - `pathEvent`, `ZwalkN_add`, `prod_le_lawN_pathEvent`, and the fixed-cylinder lemmas.
- **LL-A3** (`Internal/LocalLimit/Middle*.lean`):
  - `middle_phase`, `middle_phase_exp`: for `n = m + kd ≥ n₂`, the middle event from `zpt q` back to `zpt q` in
    `(k−q)·d` steps has probability `≥ exp(−C''√n)/(40K₁²n)`;
  - `MiddleWindow`, `exists_middleWindow`, `qOf`.
- **LL-A1** and **W1** as needed. The independence tool for blocks of coordinates is `prob_inter_shiftN`; see how LL-A3
  uses it.

## Deliverables (names indicative; rule 12)

1. **(M7) block independence.** On `W.lawN`, for `n = m + kd ≥ n₂`, the three blocks are independent:
   - phases 1–2, a fixed cylinder on `[0, s)` with `s = |phase12 q|`;
   - the middle event on `[s, s + i)`, shifted;
   - phases 4–5, a fixed cylinder on `[s + i, n)`.

   Their intersection is contained in `pathEvent (1, r) n (ℓ, 1)`; use the position bookkeeping `ZwalkN_add`. Hence
   `P ≥ q₀^{m + qd} · exp(−C''√n)/(40K₁²n) ≥ c₁' exp(−c₂' n^α)` for `n ≥ n₃`, because `√n`, `log n` and `qd ≤ n^α d` are
   all `O(n^α)`.
2. **(A.5) for all `k`.** For every `α` in the window `(1/2 + 1/(2+η), 1)` there are `c₁, c₂ > 0`, depending on `W` and
   `α` (and the chosen `PathNums`), such that
   `ofReal (c₁ exp(−c₂ n^α)) ≤ W.lawN (pathEvent (1, r) n (ℓ, 1))` for all `n = m + kd`, `k ≥ 0`.

   The finitely many `n < n₃` are covered by `list4_prob`. Shrink `c₁` to the minimum over them; it is positive by
   `q0_pos`. Constants never depend on `k`. This is graph node `lem:A.1#small-n` plus `eq:A.5`.
3. **Two-sided to one-sided.** The map `ξ ↦ (i ↦ ξ (i + 1))`, or whatever index shift matches the frozen
   `incr` / `Zwalk` convention, pushes `W.lawZ` forward to `W.lawN`; prove it measure-preserving. Then prove
   `coneEvent n ℓ r = preimage of pathEvent (1, r) (n − 1) (ℓ, 1)` for `n ≥ 1`. Check the frozen definitions precisely:
   - `coneEvent` translates `Z` by `(1, r)`: `Z(n−1) = (ℓ−1, 1−r)` iff `(1, r) + Z(n−1) = (ℓ, 1)`;
   - the constraint `j ∈ [0, n−1]` with first coordinate `≥ 0` and second `≥ 1−r` is the cone `ℤ²_{≥1}` after the
     translation.
4. **Provider proof of `prop_2_11_exists W`.** Take `ℓ = r = m + 1`, `n k := m + k·d + 1` (strictly increasing, `≥ 1`),
   `α` any point of the window (nonempty because `η > 0`), and `c₁, c₂` from 2. Then
   `exp(−c₂ (n_k − 1)^α) ≥ exp(−c₂ n_k^α)`. The provider may import only Mathlib, allowed DLQG1 modules,
   `Infrastructure/*`, `Internal/Walk/*`, `Internal/LocalLimit/*` and SEALED or definition-only frozen files. It must never
   import a DRAFT_SORRY anchor or another provider.

## Testing, placement, validation

- Test in `.lake/probes/lla4/` (delete afterwards).
- Placement:
  - new modules `BipolarBusemann/Internal/LocalLimit/Assembly*.lean`;
  - the existing provider stub `Internal/Anchors/prop_2_11_exists.lean`, the ONLY existing file you may edit (replace its
    body);
  - every file ≤ 1500 lines, with a module header.
- Validation:
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor with the body replaced by `Internal.prop_2_11_exists W` must elaborate, to check
    that the statements match;
  - `#print axioms BipolarBusemann.Internal.prop_2_11_exists`;
  - grep for forbidden constructs.

Hard rules: `briefs/_hard_rules.md`.

## Ownership and stop condition

Ownership:
- new files `Internal/LocalLimit/Assembly*.lean`;
- `Internal/Anchors/prop_2_11_exists.lean`;
- `.lake/probes/lla4/`.

Another worker writes `Internal/KMSW/PeelR*.lean`.

Stop condition: deliverables 1–4 proved, or 4 hours.

Report: files, signatures, approach, commands and their outputs, axioms.
