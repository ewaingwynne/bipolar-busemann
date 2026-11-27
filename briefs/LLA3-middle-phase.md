# Brief LL-A3 — the middle phase of Lemma A.1 by truncation, Chebyshev pigeonhole, Hoeffding and the exact connector

## Goal

Packet LL-A3 of `review/plans/local-limit-design.md`. This is the adopted re-route of the paper's phase 3 (AUTO-11 and
AUTO-17). Read §1.3, L51–L71, steps (M1)–(M6). The reviewed graph pins the exact statements:
`DEPGRAPH.md`, nodes `lem:A.1#truncation-drift`, `#pigeonhole-mass`, `#no-excursion`, `#truncated-transfer`,
`#exact-connector` and `#A5-route-truncation`, read with their SOURCE_* fields. The graph verifiers corrected three points,
which you must respect:
- the drift bound is `i'·|m_y| ≤ C√n`, not only `≤ q/8`;
- the pigeonhole is taken under the truncated law `ν_y`, with the same `x*` as in the no-excursion event;
- the change of measure back to `ν` is a separate step (M5).

## Existing material (read; do not edit)

- **LL-A1:** `Internal/LocalLimit/Connector*.lean`. It provides `exists_stepConnector_norm`, `stepConnector_back` (the M6
  form), `stepResidue_free_segment`, `stepPeriod`, and `stepSupport`.
- **LL-A2:** `Internal/LocalLimit/Paths*.lean` and `Infrastructure/Walk/FixedPath.lean`. It provides `PathNums`, `q0`,
  `zpt q`, `ball_zpt_subset` (points within `q·(m/4)` of `z` are in the cone), `four_mul_le`, `stepPeriod_dvd_d`,
  `mid_length`, `pathEvent`, `ZwalkN_add`, and the fixed-cylinder lemmas.
- **W1:** `Internal/Walk/{StepBasic,StepLaw}.lean`. It provides `Lstep`, `Rstep`, `lintegral_nu`, mean zero, and the
  `(2+η)`-moment integrability.
- **Mathlib at the pin:**
  - Chebyshev: `ProbabilityTheory.meas_ge_le_variance_div_sq`, in `Probability/Moments/Variance.lean`.
  - Hoeffding: `measure_sum_ge_le_of_iIndepFun`, `measure_sum_range_ge_le_of_iIndepFun`, and
    `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`, in `Probability/Moments/SubGaussian.lean`.

## Deliverables (statements as in the graph nodes; names indicative; rule 12)

**Parameters.** Fix `α`, `γ` with `1/2 + 1/(2+η) < α < 1` and `1/(2+η) < γ < α − 1/2`. Prove that such a `γ` exists for
every `α` in the window. Set `q = ⌊n^α⌋`, `y = ⌊n^γ⌋`, `i = (k−q)·d`, `T = ⌈C₀((K₁+2)√n + 1)⌉`, and `i' = i − T`, all for
`n ≥ n₀`.

1. **(M1)+(M2) `truncation_drift`.**
   - `ν(B_y)^{i'} ≥ 1/2`, where `B_y = {|vec|_∞ ≤ y}`.
   - The mean `m_y` of `ν_y := ν(· | B_y)` satisfies `i'·|m_y| ≤ C√n`, and hence `≤ q/8`.
2. **(M3) `pigeonhole_mass`.** Under `ν_y` there is `x* ∈ ℤ²` with:
   - `P_{ν_y}[S^y(i') = x*] ≥ 1/(18 K₁² i')`;
   - `‖x*‖ ≤ (K₁ + C)√n`;
   - `K₁² = 4·E|X|²`.
3. **(M4) `no_excursion`.** `P_{ν_y}[max_{j ≤ i'} |S^y(j)|_∞ ≥ q/2] ≤ 4n·exp(−c n^{2α−1−2γ})`, and this is `o(1/n)`.
   Prove it by Hoeffding at each fixed time, with increments bounded by `2y` after centring, plus a union bound.
4. **(M5) `truncated_transfer`.**
   `P_ν[S(i') = x*, max_{j ≤ i'} |S(j)|_∞ < q/2] ≥ ν(B_y)^{i'}·(1/(18K₁² i') − 4n e^{−c n^{2α−1−2γ}}) ≥ 1/(40 K₁² n)`
   for `n ≥ n₁`. Restricted to steps in `B_y`, the event has the `ν_y`-law times `ν(B_y)^{i'}`.
5. **(M6) The middle-phase lower bound `middle_phase`.** For `n ≥ n₂`, the walk started at `z = zpt q` satisfies
   `P_ν[z + S(j) ∈ ℤ²_{≥1} for all j ≤ i, z + S(i) = z] ≥ (40K₁² n)^{-1}·q₀'^{T} ≥ (40K₁² n)^{-1}·e^{−C''√n}`.
   It is the free segment of `i'` steps followed by the exact connector of `T` steps of `A₀`. The connector stays within
   `M₀·T ≤ C'√n` of `z + x*`, so the cone is kept for `n ≥ n₂`, using `ball_zpt_subset`. The residue condition
   `T ≡ ρ(−x*)` comes from `p | d | i` (`stepPeriod_dvd_d`, `stepResidue_free_segment`). The two segments are
   independent: the free part is an event of the first `i'` steps, the connector a cylinder on the next `T`.
   - **Convention.** All constants (`n₀`, `n₁`, `n₂`, `C`, `c`, `C''`, `K₁`) may depend on `W`, `α`, `γ`, but never on
     `k` or `n`.
   - **Output form.** State the result in the form LL-A4 needs, for every `n = m + kd` with `k ≥ q` and `n ≥ n₂`. LL-A4
     combines it with LL-A2's phases into (A.5); it also adds the finitely many small `n` via (A.4).

## Approach notes

- **Mathlib only.** Real powers `n^α` are `Real.rpow`. Keep the exponent arithmetic in a separate `Exponents.lean`.
- **Product structure.** Under `W.lawN` (product measure), the walk has independent increments. Use the existing W1/LL-A2
  machinery and `iIndepFun` for coordinates of the steps.
- **Truncated law.** Handle `ν_y` as a normalized restriction (`ProbabilityTheory.cond`, or `(ν B_y)⁻¹ • ν.restrict B_y`).
  To relate events on `ν_y`-walks to `ν`-walks, use the product of restrictions.
- **Test first.** Before proving anything, check the design's numerical claims (§9) against `tools/ref/locallimit.py`,
  read-only.

## Placement, validation, ownership

- **Placement.** New modules `BipolarBusemann/Internal/LocalLimit/Middle*.lean` (≤ 1500 lines each, module headers).
  Generic probability lemmas (truncation of a law, the maximal Hoeffding union bound, the pigeonhole on a box) go in
  `BipolarBusemann/Infrastructure/Probability/{Truncation,HoeffdingMax,Pigeonhole}*.lean`. Never import
  `Frozen/Anchors/*` or `Internal/Anchors/*`.
- **Validation.** `lake build` per module; `#print axioms` in a probe, deleted afterwards; grep for forbidden constructs.
  Hard rules: `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/LocalLimit/Middle*.lean`, the new files under `Infrastructure/Probability/` named
  above, and `.lake/probes/lla3/`. Another worker writes `Internal/KMSW/PeelR*.lean`.

## Stop condition and report

Stop when deliverables 1–5 are proved, or after 4 hours. Partial landings are useful, in the order 1, 2, 3, 4, 5. Report:
files, signatures, approach, commands and their outputs, axioms, and the constants' dependencies.
