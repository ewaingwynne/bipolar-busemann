# Brief LL-A2 — the constants (A.6), the explicit step lists of (A.4), and phases 1, 2, 4, 5 of (A.5)

## Goal

Packet LL-A2 of `review/plans/local-limit-design.md`. Read §1.1 and §1.3, and the packet table. The source is Lemma A.1
and the first two paragraphs of its proof: `source/paper.txt` L3166–L3256. Check formulas against the PDF
`source/busemann.pdf`, pp. 49–50.

This packet covers the deterministic and finite-probability part of Lemma A.1. The middle phase is LL-A3; the assembly
into (A.5) is LL-A4.

## Existing material (read; do not edit)

- **LL-A1**, in `Internal/LocalLimit/Connector*.lean` and `Infrastructure/Arith/*`:
  - `stepSupport`, `stepPeriod`, `stepResidue`, `stepPeriod_dvd_of_closed`, `exists_stepConnector(_norm)`,
    `stepConnector_back`;
  - in `ConnectorSupport.lean`, the support faces with `y > x` and `y < x` obtained from `nonDiag` and mean zero.
- **W1**, in `Internal/Walk/{StepBasic,StepLaw}.lean`: `Lstep`, `Rstep`, `stepEquiv`, `lintegral_nu`, the mean-zero
  lemmas, and `c_pos`.
- **Frozen:** `Frozen/Walk/{Step, Step_vec, Weights, Weights_nu, Weights_nuMass, Weights_lawN, ZwalkN, partSum,
  walkPrefix}` and `Frozen/KMSW/coneEvent.lean`.

## Deliverables (names indicative; rule 12)

1. **Constants of (A.6).** Choose `a₁ > b₁ ≥ 1` and `b₂ > a₂ ≥ 1` with `ω a₁ b₁ ≠ 0` and `ω a₂ b₂ ≠ 0`, from the `Weights`
   fields; LL-A1 already found such support faces, so reuse that. Then define
   - `N = 2 max{a₁, b₁, a₂, b₂}` and `m = 4N(a₁−b₁)(b₂−a₂)`;
   - `ℓ = r = m + 1`;
   - `d = 2N b₁(b₂−a₂) + 2N(a₁−b₁)(b₂−a₂) + 2N a₂(a₁−b₁)`.

   Define the steps `E = east`, `A = face (b₁−1) (a₁−1)` and `B = face (b₂−1) (a₂−1)`, with vectors
   `(1,−1)`, `(−b₁+1, a₁−1)` and `(−b₂+1, a₂−1)`. Check this against `Step.vec`. Define the bundles A and B as lists, and
   `q₀ := min(ν{E}, ν{A}, ν{B}) > 0`.
2. **Step lists and the cone.** The explicit lists for phases (1), (2) (`k` times) and (3) of (A.4). Prove:
   - the length is `m + kd`;
   - the walk from `(1, r)` ends at `(ℓ, 1)`;
   - every partial position stays in `ℤ²_{≥1}`. The paper's bundle bounds: bundle A from `(x,y)` stays `≥ x` in the first
     coordinate and `≥ y − b₁ + 1` in the second; bundle B stays `≥ x − b₂ + 1` and `≥ y`.

   The (2)-loop is a closed walk of length `d`, so `stepPeriod W ∣ d` (via `stepPeriod_dvd_of_closed`). State this, since
   LL-A3/A4 use it.
3. **(A.4) as a probability statement.** For every `k`, `P[(1,r) + S(n) = (ℓ,1), τ > n] ≥ q₀^n > 0` with `n = m + kd`.
   Here `S` is the walk under `W.lawN`, the product law, and `τ` is the exit time from `ℤ²_{≥1}`; use the frozen
   conventions (`coneEvent`, `ZwalkN`). Prove it by fixing the step list: its cylinder has probability `∏ ν{s_i}`, and the
   cylinder is contained in the event. State the general cylinder lemma once: a fixed list whose walk stays in the cone
   and ends at `y` gives `P ≥ ∏ ν{s_i}`.
4. **Phases 1, 2, 4, 5 of (A.5).** With `q := ⌊n^α⌋`, assuming `k ≥ q` (or `q` as a parameter, so no real powers appear
   here):
   - the lists of (A.7) and (A.9);
   - the landing point `z = (m/2 + 1 + q m/4, m/2 + 1 + q m/4)` of (A.8);
   - that phases 1 and 2 stay in the cone and land at `z`;
   - that phases 4 and 5, started at `z`, stay in the cone and end at `(ℓ, 1)`.

   Also prove:
   - the lengths: phases 1, 2, 4, 5 together take `m + q d` steps, and the middle phase gets `i := n − m − qd = (k−q)d`;
   - the probability lower bound `≥ q₀^{m + qd}`;
   - the distance from `z` to the boundary is `≥ q m/4`. This is the `lem:A.1#distance-to-boundary` input of the route.

## Testing, placement, validation, ownership

- **Testing.** First check the lists numerically on the laws of `tools/ref/locallimit.py`, if they are there, or a quick
  Python script in the probe directory.
- **Placement.** New modules `BipolarBusemann/Internal/LocalLimit/Paths*.lean`, ≤ 1500 lines each, with module headers.
  Generic lemmas on walks along fixed lists, such as the cylinder lower bound, go in
  `Infrastructure/Walk/FixedPath*.lean`. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`.
- **Validation.** `lake build` per module; `#print axioms` in a probe, which you then delete; grep for forbidden
  constructs. The hard rules are in `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/LocalLimit/Paths*.lean`, `Infrastructure/Walk/FixedPath*.lean` and
  `.lake/probes/lla2/`. Another worker is writing `Internal/KMSW/PeelR*.lean`.

## Stop condition and report

Stop when deliverables 1–4 are proved, or after 4 hours. Report the files, signatures, approach, commands and their
outputs, and the axioms used.
