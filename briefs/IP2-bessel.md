# Brief IP2: Brownian infrastructure (vendored) and the BES(3) / killed-BM Doob transform at the fdd level (packet IP2; Lemma 3.11 step V2)

## Goal

This is packet IP2 of `review/plans/fluctuation-design.md` (§6 Part V, step V2, and the packet list in §7). It covers
step V2 of the route to `lemma_3_11`. It also supplies Brownian motion on `ℝ≥0`, which the IP1c limit theorem and the
anchor's non-vacuity (IP6) need.

## Part A: vendor the author's Brownian library (mechanical)

The author's own project `~/directed-distance-ust` has the same Mathlib commit (9d581dfff2e4) and the same toolchain
(v4.36.0-rc2). Copy these files from `~/directed-distance-ust/DirectedUST/Infrastructure/Brownian/` into
`BipolarBusemann/Infrastructure/Brownian/`, with namespace and module paths `DirectedUST…` → `BipolarBusemann…` and an
attribution line in each module docstring (origin path and commit):
- `Stopping.lean`, `StrongMarkov.lean`, `Rotation.lean`: Mathlib-only imports;
- `Schauder.lean`, `SchauderCovariance.lean`, `GaussianMax.lean`, `GaussianLimit.lean`, `LevyCiesielski.lean`:
  Lévy–Ciesielski;
- `Wiener.lean`: Brownian motion on `ℝ≥0` (`wB`, `wMeasure`, `isBrownianReal_wB`, `continuous_wB`).

`Wiener.lean` imports the UST *frozen* `IsBrownianRealOn`. Copy that structure as a plain internal definition into the
vendored file, or into `Infrastructure/Brownian/IsBrownianRealOn.lean`. It is not frozen here.

- Check that each vendored name is unique in this project and in DLQG1 (rule 12). Rename on a clash, and report it.
- Do not edit the UST project.
- Report the exact files and the UST commit; the orchestrator adds the `PROVENANCE.md` rows.
- **Corollaries.**
  - Existence of four independent Brownian motions with continuous paths on one probability space: product of `wMeasure`.
    This is the non-vacuity of `lemma_3_11`'s hypotheses.
  - A planar continuous process `Z` with `Z 0 = 0` and correlation-`ρ` Gaussian fdd. This is the non-vacuity of IP1c's
    `hZ`: `Z = (W¹, ρ W¹ + √(1−ρ²) W²)`.

## Part B: the V2 identities, at the level of finite-dimensional distributions

Let `g_t` be the centred Gaussian density with variance `t`. Define `p⁰_t(x, y) := g_t(y − x) − g_t(y + x)` for
`x, y > 0` (Brownian motion killed at 0), and `q_t(x, y) := (y/x) p⁰_t(x, y)` (BES(3)).

1. **Reflection.** For BM `B` from `x > 0` (that is, `x + W`) and `τ_0` its hitting time of 0:
   `P[τ_0 > t, B_t ∈ dy] = p⁰_t(x, y) dy`. Use the strong Markov property (vendored `StrongMarkov`) at `τ_0` and the
   symmetry of the increment. Also state the version with `τ_0 > t` replaced by "`B > 0` on `[0, t]`", and the
   multi-time version: the fdd of killed BM are iterated `p⁰` kernels, by the simple Markov property at fixed times.
2. **BES(3) kernel.** For a 3-d BM `W` and `x ≥ 0`, `A^x_t := |x e₁ + W_t|` has `P[A^x_t ∈ dy] = q_t(x, y) dy` for
   `x > 0`. For `x = 0`, the density is the χ₃ law. Moreover `A^x` is Markov with kernel `q`: its fdd are iterated `q`
   kernels. Use rotation invariance of the 3-d Gaussian (vendored `Rotation.lean`) and independent increments.
3. **Doob transform, fdd form.** For `0 < t_1 < … < t_k` and bounded measurable `G`:
   `E_x[G(B_{t_1}, …, B_{t_k}) B_{t_k} 1{τ_0 > t_k}] / x = E[G(A^x_{t_1}, …, A^x_{t_k})]`. This is algebra on the
   iterated kernels from 1 and 2.
4. **Feller and entrance.** `x ↦ q_t(x, ·)` is weakly continuous on `[0, ∞)`, with `q_t(0, ·)` the χ₃ law. Hence the fdd
   of `A^x` are continuous in `x ≥ 0`.
5. **Orthogonal coordinate.** For `Y = ρ X + √(1−ρ²) W'`, with `W'` an independent BM, the weight `X_{t_k} 1{τ_0 > t_k}`
   depends on `X` only, so under the transformed law `W'` is still an independent BM. State the joint fdd identity for
   `(A, ρ A + √(1−ρ²) B)`, which is the frozen `conditionedLimitPath`.

## Material

- Mathlib's `Probability/BrownianMotion/*` (`IsBrownianReal`, `IsPreBrownianReal`), `Distributions/Gaussian*`,
  `Process/*` and `Kolmogorov`.
- The vendored files above.
- Frozen `Frozen/Diffusive/conditionedLimitPath`.
- IP1/IP1c (`Infrastructure/Walk/Donsker/*`).

## Placement, validation and ownership

- **Placement.** New files only:
  - `Infrastructure/Brownian/*.lean`, for the vendored files and the generic V2 material;
  - `Internal/Walk/Bessel*.lean`, for the instantiation to `conditionedLimitPath`, if any.
  Each file is at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/ip2/`. Another worker writes `Internal/Quadrant/InfGeod*` and
  `Internal/Anchors/lemma_3_6.lean`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when A and B1–B5 are proved, or after 4 hours, not earlier. Land A first, then B1, B2, B3, B4,
B5.

Report:
- files and signatures;
- the vendored files with their UST commit;
- the Mathlib API used;
- commands and outputs;
- axioms;
- the remaining gap.

## Hard rules (verbatim from `briefs/_hard_rules.md`)

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarBusemann/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarBusemann/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarBusemann/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check).

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.

