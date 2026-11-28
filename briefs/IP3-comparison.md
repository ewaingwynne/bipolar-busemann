# Brief IP3: V3 comparison: the conditioned walk started at x_n ≈ y√n converges to the BES(3)-type limit (packet IP3; Lemma 3.11 step V3)

## Goal

This is packet IP3 of `review/plans/fluctuation-design.md`. Read §6, step V3 and the route; §7, the Part V packets; and
§2/§3 for F5(e) (`U(x) ~ c_U x`) and (3.4). The statement to prove is V3, as follows.

Let `x_n/√n → y > 0`. Let `P̂_{x_n}` be the conditioned walk (`Infrastructure/Walk/CondWalk/*`: `Phat … x`, the
h-transform by `U`). The rescaled path `t ↦ n^{-1/2}(L̂_{⌊nt⌋}/σ_L, R̂_{⌊nt⌋}/σ_R)` then converges in finite-dimensional
distributions to `(A^y, ρ A^y + √(1−ρ²) B)`, where `A^y` is BES(3) from `y`. This should be locally uniform in `y` on
compacts of `(0, ∞)`. Prove it as a sequence statement: for every `x_n` with `x_n/√n → y`.

### Route (design)

By (3.4), `E^_{x_n}[G(path)] = E_{x_n}[G(path) U(L_{tn}) 1{T > tn}] / U(x_n)`, the free walk with the h-weight.
- **Free walk:** IP1/IP1c give weak convergence of the free path, started at `x_n` after a shift.
- **Continuity:** the functional `ω ↦ G(ω) ω(t) 1{inf_{[0,t]} ω₁ > 0} / y` is continuous for Brownian-a.e. path (the
  boundary `{inf = 0}` is null for BM started at `y > 0`).
- **Normalisation:** `U(L)/√n → c_U L/√n`, by F5(e) (`Infrastructure/Walk/Fluct/*`, the renewal-function asymptotics).
- **Uniform integrability:** from `U(z) ≤ z + 1` and `E L_{tn}² ≤ C n`.
- **Limit:** the result is `E_y[G(X) X_t 1{τ_0 > t}]/y` for the free Brownian pair. That equals
  `E[G(A^y, ρ A^y + √(1−ρ²) B)]` by IP2's `doob_fdd` / `orthogonal_doob_fdd`.

## Material (committed)

- **IP1/IP1c** (`Infrastructure/Walk/Donsker/*`, `Internal/Walk/Donsker*`): fdd convergence, `polyWalk`,
  `tendstoInDistribution_polyWalk`.
- **IP2** (`Infrastructure/Brownian/*`, `Internal/Walk/BesselConditioned.lean`): `doob_fdd`, `orthogonal_doob_fdd`,
  `killed_fdd`, `besKernel_feller`, `exists_four_independent_bm`, `conditionedLimitPath_fdd`.
- **Conditioned walk** (`Infrastructure/Walk/CondWalk/*`): `Phat`, `Phat_cyl`, `prefixDens`, `Phat_inter_Fnn`.
- **Fluct** (`Infrastructure/Walk/Fluct/*`): `renewalU`, F5 bounds and asymptotics (find the `U(x)/x → c_U` lemma; if
  only bounds exist, report what is missing).
- **Frozen:** `Frozen/Diffusive/*`, `Frozen/Walk/*`, and the `lemma_3_11` anchor statement.

## Deliverables

1. The weak-continuity lemma for the killed functional at BM-a.e. paths.
2. Uniform integrability of `U(L_{tn})/√n` under the free walk started at `x_n`.
3. **V3 at the fdd level:** for bounded continuous `G` of finitely many times,
   `E^_{x_n}[G(path at t_1..t_k)] → E[G(conditioned limit from y at t_1..t_k)]`.
4. Local uniformity in `y` on compacts of `(0, ∞)`, as the sequence form above.

## Placement, validation and ownership

- **Placement.** New files only, under `Infrastructure/Walk/Cond/` (generic) or `Internal/Walk/Comparison*.lean`.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/ip3/`. Another worker writes `Internal/Quadrant/Prop37*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–4 are proved, or after 4 hours, not earlier.

Report:
- files and signatures;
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

