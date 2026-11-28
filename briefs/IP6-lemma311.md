# Brief IP6: provider of `lemma_3_11`: removing the measurability hypothesis (packet IP6)

## Situation

IP1–IP5 are committed. `BipolarBusemann.Internal.Walk.lemma_3_11_core` (`Internal/Walk/CondIdentTransfer.lean`) is the
frozen `lemma_3_11` statement plus one extra hypothesis, `hm : ∀ j t, Measurable (B j t)`. The anchor gives:
- `hB : ∀ i, IsBrownianReal (B i) P`, under which each `B i t` is only `AEMeasurable`;
- `hcont : ∀ i ω, Continuous fun t => B i t ω`;
- `hind : iIndepFun (fun i ω t => B i t ω) P`.

Write the provider `Internal/Anchors/lemma_3_11.lean`, exporting `BipolarBusemann.Internal.lemma_3_11` with exactly the
frozen anchor's statement, by removing `hm`.

## The reduction (suggested)

1. **A measurable modification.** For each `i` and each rational `q ≥ 0`, choose a measurable `B'_{i,q}` equal to
   `B i q` a.e. (`AEMeasurable.mk`). The set where `B i q ≠ B'_{i,q}` for some `(i, q)` is null. Let `G₀` be a
   measurable co-null set avoiding it (`toMeasurable` of the bad set, complemented).
2. Define `B'' i t ω := if ω ∈ G₀ then B i t ω else 0`. Then:
   - `B''` has continuous paths for every `ω`;
   - `B'' i q = 1_{G₀} · B'_{i,q}` is measurable for rational `q`;
   - for real `t`, `B'' i t` is the pointwise limit along rationals `q_n → t`, by continuity, hence measurable;
   - `B'' = B` on `G₀`, for all `i` and `t` simultaneously.
3. **Transfer the hypotheses.** `IsBrownianReal (B'' i) P` holds, since a process a.e. equal on a co-null set common to
   all times has the same finite-dimensional laws. Continuity holds everywhere. `iIndepFun` transfers, since the
   path-valued maps are a.e. equal.
4. **Transfer the conclusion.** The limit `ω ↦ ofFun (conditionedLimitPath ρ B ω)` equals the `B''` version on `G₀`.
   `TendstoInDistribution` with an a.e.-equal limit is the same statement; find the Mathlib congruence lemma, e.g.
   `TendstoInDistribution.congr` or an a.e.-limit version, or prove it from the definition, which only involves the
   law of the limit.
5. **Assemble.** `exact lemma_3_11_core … (hm := …)` for `B''`, then transfer back.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Walk/Lemma311*.lean`. The provider stub `Internal/Anchors/lemma_3_11.lean` is
  the only existing file you may edit.
- **Validation.**
  - `lake build` of the module and the provider;
  - a probe copy of the frozen anchor whose body is
    `Internal.lemma_3_11 W μ hμ P B hB hcont hind` (check the binder names) elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/ip6/`. Another worker writes `Internal/Quadrant/Prop37*` and
  `Internal/Anchors/prop_3_7.lean`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Stop when the provider is proved, or after 3 hours. Report:
- files and signatures;
- commands and outputs;
- axioms;
- any gap.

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

