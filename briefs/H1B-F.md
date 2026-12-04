# Brief H1B-F (Fable): `h1` Stage B (east-time β-gluing), then `h1`, Lemma 4.5, and the `lemma_4_7` provider

## Goal

Prove `h1`, the clause-1 hypothesis (k ≥ 0, left side) of `lemma45_of_glue_h1` in `Internal/Section4/BallDetH2SFinal.lean`.
Then prove the unconditional `lemma45` from `lemma45_of_glue_h1`, with the interface statement in
`review/plans/chain47-interface.md` §5.

If time remains, write the **`lemma_4_7` provider**:
- `Internal/Anchors/lemma_4_7.lean`, exporting `BipolarBusemann.Internal.lemma_4_7` with exactly the frozen statement.
- Assemble it from `ae_sliceG_isSome` (`SliceOuterLate`), `slices_determined` (`RigidCoreDoneMain`) and `lemma45`, following
  chain47 §6 (B9b), using `iIndepFun_of_indepFun_int_cuts` (DLQG1, allowed) or an own cut argument.
- Probe-elaborate it: a copy of the frozen anchor whose body applies the provider.

## Already done

- **Clauses 2 and 3:** `h2_of_good`, `glue3_det`.
- **Stage A of `h1`, conditional:** H1-pre's `BallDetH1A*` and `ballEq_glueA_of_root` glue Old with M̂′ along the finite
  consumed-UL interface, assuming `hall` and `hroot`. A Sonnet worker is closing those in `BallDetH1B*`; coordinate by
  reading its files when they land, and do not write them yourself.
- **East-time M̂′:** `hatMap'_eq_ballOfSub_primeE` (`BallDetH1East2`) gives M̂′ as a flagged restriction at east times.
- **Root edge:** `BallDetH1ABeta` shows β(1) = λ′₀ can occur at east times (first step `face x y` with `x ≥ 1`).
  `betaE_old_or_new` gives the root edge e₀ as old (`T.active`) or new.
- **The h2 machinery:**
  - `restrPartIso_glue2w`;
  - the laws `laws_stage`, `beta_law_*`, `BallDetH2Wrap/Sector/Adv`;
  - the chains `chainC_step`, `chainA_step`, `chain_at_stage`;
  - reach: `glued_reach_*`, `beta_index_bound`;
  - assembly: `h2_pair_iso`, `H2Good`.
- **Sector lemma:** `RigidCoreGeodSector.sector_free`, the two-seed sector lemma, which handles an external corner.

## Stage B (the new planar content)

Glue L := `ballOfSub ζ₀ (Old ∪ PrimeEdges) flags root_β`, the Stage A output, with M̂-left along β_n using
`restrPartIso_glue2w`, with C := Old ∪ PrimeEdges.

- **Vertices of β_n other than vertex 0 (root x) and vertex 1 (h = head(T.active))** are new and carry no old darts, so the
  h2 laws and chain steps apply there.
- **At x, and at h when β(1) = λ′₀,** redo the wrap, sector and adv analysis with T's old darts in the rotation orbit, using
  `sector_free` and the three-way face split `leftFaces_old_prime_hat_of`.
- **Assembly:** first Stage A, then Stage B, giving `h1_of_good` with an a.s. `H1Good` and a non-vacuity lemma.

## Placement, ownership, validation

- New files only: `BipolarBusemann/Internal/Section4/BallDetH1C*.lean` and `Lemma45Done2*.lean`; for the provider,
  `Internal/Anchors/lemma_4_7.lean` and `Internal/Section4/Lemma47Prov*.lean`.
- Probes go in `.lake/probes/h1bf/`.
- Do not touch `BallDetH1B*`.
- Validate with:
  - `lake build` per module;
  - `#print axioms`;
  - the forbidden-construct grep;
  - `python3 -I tools/name_clash.py`;
  - `df -h ~` before builds; stop below 2 GB.

## Stop condition and report

Use about 5 hours, or stop when `lemma45` builds unconditionally (and the `lemma_4_7` provider, if reached). If a sub-step
resists, state it precisely, prove the rest, and keep going.

Report:
- files and signatures;
- statement changes, with reasons;
- commands and outputs, including the probe-anchor elaboration if you reach it;
- axioms;
- remaining gaps.

## Hard rules (verbatim)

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

