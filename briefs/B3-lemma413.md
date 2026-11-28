# Brief B3: Lemma 4.13, KMSW side: M̂_{0,∞} is built from the walk Ẑ (packet B3; S51.4; BR2)

## Goal

This is packet B3 of `review/plans/section34-design.md`. Read §5.2 (row S51.4, and BR1/BR2 in §3, around L84), §8.1,
and risk 2 in §10. The source is paper Lemma 4.13 with its properties 1–4 and the formulas (4.7)–(4.12)
(`source/paper.txt`; search "Lemma 4.13", and check against the PDF), together with the definitions of `N_k^L`, `N_k^R`
and `Ẑ`.

**S4-P3:** property 2 needs the correct reason. Every edge of the path is the leftmost out-edge of its tail, because the
face `F_k` lies immediately to its left. **Take (4.7) literally**, with `≤` and `R(N_k^L − 1) − 1`. The negative controls
give 4427 and 1371 mismatches otherwise.

The statement to prove, BR2: a.s. `hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))` in `Option LocalMap`.
Keep the edge dictionary `i ↦ j_i` as data: the `i`-th edge of `M(Ẑ)` is `λ_{j_i}`. Read the frozen `hatMap`, `Zhat`
and `ballOfHalf`.

## Steps (S51.4)

1. **Finiteness.** A.s. all `N_k^L` and `N_k^R` are finite (zero mean, non-degenerate: `ae_oscZ` for `L` and for `−R`).
2. **Properties 1–4, by joint induction on stage maps.**
   - Edges `λ_j` with `N_k^R ≤ j ≤ N_k^L − 1` lie weakly right of `β_0^L ∪ β_0`.
   - The UL boundary of `M_{N_k^R, N_k^L − 1}` is part of `β_0`.
   - Edges with `N_k^L ≤ j ≤ N_{k+1}^R − 1` lie weakly left.
   - `ξ_{N_{k+1}^R} = (1, −1)`.
3. **Partition of times.** `S_1 ∪ S_2 = E(M_{0,∞})`, and `E(M̂) = S_1`-edges.
4. **Identification.** `M̂_{0,∞} = KMSW(Ẑ)` as rotation systems, with the edge dictionary. This gives BR2.

## Material (committed)

- **B1** (`Internal/Section4/Lemma43*`): `τ_k`, ladder times.
- **B2** (`Internal/Section4/{Beta*,Lemma42*}`):
  - `section412`: `β_0` is the leftmost-out iteration with times `≥ 0`, the flags, and no missing hat edges;
  - `ring_exists`, `ring_out`, `ring_const`;
  - `lemma42_second_of_jordan` (conditional; another worker, B2b, is proving the Jordan fact; do not depend on it unless
    it lands).
- **B2-pre** (`Internal/Section4/BetaL*`).
- **Sealed Lemma 2.13 (both halves) and 2.15 (both cases)**, with their chains `Internal/Boundary/*`: `straddle_iff`,
  `time_dictionary`, the face sets, `betaR_ur`, `betaL_ul`.
- **LL-B1** (`Internal/Infinite/*`): `Emb`, `selTime_*`, `glue_mono`. **LL-B3b:** `ae_oscZ`, `VertexExh`.
- **KMSW** (`Internal/KMSW/*`): `lemma_2_7_*`, `Good`, `kmap`. **Ball machinery** (`Internal/LocalLimit/Ball*`).

## Before writing Lean

Run `python3 -I tools/ref/quadrant.py lemma413` (149,385 edge identifications, 0 mismatches) and port your exact
induction invariant to a copy in `.lake/probes/b3/`. Report the counts.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/Lemma413*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b3/`. Another worker writes `Internal/Section4/{Jordan,Lemma42,HatBridge}*`.
  Do not create files with those prefixes.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–4 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3, 4.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the oracle counts;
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

