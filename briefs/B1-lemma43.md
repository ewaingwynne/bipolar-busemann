# Brief B1: Lemma 4.3: the times τ_k, ladder epochs, and the boundary-vertex dictionary (packet B1; S41.1)

## Goal

This is packet B1 of `review/plans/section34-design.md`. Read §5.1 (row S41.1) and the B1 row of the packet table in §8.1.
Read paper Lemma 4.3 and its proof (`source/paper.txt:L2236-2330`; check formulas against the PDF), and the definition of
`x_k` (L372–L381).

Lemma 4.3 is not an anchor. Every §4 packet consumes it: B2 (Lemma 4.2), B3 (Lemma 4.13), B5 and B6 (Prop 4.1, Thm 1.6),
and the transport LL-T5/T6. G2-style regeneration at `τ_k` needs the stopping-time property.

Work with `ζ := shiftSeq ξ 0` and the frozen one-sided objects: `xk`, `xEast`, `xWest`, `EastOut`, `WestOut`, `eastVtx`,
`westVtx`, `tauK`, `ladderT`, `descTime`, `endId`, `lamId`. Also use the plane objects `betaR ξ 0`, `betaL ξ 0`.

## Deliverables (names indicative; rule 12)

1. **Existence.** A.s. under `W.lawZ`, `xk (shiftSeq ξ 0) k = some _` for every `k ∈ ℤ`. This is used by `thm_1_6`
   conjunct 1 (AUTO-8). Chain vertices without an outgoing edge are skipped (AUTO-3/S1-P8); `Nat.count` pins the index.
2. **Left half (`k ≥ 0`).** A.s. `tauK ζ (−k) = ladderT ζ k`, together with the paper's stronger induction statement:
   `τ_{−k} = T_k` is the first time `x_{−k} ∈ V(M_{0,τ_{−k}})`.
   - `x_{−k−1}` is the west end, the `UL` vertex that receives `λ_{T_{k+1}}`. The paper's proof uses Lemma 2.7(1) and
     Lemma 2.13 (`β_0^L` is the increasing limit of `∂^L M_{0,j}`).
   - Lower-left vertices without an out-edge are skipped, via `xWest` and `Nat.count`.
3. **Right half (`k ≥ 0`).** A.s. `tauK ζ k = inf {n ≥ 0 : R(n) = −k}` and `λ_{τ_k} = β_0^R(k)`. Use the paper's
   indexing, and check it against `betaR ξ 0` and `rightBdyEdges`/`lrEntry`.
4. **Stopping times.** Each `τ_k` (as a `ℕ∞`-valued function of `ζ`) is an `IsCoordStoppingTime`
   (`Infrastructure/Walk/StrongMarkov.lean`). For `τ_{−k}` this goes through `ladderT`, and for `τ_k` through the hitting
   time of `R`.

## Proved material (committed; read the signatures)

- **Sealed `lemma_2_13_boundaries` and `lemma_2_13_submap`**, with their chains `Internal/Boundary/*`:
  - `betaR_ur`, `betaL_ul`, `bdy_*`, `lr_hit`, `ur_hit`, `ur_track`;
  - `straddle_iff`, `betaL_lt`, `betaR_gt`;
  - the KR/KL selectors.
- **Sealed `lemma_2_15_right`** (`Internal/Boundary/{RightOut,Merge}*`).
- **KMSW** `lemma_2_7_*` (lengths, mono, sources/sinks); **LL-B1** `lamId`, `present_is_lam`, `Emb`; **LL-B3b** `OscZ`,
  `ae_oscZ`, `VertexExh`.
- **Quadrant** (`Internal/Quadrant/StructureBdy.lean`): `leftBdy_stage`, `rightBdy_stage`, `LR_length_stageN`. These are
  the one-sided boundary dictionaries, which may be reusable.
- **G2** (`Internal/Quadrant/Regen*`): the pattern for cut times via `Nat.nth` and `Nat.count`.
- **Walk**: `Infrastructure/Walk/StrongMarkov.lean` (`IsCoordStoppingTime`, `DepsBelow`), `Infrastructure/Walk/Fluct/*`
  (ladder epochs, recurrence).

## Before writing Lean

The design reports the oracle `python3 -I tools/ref/quadrant.py lemma43` at 38,494 checks. Run it (read-only) and port
your exact Lean definitions of the dictionary to a copy in `.lake/probes/b1/`. Report the counts.

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Internal/Section4/Lemma43*.lean`, each at most 1500 lines, with
  module headers. There is no anchor and no provider stub to edit.
- **Imports.** Sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or its provider.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 4 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/b1/`.

## Ownership

ONLY new files `Internal/Section4/Lemma43*.lean` and `.lake/probes/b1/`. Another worker writes `Internal/Quadrant/FinGeod*`.

## Stop condition and report

Use the full budget: stop when 1–4 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3, 4.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- any remaining gap.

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

