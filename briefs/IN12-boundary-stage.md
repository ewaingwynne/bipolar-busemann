# Brief IN12: Lemma 2.13 boundaries, the stage-level and consumption conjuncts (packets IN1 and IN2)

## Goal

These are packets IN1 and IN2 of `review/plans/maps-side-design.md`. Read §4.1 (the frozen conjuncts), §4.2 (the a.s.
events), §4.3 (this packet) and the packet table in §6. They prove the deterministic stage facts and the consumption facts
behind the frozen anchor `lemma_2_13_boundaries` (`BipolarBusemann/Frozen/Anchors/lemma_2_13_boundaries.lean`).

The conjuncts covered here are (B1), (B2), (B3), (R1), (R2), (U1), (U2), (L1), (L2), (E1) and (E2).

The remaining conjuncts are (U3), (R3), (L3), (B4) and (E3), the β identification. Packets IN3 and IN4 do them later.
Do **not** write the provider yet. Your output is a set of named lemmas, each with exactly the statement of its conjunct
(for every `n`, and a.s. where the conjunct needs it). IN4 will assemble the provider from them.

## Proved material (committed; read the signatures)

- **KMSW** (`Internal/KMSW/*`):
  - `lemma_2_7_mono`, `lemma_2_7_mono_LL`, `lemma_2_7_mono_LR` (`Main.lean`, `Props.lean`);
  - `lemma_2_7_lengths_list` (`Lengths.lean`): `|LL| = −min L`, `|LR| = 1 − min R`, `|UL| = L − min L + 1`,
    `|UR| = R − min R`;
  - `kmap_missing_iff` (`KMapPlanar.lean`): the missing edges are `UR ∪ LL`;
  - `Good`, `KState.good_stageN`, `inv_stageN`.
- **LL-B1** (`Internal/Infinite/*`):
  - `Emb`, `Emb.run` (`EmbRun.lean`): stage `n` of `ζ` embeds in stage `δ + n` of a shifted `ζ'`, with
    `π (lamId ζ t) = lamId ζ' (δ+t)`;
  - `embed_run`, `glue_mono` (`GlueMono.lean`);
  - `edgeTime_mono`, `selTime_*` (`StageSel.lean`);
  - `lamId`, `present_is_lam`, `step_new_present_active` (`LamId.lean`).
- **LL-B3b** (`Internal/LocalLimit/ExhaustOsc.lean`): `OscZ`, `ae_oscZ W : ∀ᵐ ξ ∂W.lawZ, OscZ ξ` (forward and backward
  minima of `L` and `R` are unbounded below).
- **Frozen**: `Frozen/Infinite/{stage,lamId,planeEdgeTime,urTimes,ulTimes,lrTimes,betaL,betaR,evLim,...}`.

## Deliverables (names indicative; rule 12)

1. **IN1-a.**
   - (B1) and (R1) follow from `lemma_2_7_mono`.
   - (B2): `LL` consists of missing edges (`kmap_missing_iff`), and edge `lamId (shiftSeq ξ n) 0` is present in every
     stage.
   - (L2) and (R2): the active edge `λ_n` is `UL.last` and `LR.head`.
2. **IN1-b (time transport).** For `a' ≤ a ≤ n`, take `Emb (stage ξ a k) (stage ξ a' (k + δ))` with `δ = (a − a').toNat`.
   Prove `planeEdgeTime ξ a' (k+δ) (π e) = planeEdgeTime ξ a k e`.
   - Then `UL = P ++ UL_small.map π` gives (L1), and `UR = UR_small.map π ++ Q` gives (U1).
   - (U2): an edge missing at stage `n − a` has activation index greater than `n − a`.
   - Check that `evLim` commutes with `π` (`edgeTime_mono`).
3. **IN2 (consumption).**
   - `UR` evolves by east steps (pop the head when `UR ≠ []`, which becomes the new active edge) and by face steps
     (prepend new ids).
   - Hence the edge at depth `p` of `UR(stage ξ a (n−a))` is popped at the first `k > n` with
     `min_{n ≤ i ≤ k}(R(i) − R(n)) = −(p+1)`. Its time is that `k`.
   - Under `OscZ` that time is finite, which gives (E1).
   - (B3) and (E2): `|LL| = −min_{[n, n+j]} L → ∞` under `OscZ`, and `LL` only grows as a suffix.
4. **A.s. packaging.** For each covered conjunct, give one lemma with its exact frozen text: deterministic, or
   `∀ᵐ ξ ∂W.lawZ, ∀ n, …` via `ae_oscZ`. Also give a combined lemma `lemma_2_13_boundaries_partial` that bundles them, so
   that IN4's assembly is mechanical.

## Before writing Lean

Check the index conventions numerically with `tools/ref/kmsw.py` (read-only; copy it into `.lake/probes/in12/` if you need
to change it). In particular, check the depth-to-pop-time formula of IN2 and the time transport of IN1-b on random walks,
and report the counts.

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Internal/Boundary/{Stage,Times,Consume}*.lean`, each at most 1500 lines,
  with module headers. Do not touch the provider stub `Internal/Anchors/lemma_2_13_boundaries.lean`.
- **Imports.** Sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or another provider.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs;
  - a probe checking that each conjunct lemma's statement matches the anchor's conjunct exactly (for example, `exact` it
    into a copy of the conjunct).

## Disk

The disk is shared and has about 6 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/in12/`.

## Ownership

ONLY new files `Internal/Boundary/{Stage,Times,Consume}*.lean` and `.lake/probes/in12/`. Another worker writes
`Internal/Quadrant/BeadLink*`, `Internal/Quadrant/BeadRestrict*` and `Internal/Anchors/lemma_3_14.lean`.

## Stop condition and report

Stop when 1–4 are proved, or after 4 hours. Partial landings are useful in the order IN1-a, IN1-b, IN2.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- any conjunct whose frozen text looked wrong.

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

