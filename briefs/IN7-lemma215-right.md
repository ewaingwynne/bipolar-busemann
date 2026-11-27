# Brief IN7: Lemma 2.15, right case (rightmost paths exist and merge), provider of `lemma_2_15_right`

## Goal

This is packet IN7 of `review/plans/maps-side-design.md`. Read §5.1 (RO, the reduction to `σ = true`, MG-a, MG-b) and the
packet table in §6. Prove the frozen anchor `lemma_2_15_right` (`BipolarBusemann/Frozen/Anchors/lemma_2_15_right.lean`)
in its provider:
- module `BipolarBusemann.Internal.Anchors.lemma_2_15_right`;
- export `BipolarBusemann.Internal.lemma_2_15_right`, with exactly the anchor's statement.

The statement: a.s., for all `p q : ℤ × Bool`, the rightmost directed paths `rightPathPlane ξ · p` and
`rightPathPlane ξ · q` are defined forever and eventually coincide up to an index shift.

## Proved material (committed; read the signatures)

- **`lemma_2_13_boundaries` is SEALED.** Its provider chain `Internal/Boundary/*` gives:
  - `betaR_ur` (`betaR n (k+1)` is the activation time of `UR[k]` of `stage ξ a (n−a)`, `a ≪ 0`);
  - `bdy_U3`, `bdy_E1`;
  - `ur_track` (consumption of `UR`), `ur_hit`, `urT`, `urT_prefix`, `urT_eventually`;
  - `rightOutPlane_zero`, `rightOutPlane_next`, `rightPathPlane_succ'`, `evLim_selTime_rightOut_ur`;
  - the KR invariant `RQ`, with `rightOut_after_activation`;
  - `emb_run_coherent`.
- **IN56** (if landed; check `git log`): the time dictionary and straddle lemmas in `Internal/Boundary/{TD,FaceEx,Straddle}*`.
  Use them if they are committed; do not depend on uncommitted files.
- **LL-B1** (`Internal/Infinite/*`): `Emb`, `Loc`, `Loc.rightOut_eq` (`LocalOut.lean`), `selTime_*`, `lamId`, and
  `rightOutPlane_eq_of_interior` if present (grep for it).
- **Prop 2.11 limit properties** (sealed `prop_2_11_limit_properties`; chain `Internal/LocalLimit/Props*`):
  `PropsInOut.lean` already handles out/in edges at interior vertices (`IntV.present`). Read it before writing RO;
  RO may be mostly there.
- **LL-B3b**: `VertexExh`, `ae_vertexExh`, `OscZ`, `ae_oscZ`.
- **Face shape** (`Internal/Maps/FaceShape*`): `vertex_shape`, `FaceShape.card_changes`; IN34's `FaceShape.two_ft_eq`
  (`Boundary/SelLShape.lean`) is the in-block analogue of what RO needs for out-blocks.

## Deliverables (names indicative; rule 12)

1. **RO (existence).** Under `VertexExh`, for every `(t, σ)`, `rightOutPlane ξ t σ = some t'`, with `t' > t` when `σ = true`.
   The out-darts at an interior vertex are non-empty and contiguous, so exactly one has a non-outgoing right neighbour.
   Hence `rightPathPlane ξ n p` is `some` for all `n`, with strictly increasing times.
2. **Reduction to `σ = true`.** `rightPathPlane ξ (n+1) (j, false) = rightPathPlane ξ n (t₀, true)`.
3. **MG-a.** For `i < j`, `range (betaR i ·) Δ range (betaR j ·)` is finite. Use the list identity
   `UR(stage a (j−a)) = X ++ drop q UR(stage a (i−a))` together with (U3) and (E1).
4. **MG-b.** Two strictly increasing sequences whose ranges have finite symmetric difference have a common tail up to a
   shift. This gives `∃ s t, ∀ n, …`.
5. **Provider.** One a.s. event for all `(p, q)` (`VertexExh ∩ OscZ`).

## Before writing Lean

The design reports N3: merging is stable for T = 300 and 900 in 40/40 windows. Re-check RO at interior vertices and the
finite-difference claim of MG-a with `tools/ref/kmsw.py` or `tools/ref/locallimit.py` (read-only; copy them into
`.lake/probes/in7/` to modify). Report the counts.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Boundary/{RightOut,Merge}*.lean`, each at most 1500 lines, with module
    headers.
  - The provider stub `Internal/Anchors/lemma_2_15_right.lean` is the ONLY existing file you may edit.
- **Imports.** Sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or another provider
  (in particular not `lemma_2_13_submap`'s provider).
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_2_15_right W` elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 4 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/in7/`.

## Ownership

ONLY new files `Internal/Boundary/{RightOut,Merge}*.lean`, the stub `Internal/Anchors/lemma_2_15_right.lean`, and
`.lake/probes/in7/`. Other workers are writing:
- `Internal/Boundary/{TD,FaceEx,Straddle,Submap}*` and `Internal/Anchors/lemma_2_13_submap.lean`;
- `Internal/Quadrant/FinGeod*`.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land in the order RO, reduction,
MG-a, MG-b, provider.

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

