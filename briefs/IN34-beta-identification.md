# Brief IN34: Lemma 2.13 boundaries, the β identification (packets IN3 and IN4), and the provider of `lemma_2_13_boundaries`

## Goal

This brief covers packets IN3 and IN4 of `review/plans/maps-side-design.md`. Read §4.1 (the frozen conjuncts), §4.4 (this
packet: KR, KL, the IN4 sets), §6 (the packet table) and risk 5 in §7.

The goal is the remaining five conjuncts (U3), (R3), (L3), (B4) and (E3) of the frozen anchor `lemma_2_13_boundaries`
(`BipolarBusemann/Frozen/Anchors/lemma_2_13_boundaries.lean`), and then its provider. The provider is
- module `BipolarBusemann.Internal.Anchors.lemma_2_13_boundaries`;
- export `BipolarBusemann.Internal.lemma_2_13_boundaries`, with exactly the anchor's statement.

IN12 (commit bb5fd8a) proved the other eleven conjuncts. They are bundled as `lemma_2_13_boundaries_partial W`
(`Internal/Boundary/ConsumePartial.lean`), with each conjunct's exact frozen text. IN12's statement-match probe showed that
the anchor follows by one `filter_upwards [lemma_2_13_boundaries_partial W, rest]` and an anonymous constructor, once
`rest` supplies the five missing conjuncts.

## Proved material (committed; read the signatures)

- **IN12** (`Internal/Boundary/*`):
  - `bdy_*` lemmas;
  - `emb_run_coherent` and `emb_lamId_eq` (a coherent embedding family along `Emb.run`, for every `i` whose edge exists at
    the target stage);
  - `planeEdgeTime_of_some`, `exists_of_planeEdgeTime`, `eventually_of_evLim_eq_some`;
  - `ur_track` (consumption of `UR`), `exists_ge_le`;
  - the a.s. versions via `ae_oscZ`.
- **LL-B1** (`Internal/Infinite/*`):
  - `Emb`, `Emb.run`, `Loc`, `Loc.phi_transport`;
  - `Loc.rightOut_eq` (`LocalOut.lean`; rightOut/leftIn at interior vertices);
  - `selTime_*`, `edgeTime_mono`, `lamId`, `present_is_lam`, `step_new_present_active`.
- **KMSW** (`Internal/KMSW/*`):
  - `Good`, `inv_stageN`, `KState.good_stageN`;
  - `lemma_2_7_*` (mono, lengths, sources, sinks);
  - the `Geo`/`Inv` invariants (`Internal/KMSW/Geo*`, `Inv*`): `UL·UR` is the outer path from source to sink, called
    `QPaths` in the design; G78b used `Geo.ex`, `Inv.L0`, `Inv.snk_pres`;
  - frozen `KState.faceCycle`, with `mem_faceCycle_iff` (`GeoConn.lean`) and `face_not_outer` (`GlueStepBase.lean`).
- **Face shape** (`Internal/Maps/FaceShape*`): `vertex_shape`, `edgeInv_face_shape`.
- **LL-T1** (`Internal/Transport/Rule*`): `RulePhi.lean` (`rl_phi?_stepFace_old`, `rl_phi?_stepEast_nil_old`: which `phi`
  values a step changes) and `rules_stage`. These are useful for KR (ii) and KL.
- **G01** (`Internal/Quadrant/Structure*`): one-sided analogues for the quadrant walk. `UL_last_active` and the `CutInv`
  invariants are templates.
- **Frozen**: `Frozen/Infinite/{betaL,betaR,urTimes,ulTimes,lrTimes,rightOutPlane,leftInPlane,planeLim,planeEdgeTime,stage,lamId,evLim,evLimBot}`,
  and `KState.rightOut` / `KState.leftIn` (with their `isRightOut` / `isLeftIn` tests).

## Deliverables (names indicative; rule 12)

1. **IN3 KR (right selector at `UR` vertices).** Let `s = stage ξ a (n−a)`, let `UR(s) = e₀, e₁, …`, and let
   `v_k := tail e_k`.
   - (i) In every later stage, no present outgoing dart at `v_k` exists before `e_k` is activated.
   - (ii) From activation on, `KState.rightOut s' v_k = some e_k`. The corner is the reverse dart of the previous
     left-boundary edge of the face that created `e_k`.
   - (iii) Hence `rightOutPlane ξ t true = some (time e_k)`, and by induction
     `betaR ξ n (k+1) = some (time e_k)` for `a ≪ 0`.
2. **IN3 KL (left selector at `UL` vertices).** Write `UL(s) = …, f₂, f₁, λ_n` and `u_k := tail f_k`. The incoming darts at
   `u_k` do not change after time `n`, and `isLeftIn (2 f_{k+1} + 1)`. Hence
   `leftInPlane ξ (time f_k) false = some (time f_{k+1})` and `betaL ξ n k = time(UL.reverse[k])` for `a` small. This is
   (E3).
3. **IN4 sets.**
   - (U3) `⋃_a urTimes = {betaR n k}`: ⊇ by KR; ⊆ by the Emb prefix property.
   - (R3) the edges of `LR(m_{n,j})` after `λ_n` are the popped heads of `UR(stage a (n−a))`, so
     `⋃_j lrTimes ξ n j = {n} ∪ βR` (`|LR| = 1 − min R`, `OscZ`).
   - (L3) by the same union argument as KL.
   - (B4) from KL for every `k`, using `|UL(m_{a,n})| ≥ k+1` for `a ≪ 0` (the backward minimum in `OscZ`).
4. **Provider.** Replace the body of the stub `Internal/Anchors/lemma_2_13_boundaries.lean` by the assembly from
   `lemma_2_13_boundaries_partial` and 1–3.

## Before writing Lean

Check KR (ii) and KL with `tools/ref/kmsw.py` (read-only; copy it into `.lake/probes/in34/` if you need to change it).
Check that the `rightOut` / `leftIn` selection at the boundary vertices equals the claimed edge in every later stage of the
window, on a few hundred random walks. The design reports N5 evidence: 487 + 463 edges at interior vertices. Report the
counts, including boundary-vertex cases.

## Placement and validation

- **Placement.**
  - New modules go in `BipolarBusemann/Internal/Boundary/{SelR,SelL,Beta,Assemble}*.lean`, each at most 1500 lines, with
    module headers.
  - The provider stub `Internal/Anchors/lemma_2_13_boundaries.lean` is the ONLY existing file you may edit; replace its
    body.
  - Do not edit IN12's committed `Boundary` files; import them.
- **Imports.** Sealed anchors and provider chains are allowed. Never import a DRAFT_SORRY anchor or another provider.
- **Validation.**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_2_13_boundaries W` elaborates;
  - `#print axioms` for every new public theorem and for the provider;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 6 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/in34/`.

## Ownership

ONLY new files `Internal/Boundary/{SelR,SelL,Beta,Assemble}*.lean`, the stub `Internal/Anchors/lemma_2_13_boundaries.lean`,
and `.lake/probes/in34/`. Other workers are writing:
- `Internal/Quadrant/BeadLink*`, `Internal/Quadrant/BeadRestrict*` and `Internal/Anchors/lemma_3_14.lean`;
- `Internal/Quadrant/Regen*`.

## Stop condition and report

Use the full budget: stop when the provider is proved, or after 4 hours, not earlier. Land in the order KR, KL (E3), U3,
R3, L3, B4, provider.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the oracle counts;
- any conjunct whose frozen text looked wrong (stop and report rather than prove a variant).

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

