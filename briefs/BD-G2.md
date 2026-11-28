# Brief BD-G2 (Fable): no-leak lemma `noLeak_hat` (C3a G2)

## Goal

Prove `noLeak_hat` exactly as stated in `review/plans/bdict-interface.md` §2 (G2). It discharges the `hNL` hypothesis of
`isQMost_half_to_hat_of_noLeak` (`Internal/Section4/CompareMain.lean`) and, together with G1, `existsUnique_half_of_hat`.
The oracle (interface §5) found 0 failures in 158,753 region comparisons, and its control detects leaks.

Route (interface §2, G2, steps 1–4):
1. Barrier rewrite and the trivial cases.
2. Face case by `ReflTransGen` induction on `BetweenFacesHalf ζ₀`.
3. **FI**: faces of ζ₀ that are images are bordered only by images of ẑ-edges.
4. **CL / CL-seed**: region faces of ẑ have no external side outside q ∪ B̂. This is the core. Use
   `Quadrant/InfGeodRegion.regionFacesC_not_outer` in a bead frame of ẑ (`InfGeodFrame.exists_frame`,
   `InfGeodBetween.between_iff`, `InfGeodSides.sides_localise`), together with `BeadStageLink`, `leftBdyEdges_at_cut`,
   `rightBdyEdges_at_cut` and `seed_mem`.

The fallback, if CL resists, is in the interface: a plane Jordan argument via `jordan_ae`/`GeoCmp`.

**Dependency on G1.** Step 1 rewrites the barrier with `barrier_hat_eq`, which comes from G1 and the Core. A parallel Sonnet
worker proves that in files `BdCore*`/`BdDict*`. Until it lands, take the barrier equality as an explicit hypothesis of a
conditional helper with a distinct name, for example `noLeak_hat_of_barrier`. If `barrier_hat_eq` has landed when you finish,
also give the unconditional `noLeak_hat`.

## Placement, ownership, validation

- New files only: `BipolarBusemann/Internal/Section4/BdLeak*.lean`. Probes go in `.lake/probes/bdg2/`.
- Do not touch `BdCore*`, `BdDict*`, `Prop18B*` or the `Internal/Anchors/prop_1_8_*` providers.
- Validate with `lake build` per module, `#print axioms`, the forbidden-construct grep and `python3 -I tools/name_clash.py`.
- Disk: run `df -h ~` before builds and stop below 2 GB.
- R6 quiver hazard: distances and paths name their carrier.

## Stop condition and report

Use about 5 hours, or stop when `noLeak_hat` (or its conditional form) builds. Do not stop at a gap report. If a sub-lemma
resists, state it precisely, prove everything around it, and keep going.

Report:
- files and signatures;
- statement changes, with reasons;
- commands and outputs;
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

