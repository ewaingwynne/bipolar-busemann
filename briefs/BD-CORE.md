# Brief BD-CORE: selector dictionary M̂ ↔ M_{0,∞} (N1, N2, Core) and its consumers G1, Z, LB, `prop_1_8_exists_z`, `prop_1_8_law_z`

## Goal

Implement `review/plans/bdict-interface.md` §1–§3 with the statements given there, in this order:
1. **N1**: half-plane selector equals plane selector, with no definedness hypothesis.
2. **N2**: quadrant selector equals the M_{n,∞} selector, via stage-level first return (`StageMatch`, `DictB`).
   N1 and N2 are independent; if one stalls, do the other.
3. **Core**: compose N1 at shifts n and 0 with N2; include `ae_hat_hasOut` and `leftVtx_hat_half`.
4. **G1**: `barrier_hat_eq`, which discharges `hB` in `CompareMain`.
5. **Z**: `prop18_z_unconditional`, then the provider `Internal/Anchors/prop_1_8_exists_z.lean` via
   `ae_prop18_z_of_exists` (`Prop18YZ.lean`).
6. **LB**: `ae_lb_z`, then the provider `Internal/Anchors/prop_1_8_law_z.lean` (interface §3: uniqueness
   `qb_isBusemann_unique`, `hat_isBusemann_half0`, `law_hat_tau (-1)`).

Each provider must export `BipolarBusemann.Internal.<anchor>` with exactly the frozen statement. Probe a copy of each frozen
anchor with its body replaced by the provider application in `.lake/probes/bdcore/`.

A parallel Fable worker proves G2 (`noLeak_hat`) in `BdLeak*` and consumes your `barrier_hat_eq`. Keep that statement exactly as
in the interface, or report the exact change.

## Placement, ownership, validation

- New files only: `BipolarBusemann/Internal/Section4/BdCore*.lean` (N1, N2, Core) and `BdDict*.lean` (G1, Z, LB), plus the two
  provider stubs. Probes go in `.lake/probes/bdcore/`.
- Do not touch `BdLeak*`.
- Validate with `lake build` per module, `#print axioms`, the forbidden-construct grep and `python3 -I tools/name_clash.py`.
- Disk: run `df -h ~` before builds and stop below 2 GB.
- R6 quiver hazard applies.

## Stop condition and report

Use about 4 hours, or stop when the two providers build. Land each piece as a building file, and do not stop at a gap report.

Report:
- files and signatures;
- statement changes;
- commands and outputs, including the probe-anchor elaborations;
- axioms;
- gaps.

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

