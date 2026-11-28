# Brief C47 packet (generic): one packet of `review/plans/chain47-interface.md`

## Goal

The launch prompt names one packet (or sub-packet) of `review/plans/chain47-interface.md`: B8a-1, B8a-2, B8b, C3b-rigid,
C3b-factor, B9a, B9b or B10a. Read the interface in full, including §0 (findings), §1 (what each consumer needs from C3a), your
packet's section, §8 (risks) and §9 (order). Then read `review/plans/prop41-design.md` §3.8 and §4.2 for background.

Prove your packet's outputs with the interface's exact statements, which are all probed. If a statement is false or unprovable
as written, find the correct form. Check it with a finite probe if possible (`tools/ref/`, `tools/ref/oracles/`). Report the exact
change and why, because consumers depend on it.

**Provider packets.** B9b writes the `lemma_4_7` provider; B10a writes the `thm_1_7_i` and `thm_1_7_ii` providers. For these:
- write `Internal/Anchors/<anchor>.lean`, exporting `BipolarBusemann.Internal.<anchor>` with exactly the frozen statement;
- probe a copy of the frozen anchor whose body is the provider application, and check it elaborates.

## Conventions

- **R6 quiver hazard.** Name the carrier of every distance or path (`XDPKind.dist (V := HalfPlane ζ)`, `fin? (V := …)`).
  Check new public statements with `pp.explicit`.
- **F2.** `IsBusemann` is vacuous without an admissible sequence. Prove admissible sequences; never assume them.
- **AUTO-29.** The no-leak lemma needs `BeadGood ẑ`, which holds a.s. by `ae_beadGood_hat_*`.
- **C3a exports.** These come from `BdCore*`/`BdDict*`/`BdLeak*`: `barrier_hat_eq`, `noLeak_hat`, `ae_existsUnique_reach`,
  `ae_existsUnique_xk`/`yk`. If one has not landed yet, state the dependent result as a conditional helper with a distinct name
  that takes it as a hypothesis, and say so in your report.

## Placement, validation and ownership

- **Files.** Create new files only, under `Internal/Section4/`, with the interface's file names. Use these prefixes:
  - B8a → `Coal*`
  - B8b → `Lemma48*` and `Slice{Region,Class}*`
  - C3b → `Slice{Rigid,Factor,Meas}*`
  - B9a → `Lemma45*`
  - B10a → `Thm17i*`
  Each file is at most 1500 lines. Probes go in `.lake/probes/<packet>/`.
- **Validation.**
  - `lake build` per module.
  - `#print axioms`.
  - The forbidden-construct grep.
  - `python3 -I tools/name_clash.py`, which checks untracked files against all committed ones.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.
- **Ownership.** Touch only your packet's files. The launch prompt names the other worker's prefixes.

## Stop condition and report

Use the full budget, about 4 hours: stop when your packet is proved, not earlier. Land each finished piece as a building file as
you go, and do not stop at a gap report. If a sub-lemma resists, state it precisely, prove everything around it, and keep going.

Report:
- files and signatures
- statement changes, with reasons
- the exact commands and their outputs
- `#print axioms`
- remaining gaps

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

