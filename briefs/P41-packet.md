# Brief P41 packet (generic): one packet of `review/plans/prop41-design.md` §6

## Goal

The launch prompt names one packet id from the §6 table of `review/plans/prop41-design.md`: BH1, BH2, D2, QI, T3a, T3b,
GEO-D, GEOm, T6a, B6a, QB1, QB2, B6b, B7, C3a, B8a, B8b, C3b, W1, B9a, B9b, B10a, III, B10b, B12a, B12b, B11, T6bQ or T6bF.

Read `review/plans/prop41-design.md` in full: §2 architecture, §3 the exact Lean targets, §4 assembly routes, §6 table
and order, §7 frozen concerns, §8 risks. Prove your packet's row: its content, using its "needs", with the §3/§4
statements where given.

If your packet writes a provider of a frozen anchor (B7 `thm_1_6`, B9b `lemma_4_7`, B10a `thm_1_7_i/ii`, III, B10b,
B12a/b, B11, T6a `prop_4_1`, T6bQ, T6bF `lemma_4_12`):
- write it in `Internal/Anchors/<anchor>.lean`, exporting `BipolarBusemann.Internal.<anchor>` with exactly the frozen
  statement;
- check that a probe copy of the frozen anchor, with its body replaced by the provider application, elaborates.

## Conventions (from the design and ERRATA; do not violate)

- **Quiver hazard (R6/F7).** Any distance or path statement on `HalfPlane ζ` or `Vtx ξ` must name the carrier, e.g.
  `XDPKind.dist (V := HalfPlane ζ)`. Never write `X.dist (u : HalfPlane ζ)` with `u : ℕ`.
  - Check every new public statement with `set_option pp.explicit true`.
  - A second quiver on `Vtx ξ` must be a type synonym.
- **AUTO-28.** The mirror keeps `tail` and preserves `σ` on labels.
- **AUTO-26.** The finite sides follow BG25.
- **AUTO-27.** Lemma 4.2 does not use Lemma 2.15 left.
- **`IsBusemann`** is vacuous without an admissible sequence. Prove admissible sequences; never assume them.
- **Oracles first.** Where the design asks for a finite oracle (GEO-D, the S17.1 constant before B10a), build it under
  `.lake/probes/<packet>/` from `tools/ref/*.py` before writing Lean, and report the counts. If the oracle contradicts a
  claim, stop and report.

## Placement, validation and ownership

- **Placement.**
  - New files only, under `Internal/Section4/` (or `Internal/Transport/` for T3a/T3b), named with your packet's prefix:
    BH1 → `HalfPlane*`, BH2 → `PlaneSub*`, D2 → `HatMeas*`, QI → `QEmb*`, T3a → `MirrorSets*`, T3b → `MirrorClass*`,
    GEO-D → `Geo*`, GEOm → `GeoMeas*`, T6a → `Indep41*`, B6a → `Contain*`, QB1/QB2 → `QBus*`, B6b → `CommonCut*`,
    B7 → `Thm16*`, C3a → `Compare*`, B8a/B8b → `Coal*`, C3b → `Determine*`, W1 → `Recover*`, B9a/B9b → `Lemma47*`,
    B10a/III/B10b → `Thm17*`, B12a/B12b → `Prop18Y*`, B11 → `Prop18V*`, T6bQ → `Prop18Q*`, T6bF → `Lemma412*`.
  - Each file is at most 1500 lines.
  - The only existing files you may edit are the provider stubs of your packet's anchors.
- **Validation.** `lake build` per module and per provider, `#print axioms`, grep for forbidden constructs.
- **Probes.** Go in `.lake/probes/<packet>/`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when the packet is proved, or after 4 hours, not earlier. Land pieces as building files as you
go; do not stop early to report partial progress.

Report:
- files and signatures;
- any statement changes;
- commands and outputs;
- axioms;
- oracle counts;
- the remaining gap with its precise statement.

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

