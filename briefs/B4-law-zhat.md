# Brief B4: the law of Ẑ: B-comb identity, i.i.d. excursion pieces, and BR1 (`W.lawZ.map Zhat ∘ shiftSeq · 0` is the quadrant law) (packet B4; S51.5)

## Goal

This is packet B4 of `review/plans/section34-design.md`. Read §5.2 (row S51.5 and BR1 in §3, around L84) and §8.1, and
AUTO-10 in ERRATA. AUTO-10 fixes the route: the B-comb, not [Ber93].

The source is the proof of Prop 4.1's law statement in `source/paper.txt` (search "B-comb" or "Lemma 4.13";
the law of Ẑ is in Section 4). Check it against the PDF.

**BR1:** `(W.lawZ.map (fun ξ => Zhat (shiftSeq ξ 0)))` satisfies `IsQuadrantLaw W 0`. Read the frozen `IsQuadrantLaw`.
**S4-P7:** the floor after a replaced jump is the position after the replacement.

## Deliverables

1. **BL1, the B-comb identity, about 500 lines.** For a skip-free-up path `l` of length `n`:
   `Σ_{S admissible} ∏ h(f_i − f_{i−1}) = U(l_n)`, with `h(j) = P[a ≤ −j]/ν_1`. Use the exact ladder law
   `ladderLaw_eq` (`Infrastructure/Walk/Fluct/LadderLaw.lean`), `renewalU`, and the harmonicity
   `sum_stepLaw_mul_renewalU` (`Fluct/Harmonic.lean`).
2. **BL2, i.i.d. pieces, about 900 lines.** By strong Markov at `N_k^R` (`strongMarkov_inter`, `iIndepFun_block` in
   `Infrastructure/Walk/StrongMarkov.lean` / `IIDShift.lean`), the excursion pieces are i.i.d.
   - A piece started at floor `v` leaves from `w` with probability `ν_1 h(w − v + 1)`.
   - The forced step is `(1, −1)`, with weight `ν_1 h`.
   - Hence `P[Ẑ|[0,n] = p] = ν(p) U(l_n)` in the first coordinate.
   - For the `R`-coordinate: `N_k^L` is a stopping time of `L` alone, so the `R`-steps of an excursion have law
     `ν_{R|L}`, and the forced step has `ν_{R|L}(−1 | +1) = 1`.
3. **Assembly, about 600 lines: BR1.** The cylinder masses of `Zhat` match the frozen `IsQuadrantLaw W 0` prefix
   densities.

## Material (committed)

- **B3** (`Internal/Section4/Lemma413*`): `NRk`, `NLk` ((4.7) literal), `ae_times_finite`, `NRk_step_east`,
  `partition_times`, `Zhat`, `ph`, `jdict`, `IdxSet`, `lemma413_stage_ae`. A Fable worker is adding further `Lemma413*`
  files; import only committed ones.
- **Walk/Fluct/CondWalk** (`Infrastructure/Walk/*`): `ladderLaw_eq`, `renewalU`, `sum_stepLaw_mul_renewalU`, `Phat`,
  `prefixDens`, `Phat_cyl`, `IsCoordStoppingTime`, `strongMarkov_inter`, `iterTime`.
- **B1** (`Internal/Section4/Lemma43*`): ladder times and stopping times.
- **Sealed `exists_unique_quadrantLaw`**, and the `IsQuadrantLaw` instantiation in `Internal/Walk/*`.

## Before writing Lean

Run `python3 -I tools/ref/quadrant.py lhat` (residual 4.3e-19) and `duality`. Port your exact definitions to
`.lake/probes/b4/` and report the residuals.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/{BComb,ZhatLaw}*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b4/`. A Fable worker writes `Internal/Section4/Lemma413*`; do not touch it or
  use that prefix.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when BR1 is proved, or after 4 hours, not earlier. Land in the order BL1, BL2, BR1.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the residuals;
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

