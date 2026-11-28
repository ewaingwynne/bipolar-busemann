# Brief D-LLT4: design spike: concrete Lean targets for LL-T4 (II-1 rigidity, II-2 mirror equivariance), and the Q-D4 probe

## Goal (design only; no Lean in `BipolarBusemann/`)

The remaining §4 anchors are `prop_4_1`, `lemma_4_7`, `lemma_4_12`, `thm_1_6`, `thm_1_7_*`, `prop_1_8_*` and
`lemma_2_15_left`. They are gated by the reflection transport:
- COUP (`Psi`, `coup_law`, `coup_iso`; committed in `Internal/Transport/Coupling*`);
- LL-T4: isomorphism invariance II-1 to II-4;
- LL-T5: GEO;
- LL-T6.

The designs (`review/plans/local-limit-design.md` §4.6–§4.7; `review/plans/maps-side-design.md` §5.2;
`review/plans/section34-design.md` §5 and §8.3) describe II-1 ("equality of the LocalMap points of two connected
walk-built plane maps gives a rooted isomorphism of the full structure") only in prose. Two deliverables are needed.

1. **LL-T4 Lean targets.** Write exact Lean statements, valid against the frozen carriers, for:
   - **II-1 (rigidity).** From a.s. `ballOfPlane (Psi ξ) 0 = (ballOfPlane ξ 0).map LocalMap.mirror` (`coup_iso`),
     construct a bijection of edge times `τ : ℤ ≃ ℤ`, and the vertex map it induces on `Vtx ξ → Vtx (Psi ξ)`. These
     must intertwine the frozen plane objects with their mirrored counterparts:
     - `planeEdgeTime`;
     - `edgeEnd` and the quiver `instQuiverVtx`;
     - `leftOutPlane ↔ rightOutPlane`, `leftInPlane ↔ rightInPlane`;
     - `faceLeftOf ↔ faceRightOf`;
     - `LeftFacesPlane ↔ RightFacesPlane`.

     Decide what "the full structure" means concretely in the frozen language: which frozen definitions must be
     transported, for IN8 (`lemma_2_15_left`), B2 (Lemma 4.2) and C3. List them, using the DEPGRAPH in-edges of
     `lem:2.15.left`, `lem:4.2` and the `prop:4.1#IS-*` nodes. Give the proof route. Ball classes determine the rooted map
     up to unique isomorphism on each ball (`RFIso`, `localMap_ball_compat`, `ballOfPlane_ball_eq`, `kRF`); glue the
     compatible ball isomorphisms; read off times from `lamId` / `endId`.
   - **II-2 (mirror equivariance).** The finite statements on `KState`/`RFMap`. For example:
     `KState.leftOut (mirror) = KState.rightOut`, with `LocalMap.mirror` and the committed `Internal/Mirror/*` lemmas.
   - **Line estimates per lemma.** Name the committed lemmas each one uses (grep `Internal/Mirror`,
     `Internal/LocalLimit/Ball*`, `Internal/Transport/*`, `Frozen/Local/RFIso*`).
2. **The Q-D4 probe** (`section34-design.md` §8.3, last bullet). Read the proof of Lemma 4.2 (`paper.txt`, search
   "Lemma 4.2"; S41.3 in the design). Decide whether the use of Lemma 2.15 *left* (the merging of `β_m^L` and `β_n^L`)
   can be replaced by a statement about the specific pair `(β_m, β_n)`, provable from the sealed Lemma 2.13 (both halves)
   and Lemma 2.15 *right*.
   - If yes, write that replacement statement and its proof sketch.
   - If no, say exactly why.

   This decides whether B2 (Lemma 4.2), and everything after it in §4, must wait for II-1/IN8.

## Output

Write `review/plans/llt4-design.md` with:
- the exact Lean statements;
- the routes;
- the lists of committed lemmas;
- line estimates;
- a proposed packet split: Sonnet-sized, at most about 1500 lines each;
- the Q-D4 verdict with its argument.

You may run read-only Lean probes in `.lake/probes/dllt4/` (`lake env lean` on a probe file) to check that your proposed
statements elaborate against the frozen definitions. Delete the probes afterwards.

## Rules

- Write only `review/plans/llt4-design.md` and probes in `.lake/probes/dllt4/`.
- Do not edit any other file and do not commit.
- No subagents. No background processes.
- Another worker writes `Internal/Quadrant/Prop37*`.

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

