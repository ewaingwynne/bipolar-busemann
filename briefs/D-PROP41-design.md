# Brief D-PROP41: design spike: concrete Lean targets and packet split for Prop 4.1 (independence), GEO (LL-T5), II-3/II-4, LL-T6, and the §4/§1 assembly

## Goal (design only; no Lean in `BipolarBusemann/`)

Sixteen anchors remain, all in §1 and §4:
- `prop_4_1`, `lemma_4_7`, `lemma_4_12`;
- `thm_1_6`, `thm_1_7_i..iv`;
- `prop_1_8_exists_y`, `prop_1_8_exists_z`, `prop_1_8_i..v`, `prop_1_8_law_z`.

The designs describe the remaining route mostly in prose:
- `review/plans/section34-design.md` §5 (S41–S412), §8 (packets B1–B12, C3), §8.3 (critical path);
- `review/plans/local-limit-design.md` §4.6 (II-3, II-4, II-6 GEO, II-7, II-8), §4.7 and §5 (LL-D);
- `review/plans/llt4-design.md` (LL-T4, now complete).

Write `review/plans/prop41-design.md` with concrete Lean targets, as `review/plans/llt4-design.md` did for LL-T4.

1. **The state of play.** List what is committed (grep `Internal/{Section4,Transport,LocalLimit,Quadrant,Boundary}`):
   - B1: Lemma 4.3;
   - B2/B2b: Lemma 4.2 at the plane level, `lemma42_ae`, `jordan_ae`;
   - B3 partial, with a Fable worker finishing BR2 = Lemma 4.13;
   - B4: BR1, `zl_br1_isQuadrantLaw`;
   - LL-T1..T4: COUP (`coup_law`, `coup_iso`), `MirrorPlaneIso`, `ae_mirrorPlaneIso`, `MirrorFaceMap`, `ae_mirrorFaceMap`;
   - LL-D1 (`measurable_ballOfSub`, `exists_measurable_ballOfSub`);
   - all of §2 and §3 sealed: `prop_3_7`, `lemma_3_6`, `lemma_3_11`, `lemma_3_14`, Lemma 2.13, Lemma 2.15 both cases.
2. **Exact Lean statements**, checked to elaborate in read-only probes against the frozen definitions (`hatMap`,
   `hatMap'`, `xk`, `tauK`, `qGeod`, `sliceG`, `sliceH`, `thetaX`, `IsBusemann`, `BusemannAlong`, …), for:
   - **II-3:** `ι` carries `M̂_{n,∞}`, `M̂′_{n,∞}`, `β_n`, `x_k` and cut vertices to their mirrored counterparts.
   - **II-4:** iso-invariance of `Bus(U)`, of q-most geodesics and coalescence, and of the slices.
   - **GEO (II-6):** with `ξ′ = Ψξ`, on a full-measure event, `M̂′_{τ₁,∞}(ξ) = F₁(ξ′|(−∞,0])` and
     `(M̂_{τ₁,∞}, λ_{τ₁})(ξ) = F₂(ξ′|[0,∞))`, for measurable walk-level functionals `F₁` and `F₂`. Give `F₁` and `F₂`
     explicitly in frozen terms, with the planar content S4-P4(d).
   - **LL-T6a:** Prop 4.1, first conjunct (independence); also II-7 (transport) and II-8 (strong Markov bookkeeping).
   - **B5a/B5b:** stationarity reduction, and the law conjuncts (c), (d) from BR1 + BR2, and (b).
3. **Assembly routes.** Give the routes, in the same exact-statement style but at outline granularity, for:
   - `thm_1_6` (B6, B7);
   - `lemma_4_7` and `thm_1_7` (B8, B9, B10);
   - `prop_1_8` and `lemma_4_12` (B11, B12, LL-T6b);
   - C3 (the comparison and iso-invariance bookkeeping).

   Check each frozen anchor statement for anything provable only by a route the designs did not anticipate, as Q-D4
   did for Lemma 4.2. Look for shortcuts that remove a whole packet.
4. **Packet split.** Sonnet-sized packets, at most about 1500 lines each, with dependencies and parallelism, and line
   estimates. Flag frozen-definition concerns with evidence; pay particular attention to quiver instances (see R6/F7)
   and to the conventions in AUTO-28.

## Rules

- Write only `review/plans/prop41-design.md` and read-only probes in `.lake/probes/dprop41/`; delete the probes afterwards.
- Do not edit any other file and do not commit.
- No subagents. No background processes.
- Other workers write `Internal/Section4/Lemma413*`.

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

