# Brief HREG-S2 (Fable): the past region of M̂' under the mirror — stage-level identification for `hreg`

## Goal

Discharge the S2 half of `hreg` (the only open hypothesis of `geo_functional_of_stage`, `Internal/Section4/GeoMeasMain.lean`),
following `review/plans/geom-hreg-interface.md` §2-§3: the stage-level data `stD`, `stX`, `stρ` at `m_{a,0} = stage η a (-a).toNat`
and the identification lemmas S2a-S2g, so that together with S1 (`SameStart`, `FirstRet`, `ballCls_ksub_eq_of_sameStart`; a parallel
Sonnet packet, files `GeoMeasSame*`) `ae_hreg` and then `geo_functional` (design §3.4, GEO-5, statement unchanged) follow.

## Order

1. **Oracle first (risks R1, R2 of the interface §4).** Extend `tools/ref/oracles/geo_oracle.py` (copy it to `.lake/probes/hreg/`)
   to test on stable windows: (R1) every past edge (time `≤ 0`) of `η = Ψξ` bordering a right face of `P_η` is the image of a
   ξ-edge of time `≥ τ₁` (equivalently `pastRegion = I.tm '' hatEdges' ξ τ₁ ∩ {t ≤ 0}` apart from `β̄_0^R`); (R2) the UR stack of
   `m_{a,0}` is consumed in `β̄_0^R` order (`UR[k]` becomes `betaR η 0 (k+1)`). Report counts. If R1 fails, use the corrected form
   the interface describes (cut by `futureM`, then S2b `Right(P_η) ⊆ Right(P₂)`), and say so.
2. **S2c, S2d, S2e** (stage UR positional, stage rightmost in-path, stage faces of index `≤ 0`).
3. **S2a, S2b** (plane region identity; future containment), reusing GEO-D (`GeoCmp`, `GeoD`, `GeoLocal`, `GeoFinal`), T3a
   (`Transport/MirrorSets`), `jordan_ae`.
4. **S2f, S2g** (finite certificates; ball stability) and the assembly `ae_hreg` against the S1 statement
   `ballCls_ksub_eq_of_sameStart` exactly as written in the interface §1. If S1 has not landed when you reach the assembly, state the
   assembly as a conditional helper with a distinct name taking the S1 theorem as an explicit hypothesis (`hS1 : ∀ …`), and stop there.
   If you need to change the S1 statement, write the exact new statement in your report.

## Placement, ownership, validation

- New files only: `BipolarBusemann/Internal/Section4/GeoMeasRegion*.lean` (S2) and `GeoMeasHreg.lean` (assembly). Probes:
  `.lake/probes/hreg/`. The S1 worker writes `GeoMeasSame*`; do not touch it. Committed `GeoMeas{Root,Class,Fut,Past,Main}` are read-only.
- `lake build` per module, `#print axioms`, forbidden-construct grep; check every new name against ALL of `BipolarBusemann/`
  (`grep -rn`), since a clash broke a joint import before.
- Disk: `df -h ~` before builds; stop and report below 2 GB.
- R6 quiver hazard: any distance or path statement names its carrier.

## Stop condition and report

Use the full budget: stop when S2 and the assembly (or its conditional form) build, or after about 5 hours — not earlier, and not
at a gap report: if a sub-lemma resists, state it as precisely as possible, prove everything around it, and keep going on the others.
Report: oracle counts, files and signatures, any statement changes (with reasons), commands and outputs, axioms, remaining gaps.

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

