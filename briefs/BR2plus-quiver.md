# Brief BR2+: BR2 at the quiver level: an embedding of the quadrant map of Ẑ into M_{0,∞} (prop41-design §3.2)

## Goal

BR2 (`lemma413_BR2_ae`, committed in `Internal/Section4/Lemma413BR2.lean`) says
`hatMap (shiftSeq ξ 0) = ballOfHalf (Zhat (shiftSeq ξ 0))` as `LocalMap` classes. B6b (common cut vertices) and C3a
(comparison of geodesics) need the vertex/arrow-level version: an embedding of quivers. Prove the design's §3.2 target
(`review/plans/prop41-design.md`):

```lean
def BR2Quiver (W : Weights) : Prop := ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
  ∃ e : QEmb (HalfPlane (Zhat (shiftSeq ξ n))) (HalfPlane (shiftSeq ξ n)),
    Set.range e.f = {v | ∃ k : ℕ, ∃ σ, endId (shiftSeq ξ n) k σ = v ∧ n + k ∈ hatEdges ξ n}
```

**Adjust injectivity as needed.** As BH1 found, embeddings of `HalfPlane` are injective only on *used* ids. If `QEmb` with
full injectivity is false, state it with B6a's `UsedHP` subtype, for example
`QEmb (UsedHP (Zhat (shiftSeq ξ n))) (HalfPlane (shiftSeq ξ n))`, or with the image restricted, and report the change.
The image should be the vertex set of `M̂_{n,∞}`.

Then compose with BH1/B6a (`HalfToPlaneAt`, `halfToPlaneQEmb`, `ContainQEmb.lean`) to place `M̂_{n,∞}` in
`PlaneSubV ξ (hatEdges ξ n)`. Also give the transferred statements:
- XDP distances in M̂ (computed in `HalfPlane (Zhat …)`) equal distances in `M_{0,∞}` between M̂-vertices;
- the same for `IsBusemann` and `Admissible`.

These follow by `QEmb.dist` and the `ContainQEmb` lemmas, plus the containment `contain_paths` (B6a). Containment
says every path from `x_k` stays in M̂, which is what makes the distances agree.

## Material (committed)

- **B3F:** `Lemma413{Transfer,Rot,Dict,BR2}.lean`. The edge/vertex dictionary `DictB`, `match_all`, `StageMatch`,
  `stageMatch_all` and `jdict` are already the data. Extract the vertex map and the arrow bijection from them.
- **B4:** `Zhat`, `ph`, `jdict`. **B5a:** `lemma413_BR2_ae_all`, `ae_all_shift`.
- **BH1:** `HalfToPlaneAt`, `bh_endId`. **QI:** `QEmb`, `QEmb.dist`. **B6a:** `UsedHP`, `halfToPlaneQEmb`,
  `contain_paths`.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/BR2Q*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs. Name the quiver carriers
  explicitly (R6).
- **Ownership.** Probes go in `.lake/probes/br2q/`. Another worker writes `Internal/Section4/PlaneSub*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when proved, or after 4 hours, not earlier.

Report:
- files and signatures;
- any statement changes;
- commands and outputs;
- axioms;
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

