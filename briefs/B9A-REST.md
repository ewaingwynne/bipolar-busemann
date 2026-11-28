# Brief B9A-REST (Fable): Lemma 4.5 — side identification and the glue functions

## Goal

Prove `lemma45` from `review/plans/chain47-interface.md` §5 unconditionally, with exactly that statement. It is the input of
B9b, the provider of `lemma_4_7`.

The committed skeleton (124125a, `Internal/Section4/Lemma45*.lean`) gives:
- `indep_past_future_tau` and `skeleton_indep`, both proved verbatim;
- `ae_qGeod_hat`;
- the conditional helpers `lemma45_of_glue` (hypotheses `h3`, `h4`, `hsome`) and `ae_qSide_right_eq_hat_of_sides_ball`
  (hypotheses (S), (B));
- `ballOfSub_eq_of_match_sub`.

## What is missing (from the B9a worker's report)

1. **(S), face level.** `SideEdgesHalf ζ₀ (ι''range q) false = ι '' SideEdgesHalf ẑ (range q) false`. The missing seed: if the
   right face of `ι ê` exists in `M_{0,∞}`, it is the image of a face of `M(ẑ)`. `bdLeak_face_image` (`BdLeakMain`) covers only
   faces that already exist in ẑ. The rest should follow the `bdLeak_faces_image` chain induction applied to `RightFacesHalf`.
   Containment (`Contain*`) and `noLeak_hat` (`BdDictFinal2`) may help.
2. **(B), class level.** `ballOfSub ζ₀ (ι''D̂) ∅ (ι (q 0)) = ballOfSub ẑ D̂ ∅ (q 0)`. Two parts:
   - The stage match of ζ' against ẑ with the canonical ι also for future-active edges. `canonQ_all` fixes `ι(λ̂_i) = λ_{jdict i}`
     only for `i ≤ nS k`.
   - A general-`D`, general-root version of `hat_ball_pair` / `hatMap_eq_planeSubBall_of_link` that avoids the plane limit
     (`p41_bv_frozen` and `p41_ksub_reach_bv` from an arbitrary start vertex).
3. **`qSide_functions`, the gluing.** The measurable functions Γ₁, Γ₂, Γ₃ of interface §5. A suggested decomposition:
   - a gluing map on `LocalMap` along `UL(M_{0,τ_k−1})` and the boundary of `M̂'`;
   - per-list measurability in the local topology: a radius-r ball of the glued map is determined by finite balls of the
     pieces;
   - the a.e. identity `qSideMap ζ₀ k = Γ(…)`.
   - **Alternative you may take instead:** `lemma45_of_glue` only needs σ-algebra containment of the left side in
     σ(past, M̂^L, M̂′) (resp. of the right side in σ(past, M̂^R) for k ≤ 0), up to null sets. If a Doob–Dynkin style argument
     (Mathlib: `Measurable.factorsThrough`, `MeasurableSpace.comap`, `Measurable.exists_eq_measurable_comp`) plus a
     determination statement is shorter than explicit Γ's, re-state `lemma45_of_glue`'s `h4` accordingly. Use a new
     conditional helper with a distinct name, then discharge it.
4. **`hsome`.** The left sides (and the right sides for k ≤ 0) of the q-most geodesic in M_{0,∞} are a.s. defined. For k ≥ 0,
   the right half follows from (S) + (B) + `prop_3_7`. The other halves need their own argument. Extend `qSide_functions`
   with a definedness clause if that is the natural place.

## Order

Do (S), then (B), which gives `ae_qSide_right_eq_hat`. Then do the gluing, or the σ-algebra alternative, then `hsome`, then
`lemma45`. If one item resists, state it precisely, prove the others, and keep going.

## Placement, ownership, validation

- **Files.** New files only: `BipolarBusemann/Internal/Section4/Lemma45{Seed,Ball,Glue,Some,Final}*.lean`. Probes go in
  `.lake/probes/b9arest/`. Committed `Lemma45*` files are read-only.
- **Ownership.** A Sonnet worker writes `Lemma48*`, `SliceRegion*` and `SliceClass*`; do not touch them.
- **Validation.**
  - `lake build` per module.
  - `#print axioms`.
  - The forbidden-construct grep.
  - `python3 -I tools/name_clash.py`.
  - `df -h ~` before builds; stop below 2 GB.
- **Quiver hazard (R6).** Name the carrier of every distance or path.

## Stop condition and report

Use about 5 hours, or stop when `lemma45` builds unconditionally. Land each finished piece as a building file.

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

