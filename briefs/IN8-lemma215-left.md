# Brief IN8: Lemma 2.15, left case (leftmost directed paths merge), provider of `lemma_2_15_left`

## Goal

Prove the frozen anchor `lemma_2_15_left` (`BipolarBusemann/Frozen/Anchors/lemma_2_15_left.lean`, `thm.lemma_2_15_left.v1`)
in its provider:
- module `BipolarBusemann.Internal.Anchors.lemma_2_15_left`;
- export `BipolarBusemann.Internal.lemma_2_15_left`, with exactly the anchor's statement.

The paper's proof (`lem:2.15#mirror-paths`, `review/plans/maps-side-design.md` §5.2) is reflection: the right case for
`Ω*` transported through the coupling.

## Route (`review/plans/llt4-design.md`, IN8 row)

- **Mirror isomorphism.** `ae_mirrorSel W : ∀ᵐ ξ ∂W.lawZ, Nonempty (MirrorSel ξ (Transport.Psi ξ))` (committed,
  `Internal/Transport/MirrorPlane.lean`). It gives `MirrorSel.leftPath : (leftPathPlane ξ n p).map I.tm =
  rightPathPlane (Psi ξ) n (I.tm p.1, p.2)`, where `I.tm : ℤ ≃ ℤ`.
- **Right case for the dual weights.** The sealed `lemma_2_15_right (W.dual)` gives, for `W.dual.lawZ`-a.e. `η`, for
  all `p q`, merging of rightmost paths. Transfer it to `W.lawZ`-a.e. `ξ` with `η = Psi ξ`:
  - `coup_law W : W.lawZ.map Psi = W.dual.lawZ` (committed, `Internal/Transport/Coupling.lean`);
  - `ae_of_ae_map`, using `aemeasurable_Psi`.
- **Pull back through `tm`.** `isSome` transfers by `Option.map`. For merging, `rightPathPlane η (s+n) (tm p.1, p.2) =
  rightPathPlane η (t+n) (tm q.1, q.2)`. Apply `tm.symm` (injective) to get the left-path equality for `ξ`, with the same
  shifts `s` and `t`.
- **Quantifiers.** `∀ p q` is over `ℤ × Bool`. The a.s. event must not depend on `p` and `q`: one null set. For the
  dual right case, instantiate it at `(I.tm p.1, p.2)`, which ranges over all of `ℤ × Bool` since `tm` is a bijection.

## Placement, validation and ownership

- **Placement.**
  - New files only: `Internal/Boundary/LeftMerge*.lean`.
  - The provider stub `Internal/Anchors/lemma_2_15_left.lean` is the only existing file you may edit.
- **Imports.** The sealed `lemma_2_15_right` and its chain, and the committed `Internal/Transport/*`.
- **Validation.**
  - `lake build` of the module and the provider;
  - a probe copy of the frozen anchor whose body is `Internal.lemma_2_15_left W` (check the binders) elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/in8/`. Another worker writes `Internal/Section4/{Jordan,Lemma42,HatBridge}*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Stop when the provider is proved, or after 3 hours. Report:
- files and signatures;
- commands and outputs;
- axioms;
- any gap.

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

