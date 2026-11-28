# Brief B2: β_n ⊂ M_{n,∞}, flags of M̂', and Lemma 4.2 (vertex and edge level) (packet B2; S41.2–S41.3)

## Goal

This is packet B2 of `review/plans/section34-design.md`. Read §5.1 (rows S41.2 and S41.3) and §8.1. By AUTO-27
(`review/plans/llt4-design.md` §2) the proof does **not** use Lemma 2.15 left. It uses the committed deterministic
`β^L` helpers (`Internal/Section4/BetaL*`, B2-pre) and the sealed Lemma 2.13 and Lemma 2.15 right.

The source is paper Lemma 4.2 and its proof (`source/paper.txt` L2185–2236), together with the definitions of `M̂_{n,∞}`,
`M̂'_{n,∞}`, `β_n` and `β_n^V` in Definition 4.1 (around L2150–2185). Check them against the PDF.

These are not anchors. B3 (Lemma 4.13), B6 (BG25 Lemmas 5.2–5.3) and through them `thm_1_6`, `prop_4_1`, `lemma_4_7`
and `lemma_4_12` consume them. The frozen objects involved are `hatMap`, `hatMap'`, `betaV`, `xk`, `leftInPathPlane`,
`leftPathPlane`, `ballOfHalf` and `Vtx`/`HalfPlane`; grep `Frozen/` for each.

## Deliverables (S41.2, S41.3)

1. **S41.2.**
   - `β_n` is the leftmost directed path of `M_{n,∞}` and lies in `M_{n,∞}`.
   - `β_n^L ∪ β_n` is simple.
   - `M̂(ξ)` has no missing edges.
   - The flags of `β_n^L` and `β_n` in `M̂'` follow AUTO-13 (read it in ERRATA).
2. **S41.3, Lemma 4.2.**
   - **Vertex level.** Every vertex of `M̂_{n,∞}` is reachable from `λ_n^-` inside `M̂_{n,∞}`. No directed path of
     `M_{-∞,∞}` runs from `λ_n^-` to a vertex of `M̂'_{n,∞} \ β_n`.
   - **Edge level.** `E(M̂_{n,∞}) = {λ_j : j ≥ n, λ_j^- reachable from λ_n^-}`.
   - Follow the paper's proof. Its "left-boundary-segment" step uses `betaL_segment` / `betaL_symmDiff_finite`, not
     2.15 left.

## Material (committed)

- **B2-pre** (`Internal/Section4/BetaL*`): `betaL_succ`, `betaL_tail_eq`, `betaL_symmDiff_finite`, `betaL_segment`,
  `leftPathPlane_isSome`, `leftOutPlane_isSome`.
- **B1** (`Internal/Section4/Lemma43*`): the `x_k` dictionary and `τ_k`.
- **Sealed Lemma 2.13 (both halves) and 2.15 right**, with their chains `Internal/Boundary/*`: `straddle_iff`, the time
  dictionary, the faces, `betaR_ur`, `betaL_ul`, and the merge lemmas.
- **Sealed `prop_2_11_limit_properties`**, with its chain `Internal/LocalLimit/Props*`: in/out edges, `vtx_in_out`.
- **LL-B1** (`Internal/Infinite/*`): `Emb`, `Loc`, `glue_mono`.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Section4/{Beta,Lemma42}*.lean`. Do not reuse `BetaL*` names; those files are
  committed.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/b2/`. Another worker writes `Internal/Quadrant/Prop37*` and
  `Internal/Anchors/prop_3_7.lean`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Before writing Lean

Check Lemma 4.2's two vertex-level claims, and the edge-level form, on finite windows with `tools/ref/quadrant.py` and
`tools/ref/locallimit.py` (copy them into `.lake/probes/b2/`). Report the counts.

## Stop condition and report

Use the full budget: stop when 1–2 are proved, or after 4 hours, not earlier.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the oracle counts;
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

