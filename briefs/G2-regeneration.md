# Brief G2: cut times, regeneration and i.i.d. bead segments of the quadrant walk (packet G2; S37.1–S37.2)

## Goal

This is packet G2 of `review/plans/section34-design.md`. Read §4.2 (steps S37.1 and S37.2), §8.1 (the packet table) and
the paper's generalisation of [BG25, Lemma 4.9] (`source/paper.txt:L1740-1760`) with [BG25] Lemma 4.9 itself
(`source/secondary/bg25-v2.txt`).

G2 proves the regeneration structure of the quadrant walk at its cut times. Those are the times `n ≥ 1` with
`A_n ∩ B_n`, equivalently (by `lemma_3_8_iff`) the times when `λ̂_n^-` is a new cut vertex. G5/G6 (`prop_3_7`) and
§4 (B6, Thm 1.6) consume it. G2 is pure walk and probability theory and needs no planar map topology.

## Proved material (committed; read the signatures)

- **Quadrant structure** (`Internal/Quadrant/*`):
  - `ae_infinite_AB` (`Assembly.lean`): a.s. infinitely many `A_n ∩ B_n` times.
  - `ae_tauR_finite`, `ae_R_unbounded` (`StructureWalk.lean`).
  - `lemma_3_8_iff` (`StructureLemma38.lean`), `lemma_3_8_second`, `cut_property`, `ae_xdp_add_cut` (`StructureBead.lean`).
    `ae_xdp_add_cut` is XDP additivity through a cut vertex.
  - `ae_L_nonneg`, `UL_stable`, `QInv`.
  - The G78 files `Bead{Law,Weight,Cone,Count,Cond,Assemble}.lean`: `quadrantLaw_cyl_inter_quadB` (the mass of a
    cylinder intersected with `B_n`), `BeadGood`, `ae_beadGood`.
- **Conditioned walk** (`Infrastructure/Walk/CondWalk/*`):
  - `Phat`, `Phat_cyl`, `Phat_cyl_inter_shift` (Markov at a deterministic time);
  - `Phat_inter_Fnn` (H4: conditionally on `{L ≥ 0 forever}`, the walk from `x` has law `P̂₀`);
  - `Phat_Fnn`, `Phat_cyl_inter_Fnn`, `catSeq`.
- **Already proved for the FIRST cut time** (`Infrastructure/Walk/CondWalk/Lemma312/{RegenComb,Regen}.lean`, from the
  `prop_3_3` chain). Read these first; G2 iterates them, it does not redo them.
  - `Gs`, `Tfirst`, and `Ctrunc` (an event of the first `n` coordinates, `depsBelow_Ctrunc`).
  - `Tfirst_eq : Tfirst n = Ctrunc n ∩ Bset n`, which is deliverable 2 for `m = 1`.
  - `Phat_zero_Tfirst_inter_shift`: `P̂₀(Tfirst n ∩ θ_n⁻¹ E) = P̂₀(Tfirst n) · P̂₀(E)`, which is deliverable 3 for `m = 1`.
  - `mem_Gs_add_iff`, `mem_Bset_add_iff`, `shiftN_shiftN`, `cutCount`, `measure_cutCount_succ`, `ae_infinite_cutTimes`.
  - The bridge to the frozen `quadA`/`quadB` is in `Internal/Quadrant/Assembly.lean` (`Walk.Aset_Rstep_eq`,
    `Walk.Bset_Lstep_eq`).
  - The natural route for `m ≥ 2` is `T_{m+1} = T_m + T_1 ∘ θ_{T_m}` (`mem_Gs_add_iff`). Then induct on `m`, using the
    first-cut regeneration.
- **Quadrant law**: `exists_unique_quadrantLaw` (sealed), so any `μ` with `IsQuadrantLaw W 0 μ` is `Phat W.nu Lstep 0`
  (see the first lines of `ae_infinite_AB`).
- **Stopping times** (`Infrastructure/Walk/StrongMarkov.lean`): `IsCoordStoppingTime`, `iterTime`, `strongMarkov_inter`.
  These are for i.i.d. laws. The cut times are **not** stopping times, because `B_n` looks at the whole future. The
  regeneration below goes through `Phat_inter_Fnn` instead.
- **DLQG1 (allowed)**: `DirectedDistances.Probability.CountableRegenerationAssembly`
  (`map_restrict_iUnion_inter_eq_smul`, …), which is DLQG1's pattern for i.i.d. segments from countable regeneration.

## Deliverables (names indicative; rule 12)

1. **Cut times (S37.1).**
   - `cutTime ζ m`: the `m`-th element of `{n | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}`, with `cutTime ζ 0 = 0`, defined via
     `Nat.nth` or `Nat.count`.
   - Strictly increasing and finite a.s.
   - `m_k := max{m : T_m ≤ τ_k^R}` is a.s. finite and `m_k → ∞`.
2. **Characterisation (S37.2 `#char`).** `{T_m = n} = {ζ|[0,n) ∈ E_{m,n}} ∩ B_n`, for an explicit set `E_{m,n}` of words of
   length `n`. Given `B_n`, the events `A_j ∩ B_j` for `j < n` depend only on `ζ|[0,n)`: after `n`, `L̂ ≥ L̂(n)`.
3. **Regeneration (S37.2 `#regeneration`).** For every word `w` of length `n` and every measurable `A`:
   `μ(cyl w ∩ B_n ∩ θ_n⁻¹ A) = μ(cyl w ∩ B_n) · μ(A)`, from `Phat_cyl_inter_shift` and `Phat_inter_Fnn`. Hence
   `μ({T_m = n} ∩ cyl w ∩ θ_n⁻¹ A) = μ({T_m = n} ∩ cyl w) · μ(A)`.
4. **I.i.d. segments (`bg25:eq4.11`).** Let `Z_j := ζ|[T_{j-1}, T_j)`, a finite word. For all `k` and words
   `w_1, …, w_k`: `μ(Z_1 = w_1, …, Z_k = w_k) = ∏_j μ(Z_1 = w_j)`. Also prove the shift form
   `μ(Z_1 = w ∩ θ_{|w|}⁻¹ A) = μ(Z_1 = w) · μ(A)`. Give an `iIndepFun` version for the segment sequence, in whatever
   form is cleanest (the measurable space on finite words is discrete).
5. **Additivity (`eq4.10`, `eq4.12`).**
   - `Ẑ(T_m) = Σ_{j ≤ m} Ẑ(Z_j)`, where `Ẑ(Z_j)` is the endpoint of the segment walk.
   - `XDP(λ̂_0^-, λ̂_{T_m}^-) = Σ_j XDP(λ̂_{T_{j-1}}^-, λ̂_{T_j}^-)`, a.s., via `ae_xdp_add_cut`.

## Before writing Lean

Check deliverables 2–4 by exact enumeration with `tools/ref/quadrant.py` (copy it into `.lake/probes/g2/` to add
functions; do not edit `tools/ref/`). For a small law (`renewal_check`'s law A or C) and a bounded horizon, compute the
exact probabilities of short segment pairs and compare with the product formula. Report the residuals.

## Placement and validation

- **Placement.** New modules go in `BipolarBusemann/Internal/Quadrant/Regen*.lean`, each at most 1500 lines, with module
  headers.
- **Imports.** Sealed anchors and provider chains are allowed. Never import a DRAFT_SORRY anchor or another provider.
- **Validation.**
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.

## Disk

The disk is shared and has about 6 GB free. Run `df -h ~` before each `lake build`. If less than 3 GB is free, stop and
report; do not delete anything outside `.lake/probes/g2/`.

## Ownership

ONLY new files `Internal/Quadrant/Regen*.lean` and `.lake/probes/g2/`. Other workers are writing:
- `Internal/Quadrant/BeadLink*`, `Internal/Quadrant/BeadRestrict*` and `Internal/Anchors/lemma_3_14.lean`;
- `Internal/Boundary/*`.

## Stop condition and report

Stop when 1–5 are proved, or after 4 hours. Partial landings are useful in the order 1, 2, 3, 4, 5.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- the enumeration residuals.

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

