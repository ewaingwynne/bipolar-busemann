# Brief G5: Prop 3.7, conditional structure (F_k, conditional Boltzmann law, conditional independence of the two sides, finite sides M^L_s, M^R_s) (packet G5; S37.3–S37.6)

## Goal

This is packet G5 of `review/plans/section34-design.md`. Read §4.2 (rows S37.1–S37.9 and notes (a)–(d)) and §8.1. The
source is paper Prop 3.7 with its five stated changes to [BG25 §4.3] (`source/paper.txt`, search "Proposition 3.7"),
and [BG25] §4.3 itself (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`, from L2196: Lemmas 4.13–4.15 and
Prop 4.7).

The frozen target, `prop_3_7` (`thm.prop_3_7.v3`), is proved in G6, the next packet. G5 builds the conditional
structure. G6 adds the reverse-martingale limit (RM, in progress) and the σ-algebra identification.

Frozen `prop_3_7`: for `μ` with `IsQuadrantLaw W 0 μ`,
- a.s. `qSideMap left xdp true ζ 0` and `qSideMap left xdp false ζ 0` are `some`;
- the two are `IndepFun` under `μ`.

`qSideMap` is the ball limit of `SideEdgesHalf ζ (range p) side`, with `p = qGeod left xdp ζ 0` the q-most geodesic from
the source. `qGeod` is now sound and sealed via `lemma_3_6`.

## Deliverables (names indicative; rule 12)

1. **S37.1, S37.3.**
   - `τ_k^R`, and `m_k := max {m : T_m ≤ τ_k^R}`. These are partly done in G2: `qTauR`, `qMk`, `ae_qMk`.
   - The σ-algebras `F_k := σ(Ẑ(· + T_{m_k})|[0,∞), XDP(λ̂_0^-, λ̂_{T_{m_k}}^-))` on `ℕ → Step`.
   - Monotonicity `F_K ≤ F_k` for `K > k`. `T_{m_K} − T_{m_k}` and the source of the map built from the shifted walk are
     functions of the shifted walk, because `T_{m_k}` is a running-minimum time.
2. **S37.4, conditional law.** Conditionally on `F_k` and on `Ẑ(T_{m_k}) = (l, −r)`:
   - the past `Ẑ|[0, T_{m_k}]` is the free walk conditioned on `E(r)` and `L(τ_r) = l`;
   - `M̂(T_{m_k}) = KMSW(Ẑ|[0, T_{m_k}−1])` is the Boltzmann map with boundary lengths `(l, r)`, by the sealed
     `lemma_2_18` and `cor_2_6`.

   State this in kernel-free form as product formulas for cylinder sets, as G2 did. Avoid `condDistrib` (design risk 6).
3. **S37.5, conditional independence of the sides.** Conditionally on `F_k`, the two sides of `M̂(T_{m_k})` cut along its
   leftmost XDP geodesic are independent (sealed `lemma_2_19_leftmost`; `lemma_2_19_rightmost` for `left = false`). The
   restriction of `P̂` to `M̂(T_{m_k})` is that leftmost geodesic (G3/G4: `barrierLeftmost_consistency`, and the source
   case of the committed `InfGeod*`).
4. **S37.6, finite sides.**
   - Define `M^L_s`, `M^R_s`: the vertices of each side that reach the `s`-th vertex of `P̂` by a directed path inside
     the side, as finite classes.
   - Define `E_k(s) := {min(L̂(T_{m_k}), −R̂(T_{m_k})) ≥ s+1}`.
   - On `E_k(s)`, `M^L_s` and `M^R_s` are functions of the sides of `M̂(T_{m_k})`. A path to a vertex before the cut
     vertex cannot pass through it, by acyclicity and `cut_property`.
   - Also prove `μ(E_k(s)) → 1` as `k → ∞`.
5. **Product formula for G6.** For events `A = {M^L_s = a}` and `B = {M^R_s = b}`:
   `μ(A ∩ B ∩ E_k(s) ∩ C) = ∫_C E[1_A|F_k] E[1_B|F_k] 1_{E_k(s)} dμ` for `C ∈ F_k`, or an equivalent form that G6 can
   combine with RM's corollary.

## Material

- **Sealed:** `lemma_2_18`, `cor_2_6`, `thm_2_5`, `lemma_2_19_leftmost`, `lemma_2_19_rightmost`, `lemma_3_6`,
  `lemma_3_14`, `prop_3_3`, `exists_unique_quadrantLaw` and their provider chains.
- **G2** (`Internal/Quadrant/Regen*`): `qCutTime`, the regeneration at `T_m`, `quad_iIndepFun`, `qTauR`, `qMk`,
  `ae_xdp_add_qCutTime`.
- **G3/G4** (`FinGeod*`, `InfGeod*`), **G78** (`Bead*`: stage restriction, face persistence), **G01** (`Structure*`).
- **Infrastructure:** `CondWalk/*` (`Phat`, `Phat_inter_Fnn`), `StrongMarkov`.

## Before writing Lean

Check deliverables 2–4 by exact enumeration on short walks with `tools/ref/quadrant.py` and `tools/ref/sd_checks.py`
(copy them into `.lake/probes/g5/`): the product formula of 3 and the determinacy of 4. Report the residuals.

## Placement, validation and ownership

- **Placement.** New files only: `Internal/Quadrant/Prop37*.lean`, each at most 1500 lines.
- **Validation.** `lake build` per module, `#print axioms`, grep for forbidden constructs.
- **Ownership.** Probes go in `.lake/probes/g5/`. Other workers write `Infrastructure/Brownian/*` and
  `Infrastructure/Probability/ReverseMart*`.
- **Disk.** Run `df -h ~` before builds; stop and report below 2 GB.

## Stop condition and report

Use the full budget: stop when 1–5 are proved, or after 4 hours, not earlier. Land in the order 1, 2, 3, 4, 5.

Report:
- files and signatures;
- approach;
- commands and outputs;
- axioms;
- the enumeration residuals;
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

