# Brief P33 — Lemma 3.8 (cut vertices ↔ A_n ∩ B_n) and the frozen anchor `prop_3_3`

## Goal

Prove the frozen anchor `prop_3_3` (`BipolarBusemann/Frozen/Anchors/prop_3_3.lean`). It must live in its registered
provider, module `BipolarBusemann.Internal.Anchors.prop_3_3`, export `BipolarBusemann.Internal.prop_3_3`, and have
exactly the anchor's statement:

```lean
theorem prop_3_3 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite
```

## Route (the paper's, with the walk side already proved)

1. **Lemma 3.8** (`source/paper.txt`, Definition 3.1–Lemma 3.8, about L1470–L1770; graph nodes `lem:3.8`,
   `lem:3.8#fwd-step`, `#fwd-An`, `#fwd-Bn`, `#bwd-case1b`, `#bwd-disconnect`, `#second`, `def:3.8#notation`,
   `def:3.2#separating` in `DEPGRAPH.md`; source audit `review/source-audit/S3.md` P4, P5).
   - **Statement.** On the quadrant map built from `ζ`, the vertex `λ̂_n^-` is a cut vertex and differs from all
     `λ̂_j^-`, `j < n`, if and only if `A_n ∩ B_n` holds. Here `A_n = {R̂(n) ≤ R̂(j) − 1 ∀ j < n}` and
     `B_n = {L̂(j) ≥ L̂(n) ∀ j ≥ n}`, the frozen `quadA`/`quadB` and the generic `Aset`/`Bset`.
   - **Hypotheses.** It is deterministic, for every `ζ` in an explicit almost-sure set of walk conditions you identify.
     Expect `L̂ ≥ 0`, `L̂ → ∞` and `inf R̂ = −∞`, so that the eventual boundary lists defining `leftBdyVtx`/`eastVtx`
     exist. Prove each condition a.s. under `μ`. These are graph nodes `def:3.1#*`: `L-to-infinity`,
     `inf-R-minus-infty`, `lower-left-empty`, `left-boundary-infinite`, `right-boundary-infinite`.
   - **Priority.** The forward direction (`A_n ∩ B_n ⇒ cut vertex, new`) is all Prop 3.3 needs. Prove it first, then the
     backward direction; Lemma 3.14 and Prop 3.7 use it later.
2. **Infinitely many `n` with `A_n ∩ B_n`.** The generic `ae_infinite_cutTimes` (`Infrastructure/Walk/CondWalk/Lemma312/Regen.lean`)
   gives this a.s. under `Phat W.nu Lstep 0`. Instantiate it for the frozen weights; W1 provides `rstepData_nu`,
   `integrable_Rstep_moment`, `Aset_Rstep_eq`, `Bset_Lstep_eq`. Transfer it to `μ` with the uniqueness half of the
   sealed `exists_unique_quadrantLaw`: `μ = Phat …`.
3. **Assembly.** Distinct cut times give distinct cut vertices, by the "new vertex" clause of 1. So `{v | CutVertex ζ v}`
   is infinite a.s.

## Frozen objects (read)

- `Frozen/Infinite/{CutVertex, leftBdyVtx, eastVtx, ulEntry, lrEntry, edgeEnd, endId, stageN, leftBdyEdges, evLim,
  HalfPlane}`.
- `Frozen/Quadrant/{quadA, quadB, IsQuadrantLaw}`.
- `Frozen/Walk/{ZwalkN, partSum}`.

`stageN ζ k` is the KMSW state of the first `k` steps of the one-sided walk. Use K0–K1K3 (`Internal/KMSW/*`: `KState.Inv`,
`lemma_2_7_*`, `kmap`, local step lemmas). LL-B1 is writing `Internal/Infinite/*`; you may read it, but do not wait for it.
The quadrant map uses a single start, `0`, so only monotonicity in `k` is needed: Lemma 2.7(2)(3).

## Placement, validation, ownership

- **Placement.** New modules `BipolarBusemann/Internal/Quadrant/*.lean`. The provider stub `Internal/Anchors/prop_3_3.lean`
  is the only existing file you may edit (replace its body). At most 1500 lines per file, with module headers.
- **Imports.** The sealed `exists_unique_quadrantLaw` anchor and its provider chain (`Internal/Walk/*`) are allowed. Never
  import a DRAFT_SORRY anchor or another provider.
- **Testing.** Test Lemma 3.8 numerically first, with `tools/ref/quadrant.py` and probes.
- **Validation.**
  - `lake build` each module and the provider.
  - A probe copy of the frozen anchor, with body `Internal.prop_3_3 W μ hμ`, must elaborate.
  - `#print axioms`.
  - Grep for forbidden constructs.
  - Follow the hard rules in `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/Quadrant/*.lean`, `Internal/Anchors/prop_3_3.lean`, and `.lake/probes/p33/`. Another
  worker writes `Internal/Infinite/*`.

## Stop condition and report

Stop when the forward half of Lemma 3.8 and `prop_3_3` are proved (the backward half of Lemma 3.8 if possible), or after
4 hours.

Report: files, signatures, the a.s. walk conditions used and how each was proved, commands and their outputs, axioms.
