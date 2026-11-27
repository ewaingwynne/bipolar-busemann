# Brief W1 — instantiate the generic walk theory for the frozen `Step`/`Weights`; prove `exists_unique_quadrantLaw`

Goal: specialize the source-independent fluctuation theory and conditioned walk
(`BipolarBusemann/Infrastructure/Walk/Fluct/*`, `Infrastructure/Walk/CondWalk/*`, `CondWalk/Lemma312/*`, all proved) to the
frozen step set and weights. Then prove the frozen anchor `exists_unique_quadrantLaw`
(`BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`) in its registered provider:
- module `BipolarBusemann.Internal.Anchors.exists_unique_quadrantLaw`;
- export `BipolarBusemann.Internal.exists_unique_quadrantLaw`, with exactly the anchor's statement.

The orchestrator seals the anchor after an independent audit. Design context:
`review/plans/fluctuation-design.md` §§2–4, read-only.

Frozen definitions (read-only): `Frozen/Walk/{Step, Step_vec, partSum, Weights, Weights_nu, Weights_nuMass,
instIsProbabilityMeasureNu, instMeasurableSpaceStep, Weights_lawN, Weights_lawZ, Zwalk, ZwalkN, walkPrefix}`,
`Frozen/Infinite/Weights_U` (`W.U : ℝ≥0 → ℝ≥0∞` via `ladderH` and `lawN`), `Frozen/Quadrant/{IsQuadrantLaw, quadA, quadB}`,
and the ladder definitions (`grep -rl ladderH BipolarBusemann/Frozen`).

Deliverables (names indicative; rule 12). Place them in new modules under `BipolarBusemann/Internal/Walk/`:
1. **Instances.** `Countable Step` and `MeasurableSingletonClass Step`, if not already provided. With `Lstep s := (s.vec).1`,
   prove `SkipFreeStepLaw (W.nu.map Lstep)` from the `Weights` fields:
   - steps ≤ 1;
   - `ν{east} > 0`;
   - finite variance from `moment`;
   - zero mean from `sum_left` and the normalization of `nuMass`.

   Do the same for whatever the generic `RStepData` and moment hypotheses of `CondWalk/Lemma312` need, using `Rstep`,
   `sum_right` and `moment`. These are the paper's (1.3)–(1.5) and (1.9). If one of them does not follow from the frozen
   `Weights`, stop and report: never add a hypothesis.
2. **U identification.** `W.U x = ENNReal.ofReal (renewalU (W.nu.map Lstep) ⌊x⌋₊)`, or the exact form the generic library
   uses. This means matching the frozen `ladderH`/`lawN` with the generic ladder heights under the product law.
3. **Provider proof.** `exists_unique_quadrantLaw` in the provider module, from `existsUnique_wordDens`. It needs:
   - the frozen cylinder `{ζ | ∀ i < w.length, ζ i = w[i]}` matched with `cylW`;
   - `partSum` matched with `Lsum`;
   - `wordDens` matched with the right-hand side of `IsQuadrantLaw`.

   The provider may import only Mathlib, allowed DLQG1 modules, `Infrastructure/*`, `Internal/Walk/*` and SEALED frozen
   definitions. Never import a DRAFT_SORRY anchor or another provider.
4. **Instantiated intermediate results for later packets.** Each is stated for every `W : Weights` with the frozen objects:
   - Lemma 3.10 (`Phat_forever_ge` with `W.U`);
   - Lemma 3.12 (`∑ P̂_{(0,0)}[A_n ∩ B_n] = ∞` with the frozen `quadA`/`quadB`, from `tsum_Phat_zero_A_inter_B`);
   - the identification `IsQuadrantLaw W x (Phat …)`.

   Prop 3.3 itself needs the maps side (Lemma 3.8) and is not in scope.

Test first. Probes go in `.lake/probes/w1/` and are deleted after. Placement: `Internal/Walk/*.lean` plus the existing
provider stub `Internal/Anchors/exists_unique_quadrantLaw.lean`. That stub is the ONLY existing file you may edit; replace
its body. Each file ≤ 1500 lines, with a module header. Never import `Frozen/Anchors/*`.

Validation: `lake build` per module and of the provider; `#print axioms BipolarBusemann.Internal.exists_unique_quadrantLaw`
in a probe, then delete it; grep for forbidden constructs. Hard rules: `briefs/_hard_rules.md`.

Ownership:
- new files `BipolarBusemann/Internal/Walk/*.lean`;
- `BipolarBusemann/Internal/Anchors/exists_unique_quadrantLaw.lean`;
- `.lake/probes/w1/`.

Another worker writes `BipolarBusemann/Internal/KMSW/PeelQ*.lean`; do not touch those.

Stop condition: deliverables 1–3 proved (4 if possible), or 4 hours.

Report: files, signatures, approach, commands and their outputs, axioms, and any hypothesis of the generic library that
did not match the frozen objects.
