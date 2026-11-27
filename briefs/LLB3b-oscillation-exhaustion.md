# Brief LL-B3b — two-sided oscillation (2.10) and a.s. vertex exhaustion (`VertexExh`)

## Goal

Finish packet LL-B3 of `review/plans/local-limit-design.md` (§2.3). LL-B23 (commit c0f8e2c,
`Internal/LocalLimit/Ball*.lean`) has reduced the exhaustion to the pointwise property
`VertexExh ξ` (`BallExhaust.lean`). Its conditional helpers take `∀ᵐ ξ ∂μ, VertexExh ξ` as a hypothesis:
- `exists_GEv_of_vertexExh`
- `ballOfPlane_eq_some_of_vertexExh`
- `tendsto_measure_GEv`

Discharge that hypothesis for `μ = W.lawZ`. Then state the unconditional corollaries:
- `W.lawZ (GEv K r) → 1` as `K → ∞`;
- `ballOfPlane ξ 0 ≠ none` for `W.lawZ`-a.e. `ξ`.

## Deliverables

1. **(2.10) for the two-sided walk** (paper L881–L887, graph node `eq:2.10`; the external `ext:rw-oscillation`). Under
   `W.lawZ`, a.s. `inf_n L(n) = inf_n L(−n) = inf_n R(n) = inf_n R(−n) = −∞` and the four `sup`s are `+∞`, for the
   frozen `Zwalk`.
   - `Infrastructure/Walk/Fluct/Recurrence.lean` has the one-sided pieces, under `SkipFreeStepLaw`:
     - `measure_unboundedEvent_pos` (CLT reach plus Hewitt–Savage);
     - `ae_exists_walkSum_ge_one`.
   - Generalize what you need to any non-degenerate, mean-zero, finite-variance integer step law. Check whether the
     existing proof uses `ae_le_one` at all. Put the generic lemma in `Infrastructure/Walk/Fluct/Oscillation.lean`.
   - Then instantiate it for `Lstep`, `Rstep`, `−Lstep` and `−Rstep` (W1; K8 built `SkipFreeStepLaw (W.nu.map negR)`).
   - For the negative-time half, use the measure-preserving reversal `ξ ↦ (j ↦ ξ (1 − j))`, or the frozen convention.
     LL-A4's `twoToOne` is the pattern.
   - Non-degeneracy of both coordinates comes from `nonDiag` and mean zero.
2. **`∀ᵐ ξ ∂W.lawZ, VertexExh ξ` on the oscillation event.** LL-B23's report gives the plan:
   - Take `k₀` at a strict running minimum of `L` after `t`. There `UL = [λ_j]`, and the tail of `λ_j` is new.
   - Take a time in `[t, j]` with `UR = []`: a weak running minimum of `R`.
   - Take `a₀` far back so the endpoint avoids `LR`, using `inf R(−n) = −∞`.
   - `LL` is excluded by `src_pres`, and the `UR` tails by `snk_pres`.
   - **Extra condition.** The head of the active edge is always on the outer cycle, so the argument needs one more
     running-minimum condition to ensure `head λ_j ≠ v`. Work this out first on paper and with `tools/ref/kmsw.py` probes.
   - Lemma 2.7(1)(2)(3) (`lemma_2_7_lengths`, `lemma_2_7_mono`) and the LL-B1 embedding (`Emb`, `glue_mono`,
     `intV_stage_mono`) are the deterministic tools.
   - Before proving, check the exact deterministic statement numerically: for every sampled walk with all running minima
     present, every vertex is interior in some stage. If it fails, report the counterexample.
3. **Corollaries.** `tendsto_lawZ_GEv : Tendsto (fun K => W.lawZ (GEv K r)) atTop (𝓝 1)`, and
   `ae_ballOfPlane_ne_none : ∀ᵐ ξ ∂W.lawZ, ballOfPlane ξ 0 ≠ none`. Also state the existence of the plane law as a
   probability measure on `LocalMap`, in whatever form the frozen `IsPlaneLaw` needs; read `Frozen/Local/Weights_IsPlaneLaw.lean`.

## Placement

- **Modules.** New files `BipolarBusemann/Internal/LocalLimit/Exhaust*.lean` and
  `BipolarBusemann/Infrastructure/Walk/Fluct/Oscillation*.lean`. At most 1500 lines per file, with module headers.
- **Imports.** Never import a DRAFT_SORRY anchor or any provider.
- **Validation.** `lake build` per module, `#print axioms` in a probe (deleted afterwards), and a grep for forbidden
  constructs.
- **Hard rules.** `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/LocalLimit/Exhaust*.lean`, `Infrastructure/Walk/Fluct/Oscillation*.lean`, and
`.lake/probes/llb3b/`. A design worker is reading the repository at the same time.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. If you stop early, land 1 first, then 2.

Report: files, signatures, the exact deterministic exhaustion statement and its extra condition, commands and their
outputs, and axioms.
