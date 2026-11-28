# Audit brief AU-IP: sealed anchor `BipolarBusemann.lemma_3_11` (Lemma 3.11, the conditioned walk's scaling limit)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly; read it in full first. Read
`P/CLAUDE.md` and `P/ERRATA.md`, in particular R1 (Lemma 3.11 is formalized in full) and the AUTO entries on the carrier
(the design's OQ1). Do not spawn subagents.

## Target

- **Anchor:** `thm.lemma_3_11.v1`, SEALED. The implementation is `BipolarBusemann.Internal.lemma_3_11`.
- **Baseline:** the freeze `8d25a12`. The seal commit is the latest commit touching
  `BipolarBusemann/Frozen/Anchors/lemma_3_11.lean`.
- **Source:** Lemma 3.11 in `P/source/paper.txt` (L1805–1825; the statement is at L1812), checked against the PDF `P/source/busemann.pdf`.
  The paper attributes it to [DW20]. Also read Appendix B, where the paper checks the [DW20] hypotheses.
- **Definitions in the closure:** `diffusiveWalk`, `conditionedLimitPath`, `Weights.sigmaL`, `sigmaR`, `rho`,
  `IsQuadrantLaw`, `ZwalkN`, the `UniformOnFun` carrier and its frozen `MeasurableSpace`/`BorelSpace` instances, and
  Mathlib's `IsBrownianReal`, `TendstoInDistribution` and `iIndepFun`.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - **Normalisation:** `diffusiveWalk` uses `n^{-1/2}(L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)`. Check against the PDF, including the
     floor and whether the paper starts at `(0,0)`.
   - **Limit:** `conditionedLimitPath ρ B` is `(A_t, ρ A_t + √(1−ρ²) B_t)`, with `A` the 3-d Bessel process built from
     three of the four BMs and `B_t` the fourth. Is that the paper's limit, with the same `ρ` (the correlation of the
     normalised steps)?
   - **Carrier:** the step path converges in `UniformOnFun ℝ≥0 (ℝ×ℝ) {compacts}` (uniform on compacts), in
     distribution. Is that the paper's topology? Is quantifying over an arbitrary probability space carrying four
     independent continuous BMs faithful?
   - **Hypotheses:** `hB`, `hcont` and `hind`. Are they SOURCE, TYPING or EXCESS? `hcont` (continuity for every `ω`) is
     stronger than "a.s. continuous". Decide whether that is a restriction of generality or harmless; inhabitation
     shows it is satisfiable.
3. **Inhabitation.** The hypotheses are satisfiable: four independent BMs with everywhere-continuous paths exist
   (committed `exists_four_independent_bm` in `Infrastructure/Brownian/WienerProduct.lean`), and the quadrant law exists
   (sealed `exists_unique_quadrantLaw`). Compile an `example`.
4. **Seal.** The only change from the baseline is the proof body. Run `lake build` and `leanprobe.py axioms`. Run
   `python3 -I P/tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the provider, `Internal/Walk/{Lemma311Modification,CondIdentTransfer,CondIdentMain}.lean`, and skim the IP1–IP5
     chain (`Infrastructure/Walk/{Donsker,Cond}/*`, `Infrastructure/Brownian/*`, `Internal/Walk/{Donsker,Comparison,CondTight,CondIdent,BesselConditioned}*`).
   - Confirm no smuggled hypothesis, and that no DRAFT_SORRY anchor or provider is imported.
   - Confirm that the vendored Brownian files have `PROVENANCE.md` rows.

Put transient checks in `P/.lake/probes/AU-IP/` and delete them afterwards. Run no full builds. Another worker writes
`Internal/Quadrant/Prop37*`; ignore it.

## Output

Write `P/review/audits/AU-IP-lemma311.md` with the skill's verdict lines and the commands and outputs behind each:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
