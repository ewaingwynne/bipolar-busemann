# AU-IP: audit of sealed anchor `thm.lemma_3_11.v1` (`BipolarBusemann.lemma_3_11`)

Auditor: fresh Sonnet. Source: Lemma 3.11 (PDF p. 30; `paper.txt:L1812-1820`) and Appendix B (PDF p. 52-53), read against the PDF image.

## Pin
- Manifest entry `thm.lemma_3_11.v1`, state SEALED, range `paper.txt:L1812-1820`, export `BipolarBusemann.lemma_3_11`.
- `leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_3_11 BipolarBusemann.lemma_3_11` gives `6d56ced4...251d41`, equal to manifest `abi_sha256`.
- All 31 `definition_closure` files hash to the manifest values. Since 8d25a12 none of them changed in bytes. (`Infinite/stage.lean` changed, as a docstring line number only, and is not in the closure.)
- `git diff 8d25a12 2b20155 -- Frozen/Anchors/lemma_3_11.lean`: one line, `by sorry` -> `by exact BipolarBusemann.Internal.lemma_3_11 W μ hμ P B hB hcont hind`.

## Source reconstruction (PDF)
Premises: ν satisfies (1.9) (the `Weights` structure); law P̂_(0,0) (`IsQuadrantLaw W 0 μ`). Conclusion: the process
`{n^{-1/2}(L̂([tn])/σ_L, R̂([tn])/σ_R)}_{t≥0}` converges in law in the topology of uniform convergence on compacts of [0,∞) to
`(A, ρA + √(1-ρ²)B)`, with A a 3d Bessel process from 0 and B an independent standard 1d BM.
- Normalisation: the PDF has `[tn]` (integer-part brackets), Lean uses `⌊n t⌋₊`. `ZwalkN ζ 0 = (0,0)`, matching "started from (0,0)". The `√n` divides each coordinate, with σ_L, σ_R the standard deviations of ν. In `diffusiveWalk` the denominator is `σ * √n`. Both agree with the paper.
- Limit: `conditionedLimitPath ρ B ω t = (√(B0²+B1²+B2²), ρ·√(...) + √(1-ρ²)·B3)`. A is a 3d Bessel from 0, built from three independent standard BMs. B3 is independent. ρ is the correlation of (L,R) (`Weights.rho = cov/(σLσR)`), the same ρ that normalises the steps. This matches the paper's "Equivalently" clause. Appendix B's transformation T has unit covariance, so the limit has first coordinate Bessel and correlation ρ, consistent.
- Carrier and topology: `UniformOnFun ℝ≥0 (ℝ×ℝ) {K | IsCompact K}` is uniform convergence on compacts, with the Borel σ-algebra from the frozen instances (`borel _`, `BorelSpace := ⟨rfl⟩`). `TendstoInDistribution` is Mathlib's weak convergence of laws. This is the paper's topology. The step path is non-separable-valued, but the proof is sealed and axiom-clean, so truth is not in doubt.
- Quantifying over an arbitrary probability space `(Ω', P)` carrying four independent BMs is faithful: the limit law depends only on the joint law of the four BMs. Everywhere-continuous B means the limit lies in the (separable) continuous paths with a determined law, so nothing is lost.
- `pp.explicit`/`#print` after elaboration: `diffusiveWalk = fun σL σR n ζ t => (↑(ZwalkN ζ ⌊↑n*t⌋₊).1 / (σL*√↑n), ↑(ZwalkN ζ ⌊↑n*t⌋₊).2 / (σR*√↑n))`. `IsBrownianReal` is a Mathlib structure: `IsPreBrownianReal` (finite-dim laws, B_0 = 0 via projectiveFamily) plus a.s. continuity. The junk value at n = 0 (division by 0) is irrelevant to the limit.

## Five-bin binder table
| Binder | Bin | Citation |
|---|---|---|
| `W : Weights` | SOURCE (standing ν satisfying (1.9), (1.8)) | paper (1.8)/(1.9), L1812 "Suppose ν satisfies (1.9)" |
| `μ : Measure (ℕ → Step)` | TYPING | law of the walk under P̂_(0,0) |
| `[IsProbabilityMeasure μ]` | TYPING | μ is a law |
| `hμ : IsQuadrantLaw W 0 μ` | SOURCE | "under P̂_(0,0)" (h-transform (3.3)-(3.4)); not hiding extra premises (a literal def; existence by sealed `exists_unique_quadrantLaw`) |
| `Ω'`, `[MeasurableSpace Ω']`, `P`, `[IsProbabilityMeasure P]` | TYPING | space carrying the limit process |
| `B : Fin 4 → ℝ≥0 → Ω' → ℝ` | TYPING | four processes (A from three, B the fourth) |
| `hB : ∀ i, IsBrownianReal (B i) P` | SOURCE | "standard BM"; A is 3d Bessel, B standard 1d BM |
| `hcont : ∀ i ω, Continuous (B i · ω)` | SOURCE | the standard definition of Brownian motion has continuous paths; it is a harmless strengthening of Mathlib's a.s. continuity (does not restrict the limit law; inhabited) |
| `hind : iIndepFun ... P` | SOURCE | "an independent standard BM"; A built from independent coordinates |

Counts: SOURCE 5 (W, hμ, hB, hcont, hind), TYPING 4 rows, STANDING 0, RULED 0, EXCESS 0.
Carrier/topology/limit come from sealed-surface definitions approved under R4; ERRATA R1 (Lemma 3.11 formalized in full) respected.
No hypothesis `μ`-measurability, tightness, or fdd convergence appears; the provider removes measurability of B itself via `exists_measurable_modification`.

## Inhabitation
Transient probe (deleted) elaborated:
`obtain ⟨μ,⟨hp,hμ⟩,-⟩ := exists_unique_quadrantLaw W 0; obtain ⟨Ω,_,P,B,hP,hB,hind,hcont,-,-⟩ := Infrastructure.Brownian.exists_four_independent_bm; have := @lemma_3_11 W μ hp hμ Ω _ P hP B hB (fun i ω => hcont i ω) hind`
Compiled via `lake env lean` with no errors (for every `W`). INHABITATION: OK for each Weights W. Not checked here: that `Weights` itself is inhabited (owned by the Weights audits).

## Seal
- Only the proof body differs from baseline 8d25a12 (diff above); proof is a one-line `by exact Internal.lemma_3_11 ...`.
- Provider `Internal/Anchors/lemma_3_11.lean`: modification to everywhere-continuous measurable version, then `Walk.lemma_3_11_core`, then `TendstoInDistribution.congr`. Hypotheses identical to the frozen statement; none added.
- Closure of the provider: 141 project modules; none is a DRAFT_SORRY anchor or its provider (manifest check: 18 drafts); none contains `sorry`, `native_decide`, `maxHeartbeats`, or line-initial `axiom`/`unsafe`.
- `python3 -I tools/quiver_scan.py`: `quiver scan: 222 carrier/instance occurrences; suspicious: 0; QUIVER SCAN OK`.
- No full build run; the frozen module was loaded from existing build artifacts by `lake env lean`/leanprobe.
- PROVENANCE: the vendored Brownian files (Stopping, StrongMarkov, Rotation, Schauder, SchauderCovariance, GaussianMax, GaussianLimit, LevyCiesielski, Wiener) all have rows. Brownian files without rows (BesFdd, WienerPlanar, WienerProduct, FddMarkov, Reflection, BesFeller, OrthogonalBes, KilledBM, Bes3Kernel, DoobTransform) do not exist in `~/directed-distance-ust`, so they are project-authored. Not individually reviewed.

## AXIOMS
`leanprobe.py axioms ... lemma_3_11`: `[propext, Classical.choice, Quot.sound]`; `leanprobe.py externals`: status PROVED, externals [], closure_size 66760.

## Findings
No failures. Minor notes: (1) the PDF writes `[tn]` and the Lean floor `⌊tn⌋₊` is the standard reading. (2) `hcont` is everywhere-continuity, stronger than Mathlib's a.s. `IsBrownianReal.cont`, but equals the textbook definition and does not change the limit law. (3) The conclusion does not mention "conditioned to stay in the closed right half plane" separately; that is the paper's "Equivalently" clause and is implied by A ≥ 0. (4) `|ρ|<1` is not a hypothesis (S3-P7 says it follows from (1.3)); for |ρ|=1 the formula would still be defined.

DECLARATION_FIDELITY: PASS
BINS: SOURCE=5 TYPING=4 STANDING=0 RULED=0 EXCESS=0
INHABITATION: PASS (exists_four_independent_bm + exists_unique_quadrantLaw compile into the exact statement)
SEAL: PASS (proof-body-only; ABI hash matches; closure hashes match)
AXIOMS: PASS ([propext, Classical.choice, Quot.sound])
STATUS: PROVED
