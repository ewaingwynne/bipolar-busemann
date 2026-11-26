# Survey B — random-walk / conditioned-walk / probability tools for the BGW26b formalization

Read-only survey. Roots: `DD` = `~/ext-src/dlqg1/DirectedDistances/` (DLQG1, Lean v4.36.0-rc2, Mathlib 9d581dff);
`UST` = `~/directed-distance-ust/DirectedUST/`; `ML` = `~/directed-distance-ust/.lake/packages/mathlib/Mathlib/`.
Paper cites are `paper.txt:Lx`. Earlier survey `~/directed-distance-ust/review/M0-dlqg1-api.md` was read; not repeated.

**Closure method.** `tools/closure/clos.py` (run `python3 -I clos.py <Module>...`).
It parses the header `import` / `public import` / `meta import` lines of each `.lean` file, follows only modules under
`DirectedDistances.` or `DirectedUST.` (cross-package for UST -> DD), and sums `wc -l` of the closure. "mods" = number of project modules,
Mathlib is not counted (the "extern-direct" count it prints is only the number of distinct Mathlib modules named directly by the closure and is
a lower bound on Mathlib weight). These are upper-bound estimates of what must be built; nothing was built. Comment-only lines are counted.

---------------------------------------------------------------------------------------------------

## 0. Headline findings

1. **BG25 Lemma 4.12 (`walk_bdy_sum`) does NOT use the Brownian limit Lemma 4.11 at all in DLQG1.** `lem_cond_walk_bm` has no consumer
   except itself (`grep -rln lem_cond_walk_bm` -> only `Paper/Section4/CondWalkBM.lean` and its provider). Lemma 4.12 is proved from
   (a) an exact h-transform/Pitman identity specific to the 3-step walk, (b) Mathlib's scalar CLT + Cramér–Wold for the *unconditioned*
   walk, (c) a Doob-maximal-inequality exponential tail, (d) product-over-blocks chaining, (e) exact h-transform barrier probabilities with
   `U(x)=x+1`. Consequence: the paper's "replace [BG25, Lemma 4.11] by Lemma 3.11" has **no Lean counterpart to port**.
2. **`lem_cond_walk_bm` takes Brownian motion as a hypothesis** (`W₄ : Measure C(ℝ≥0, Fin 4 → ℝ)` with `IsBrownianReal` for each coordinate + independence);
   Bessel-3 is *defined* as the radial part of a 3-d path law; nothing is constructed in DLQG1. Everything is bounded-step, 3-step-walk, Pitman-based.
3. **`U(x)=x+1` is baked into ~48 files** of `DD/RandomWalk` (grep `+ 1) / ((`), starting at the exact RN density of `conditionedVectorPathLaw`.
   There is no generic h-transform, no ladder process, no Wiener–Hopf, no renewal theorem, no Sparre-Andersen, no local limit theorem, no
   Rosenthal, no large-deviation machinery anywhere in DD, UST or Mathlib@pin (greps below).
4. **Generic and cheap to import** (all measured): `UST/Infrastructure/Walk/StrongMarkov.lean` + `IIDShift.lean` (564+123 lines, Mathlib-only closure):
   strong Markov at a coordinate stopping time and i.i.d. blocks between iterated stopping times for *any countable* step space `α` with
   `iidLaw ν = Measure.infinitePi (fun _ : ℕ => ν)`. This is exactly Lemma 4.3 / the excursion-i.i.d. need, and it is the single most valuable import.
   Also: `DD/Probability/IIDHewittSavage.lean` (469 lines), `CutIndependence`, `IndependenceTwoSided`, `CountableMarkovTrajectory` (279),
   `RenewalCountDichotomy` (295), `UST/.../Brownian/{LevyCiesielski,Stopping,StrongMarkov}` (BM existence + strong Markov, 874 + 921 lines),
   `UST/.../LimitTheory/HeavyMaxL2.lean` (Kolmogorov's inequality, bounded increments).
5. **MISSING everywhere** (ranked hardest first in §6): [DW20]-type conditioned invariance principle for unbounded-step 2-D walks in a cone;
   local limit theorem [Sto67]; Wiener–Hopf `E[H_1]<∞` + renewal theorem (Lemma 3.9); persistence lower bound `P[L_j≥0, j≤n] ≳ n^{-1/2}` (needed
   to replace the Pitman identity); [Ber93] Thm 2.3/2.4(i); Rosenthal; large deviations for empirical measures; Donsker/FCLT with only `2+η` moments.

---------------------------------------------------------------------------------------------------

## 1. DLQG1: BG25 Lemmas 4.9–4.12 and Prop 4.3 — exactly what is proved and how

All Paper-layer files are 1-line wrappers `by exact DirectedDistances.PaperProofs…` (modules under `DD/Paper/Section4/`, 40–70 lines each).

| BG25 | Paper-layer decl (file:line) | wc -l (Paper file) | closure of Paper file |
|---|---|---|---|
| Lemma 4.9 | `Paper.Section4.renewal` (`Renewal.lean:40`) + `renewalTime_characterization` (`RenewalTimeCharacterization.lean:30`), `existsUnique_renewalTime`, `renewalTime_cutVertex_rank` | 57 | 53 mods / 6224 lines |
| Lemma 4.10 | `conditioned_walk_barrier_probability` (`WalkPosProb.lean:31`) | 50 | 9 mods / 1548 lines |
| Lemma 4.11 | `lem_cond_walk_bm` (`CondWalkBM.lean:55`) | 71 | 58 mods / 14038 lines |
| Lemma 4.12 | `walk_bdy_sum` (`WalkBdySum.lean:30`) | 40 | 84 mods / 14830 lines |
| Prop 4.3 | `cut_vertex_infinite` (`CutVertexInfinite.lean:46`) | 56 | 404 mods / 142753 lines (pulls KMSW planar-map machinery; essentially all of BG25 §3–4) |

### 1.1 Lemma 4.10 (barrier probability) — exact finite counting, linear U
```lean
theorem conditioned_walk_barrier_probability :
  ∀ (x : ℕ) (y : ℤ) (ν : Measure (ℕ → ℤ × ℤ)) [IsProbabilityMeasure ν]
    (hRN : ∀ n, ν.map (fun q => fun j : Fin (n+1) => q j.val) =
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin 3))).map (lazyTwoDimensionalPrefix (x:ℤ) y)).withDensity
        (fun q => if ∀ j, 0 ≤ (q j).1 then ENNReal.ofReal ((((q (Fin.last n)).1 : ℝ) + 1) / ((x : ℝ) + 1)) else 0))
    (s : ℕ), s ≤ x → ν.real {p | ∀ j, (x:ℤ) - s ≤ (p j).1} = ((s:ℝ)+1)/((x:ℝ)+1)
```
`ν` is **any** law whose finite prefixes have the explicit RN density `(L_n+1)/(x+1)·1{L≥0}` w.r.t. the 3-step walk (this is the h-transform, U(x)=x+1).
Proof (`DD/RandomWalk/ConditionedSourceBarrier.lean`, 103 lines): `scalarLazyPrefix_barrier_real` (`LazyScalarPrefixBarrier.lean`, 90 lines) computes
the finite-horizon killed average `lazyWordKilledAverage` by exact finite counting on `Fin n → Fin 3`, then `tendsto_lazyWordKilledAverage_endpoint_weight`
(`RandomWalk/LazySurvivalProbability.lean`) passes to the limit; continuity of measure from above. No martingale / optional stopping.
**For BGW26b**: statement is hard-wired to `Fin 3` and `(x+1)`. The *proof idea* for general U (Lemma 3.10 = [CC08, 4.1]) is instead: U harmonic on the killed
walk + optional stopping at exit below `x−s` — PATTERN only, and U-harmonicity itself (the Wiener–Hopf/renewal-measure identity) is MISSING.

### 1.2 Lemma 4.11 (`lem_cond_walk_bm`) — Brownian measure is a HYPOTHESIS, limit is a pushforward
```lean
theorem lem_cond_walk_bm (W₄ : Measure C(ℝ≥0, Fin 4 → ℝ)) [IsProbabilityMeasure W₄]
    (hB : ∀ i : Fin 4, IsBrownianReal (fun t (p : C(ℝ≥0, Fin 4 → ℝ)) => p t i) W₄)
    (hI : iIndepFun (fun i (p : C(ℝ≥0, Fin 4 → ℝ)) => pathCoordinate p i) W₄) :
    TendstoInDistribution (fun n z => (UniformOnFun.ofFun {K | IsCompact K} (diffusiveStep n z) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}))
      atTop (fun p => UniformOnFun.ofFun {K | IsCompact K} (conditionedBrownianPath p)) (fun _ => conditionedVectorPathLaw 0 0) W₄
```
* Limit random object = `conditionedBrownianPath p = brownianMix (radial3Path (firstThreePath p)) (pathCoordinate p 3)` (`DD/RandomWalk/ConditionedLimitPathLaw.lean:66`),
  i.e. radius of 3 independent BMs (BES(3), `bessel3PathLaw W₃ := W₃.map radial3Path`, `Probability/PitmanBessel3.lean:186`) mixed with a 4th BM with the 3-step-walk-specific
  coefficients (`sqrt(2/3)(A, √3 B/2 − A/2)`, hard-coded). **No Brownian measure is constructed in DLQG1** (`PitmanBessel3.lean` ~l.217: "existence … is a separate obligation").
  (UST does construct one: `exists_wiener` on the subtype `ContPath`, *not* on `C(ℝ≥0,ℝ)` — a carrier mismatch to bridge.)
* Proof route (files `RandomWalk/Lemma411Final.lean` 253 l, `Lemma411StepTransfer.lean` 304 l, `ConditionedLimitAssembly`, `Probability/PitmanBessel3{,B..O}.lean`
  ~13k lines): the conditioned walk is the **Pitman image of the free walk** (`map_vectorPitman_codeWalk`, `RandomWalk/IIDVectorWalk.lean:159`), so convergence =
  FCLT for the free bounded 3-step walk (`IIDWalkFunctionalConvergence`, closure 39 mods / 8914 lines; tightness via a 4th-moment criterion
  `isTightMeasureSet_restrict_of_norm_fourth_moment` + fdd via Mathlib CLT/Cramér–Wold) + a continuous-mapping step through `scalarPitman` + identification of
  `2M−X` with BES(3) **through the endpoint law only** (sinc-transform characterization, `PitmanBessel3E/G`: `scalarPitman_endpoint_identDistrib_radial3`), not via the full Pitman theorem
  (whole-path Pitman recorded as an OPEN docstring block).
* **Not reusable** for BGW26b: Pitman identity fails for a general 2-D step law; 4th moments assumed (bounded steps); coefficients fixed.
  Verdict: MISSING (this is the [DW20] input). Closest reusable: `scalarPitman`/`radial3Path`/`brownianMix` definitions (`PitmanBessel3*.lean`, 2 mods/399 lines for `PitmanBessel3.lean`)
  to *state* the Bessel(3) limit; PATTERN only for proofs.

### 1.3 Lemma 4.12 (`walk_bdy_sum`) — how it works, and which consequence of 4.11 is "consumed"
```lean
theorem walk_bdy_sum :
  ∑' n : ℕ, conditionedVectorPathLaw 0 0 {p | (∀ j, j < n+1 → (p (n+1)).2 ≤ (p j).2 - 1) ∧ ∀ j, n+1 ≤ j → (p (n+1)).1 ≤ (p j).1} = ∞
```
Proof chain (provider `PaperProofs/Section4/WalkBdySum.lean` -> `RandomWalk/BlockBoundUnconditional.lean:44 conditionedVectorPathLaw_tsum_success_eq_top`):
1. **Block bound** `conditionedVectorPathLaw_blockProb_of_tail` (`BlockBoundAssembly.lean:74`): `∃ q>0, ∀ N ≥ 100, q ≤ P̂[E_N]` with
   `E_N = {√n/100 ≤ L̂_n ≤ 100√n (N/2≤n≤N), R̂_n ≥ −√N (n≤N/2), R̂_N ≤ −2√N}`. This *is* the quantitative content the paper extracts from Lemma 3.11/4.11
   (positive probability of a fixed open "tube" at all scales uniformly in N). It is built by:
   * deterministic inclusion `vectorPitman_mem_block_of_tube` (`TubeBlockEvent.lean:116`): a tube for the **free** walk maps under the Pitman flip into `E_N`;
   * `iidTube_real_le_conditionedBlock` (`BlockBoundAssembly.lean`, via `map_vectorPitman_codeWalk`): `P̂[E_N] ≥ P_free[tube]`;
   * free-walk tube mass `iidCodeWalk_eventually_tube_mass_of_tail` (`IIDWalkTubeAssembly.lean:769`): chop `[0,N]` into K=3,276,800 blocks, per-block endpoint-window lower bound
     from the **CLT** (`iidCodeWalk_endpoint_open_lower_bound`, `IIDWalkEndpointCLT.lean:287`; uses `Mathlib.Probability.CentralLimitTheorem` + `CramerWold`) times a
     within-block maximal tail, then multiply over independent blocks (`iIndepFun_codeWalk_blocks`); small cases `N<N₀` by positivity `conditionedVectorPathLaw_recordBlock_pos` (`BlockEventPositive.lean:166`);
   * within-block maximal tail `iidCodeWalk_blockMax_tail` (`IIDWalkMaximalTailBound.lean:439`): `≤ 4·exp(−a²/(2m))` by Mathlib `MeasureTheory.maximal_ineq` applied to the exponential
     submartingale (`coordExpProcess_submartingale`); needs |step| ≤ 1.
2. **From block bound to divergence** `conditionedSource_tsum_success_eq_top_of_blockProb` (`SuccessSumAssembly.lean:54`): takes **any** `ν` with the explicit RN density (`hRN0`),
   counts "regular records" in the block event (`sqrt_le_card_regularRecords_of_block`, `RecordBlockCount.lean:25`; `block_sum_lower_bound_of_block_prob`) and multiplies by the **future-barrier probability
   `1/(x+1)`** (Lemma 4.10 joint form `regularRecord_futureBarrier_joint_lower`, `RegularRecordBarrier.lean:27`), then `Probability/WeightedHalfBlockMass.lean` (weighted sum ≥ Σ 1/√n type divergence).
   So Lemma 4.10 (exact, U linear) **is** consumed; Lemma 4.11 is not.
3. Prop 4.3: `ae_infinite_of_geometric_count` (`Probability/RenewalCountDichotomy.lean:186`, generic) + Lemma 4.9 regeneration (`hrenew`) + KMSW cut-vertex dictionary.

**Could the consumed consequence be obtained for a general walk by elementary means?** Partially.
* *Within-block maximal tail*: with finite variance, Kolmogorov (Doob on `S_j²`) suffices because K is free (error `400σ²/K`); `kolmogorov_max` exists (UST `LimitTheory/HeavyMaxL2.lean:149`) but assumes bounded increments `|Y i|≤B`;
  the unbounded-L² version is a small modification (Mathlib `maximal_ineq` on the submartingale `S_j²`). With only `2+η` moments L² suffices for this step. Rosenthal is *not* needed here (it is needed in Appendix A).
* *Endpoint-window lower bounds + block product*: PATTERN-portable (2-D CLT via Mathlib scalar CLT + Cramér–Wold; requires a non-degenerate covariance; the paper's walk has correlation ρ and the window must be open in the *image* of the covariance — fine if ρ∈(−1,1)).
* *The missing link* is the transfer free-walk-tube → conditioned-walk event, which DLQG1 does by the exact Pitman identity (false for a general ν). The general replacement is the h-transform density
  `dP̂|_{F_N}/dP = U(L_N)·1{L_j≥0, j≤N}` (Lemma 3.10 / (3.3)), giving `P̂[E_N] = E[1_{E_N} 1_{stay} U(L_N)]`. A uniform lower bound then needs **`P[L_j ≥ 0 ∀ j ≤ N/2, L_{N/2} ≈ c√N, tube] ≳ N^{-1/2}`** — a
  persistence estimate. I could not find an elementary derivation: the skip-free hitting-time theorem applies to *first passage upward of L* (`P[τ_k=m]=(k/m)P[L_m=k]`), and by time reversal
  `P[L_j≥0 ∀ j≤n, L_n=k] = Σ_m P[τ_k=m]·P[return to 0 staying ≤0 in n−m steps]` — a renewal recursion that needs the *local* limit theorem `P[L_m=k] ≈ c/√m` (Stone/Gnedenko, aperiodicity) and a
  strong-renewal-type input at index 1/2 (borderline). Ballot/cycle-lemma bounds for `R` (downward skip-free) do not constrain `L`. Conclusion: the Pitman shortcut is unavailable; the honest
  route is [DW20]/Lemma 3.11 or Sparre-Andersen + LLT. This is the single biggest risk on the probability side and it coincides with Appendix A's need for [Sto67], so LLT must be built anyway.
* Also needs `c_U>0` (Lemma 3.9): only `c·x ≤ U(x) ≤ C·x` is used in the paper's adaptation. Upper bound `U(x) ≤ x+1` is trivial (H_k strictly increasing integers); lower bound needs `E[H_1]<∞`,
  i.e. Wiener–Hopf with finite variance — MISSING. (Elementary renewal theorem `N(x)/x → 1/E H_1` would follow from Mathlib `strong_law_ae` + inversion; Blackwell not needed for the used form.)

### 1.4 Lemma 4.9 (renewal) — regeneration by explicit RN cylinders, linear U again
`renewal m` (`Renewal.lean:40`): with `T = renewalTime m` (m-th time of the success event A_n∩B_n, defined in `RandomWalk/RenewalTimeCharacterization.lean` + `PaperProofs/Section4/RenewalTime*.lean`),
`condDistrib future history μf =ᵐ Kernel.const … (conditionedVectorPathLaw 0 0)` on `{T<⊤}` where history/future are `stoppedVectorHistory/Future`.
Proof: deterministic-word cylinder regeneration `RandomWalk/ConditionedVectorRegeneration.lean` (110 l; "future conditioned above its endpoint regenerates the zero-start law" — uses `(x+1)` multiplicativity), summed over a countable partition by
`Probability/CountableRegenerationAssembly.lean` (71 l, generic), `RenewalRandomTimeAssembly` (27 mods/3504 l), `ConditionedVectorMarkov`/`ConditionedStrongMarkov` (strong Markov of the conditioned chain; 454 l).
The paper says Lemma 4.9 is "verbatim"; in Lean this is a **PATTERN only**: the cylinder regeneration must be redone with general `U` (the identity `P̂_x[·| L̂≥x]=P̂_0(·−x)` follows from Doob h-transform composition, not from linearity).

---------------------------------------------------------------------------------------------------

## 2. Conditioned walk / h-transform / Pitman / [Ber93] in DLQG1

| item | location | generic in step law? |
|---|---|---|
| `markovTrajectory (κ : Kernel S S) [IsMarkovKernel κ] (s : S) : Measure (ℕ → S)` (`Kernel.traj` wrapper, `[Countable S] [MeasurableSingletonClass S]`), `markovHistoryKernel`, `markovTrajectory_map_fin_prefix_singleton`, `_ae_start`, `_ae_step` | `DD/Probability/CountableMarkovTrajectory.lean` (279 lines, closure 1 mod) | **YES, IMPORT.** Gives the conditioned chain `P̂` once a Markov kernel on `ℕ×ℤ` (state `(L,R)` with `L≥0`) is supplied. Mathlib already has `Kernel.traj` (`ML/Probability/Kernel/IonescuTulcea/Traj.lean:519`). |
| `conditionedVectorKernel : Kernel (ℕ × ℤ) (ℕ × ℤ)`, `conditionedVectorTrajectory`, `conditionedVectorPathLaw x y` (`ConditionedVectorTrajectory.lean:28`), `conditionedVectorPathLaw_map_prefix` (:144), `existsUnique_conditionedVectorLaw` (:192) | `DD/RandomWalk/ConditionedVector{Transition,Trajectory}.lean` | NO — transition `(x+2)/(x+1)`-type weights of 3 steps; **pattern** (characterize law by all-horizon RN density; existence+uniqueness) is the right template for P̂ with `U`. |
| `vectorPitman (z) (n)`, `vectorPitman_prefix_law`, `vectorPitman_law_eq_conditionedVectorPathLaw` (`VectorPitman.lean:18, :214, :277`); closure 21 mods/3602 lines | NO — exact fiber counting of lazy paths (`LazyPath.lean`: `lazyPhi`, `lazyPsi`, `card_lazyPhiFiber`) |
| `Paper.Section5.pitman_transform_conditioned_prefix_law` = BG25 Lemma 5.15 (`Paper/Section5/Pitman.lean`, closure 9 mods/1477) for L uniform on `{-1,0,1}`: law of `globalLazyPhi L` = `U(x)=x+1`-weighted free law | NO (3-point lazy walk only) |
| [Ber93] "replace jumps below the running minimum by +1 jumps ⇒ h-transform" | **absent** (grep `Bertoin|Ber93|ladder|Wiener.Hopf|Sparre|Doney|Caravenna` over DD+UST: only comments in `ConeProbLowerCorrected.lean`, `UIBHBOTConditionedRenewalSum.lean`, `UST/.../Mullin/Orientation/Step.lean`) | MISSING |
| `U(x)=x+1` usage | in the RN density at `ConditionedVectorTrajectory.lean:144ff`, `ConditionedSourceBarrier.lean`, `LazyScalarPrefixBarrier.lean`, `SuccessSumAssembly.lean:54`, `RegularRecordBarrier.lean`, `RecordBlockCount.lean`, `RenewalPrefixMass`, `ConditionedVectorRegeneration` … 48 files (grep `+ 1) / ((`) | hard-wired |

So there is **no** generic h-transform and no generic "replace jumps below the minimum" theorem. BG25 §5.5 identifies the concatenated-walk law by exact finite-prefix RN computations
(files `ConditionedFirstHit*`, `UIBHBOT*`, `PastMap*`: the heavy ~145k–340k-line closures `Paper.Section4.PastMap` 411 mods/145280 l, `Paper.Section5.FutureMapLaw` 984 mods/342100 l are map-level, not walk-level).
The new paper's [Ber93] step (§4.5, paper.txt:L2697-2860) is therefore new work: a bijection of excursion decompositions + law of the concatenated walk. A self-contained route for the *discrete* statement is conceivable
(countable-state, both laws characterized by finite-prefix densities `U(L_n)/U(x)` — compare the DLQG1 `conditioned_vector_law_unique` pattern), but it needs the harmonicity of `U`.

---------------------------------------------------------------------------------------------------

## 3. Generic probability tools in DLQG1 (and UST) for a general i.i.d. step law on a countable S ⊂ ℤ²

(Closures from `clos.py`. "G" = generic in the step law; "F3" = hard-wired to `ℕ → Fin 3`.)

| Need | Declaration (file:line) | G? | closure |
|---|---|---|---|
| i.i.d. law on `ℕ → S`, `ℤ → S` | **Mathlib** `Measure.infinitePi` (`ML/Probability/ProductMeasure.lean:354`), `iIndepFun_infinitePi` (`ML/Probability/Independence/InfinitePi.lean`); DD uses it only for `Fin 3` (`iidCodeMeasure`, `IIDVectorWalk.lean:34`; `wholePlaneIIDCodeMeasure : Measure (ℤ → Fin 3) := Measure.infinitePi …`, `TwoSidedIIDCodeMeasure.lean:24`, shift by `Measure.infinitePi_map_piCongrLeft`) | pattern | — |
| strong Markov, i.i.d. blocks | **UST** `Infrastructure/Walk/StrongMarkov.lean`: `abbrev iidLaw (ν) := Measure.infinitePi fun _ : ℕ => ν`; `IsCoordStoppingTime`; `strongMarkov_inter` (l.90); `iterTime`; `block τ k`; `iIndepFun_block` (l.361); `identDistrib_block`; `ae_iterTime_ne_top`; `flatten_block`. `[Countable α] [MeasurableSingletonClass α] [Nonempty α]`. | **G, IMPORT** | **2 mods / 564 lines**, Mathlib only |
| shift invariance, deterministic-time Markov | UST `Infrastructure/Walk/IIDShift.lean`: `measurePreserving_shiftN` (l.36), `prob_inter_shiftN` (l.81), `DepsBelow` | **G** | 1 mod/123 |
| strong Markov (DD) | `iidCodeMeasure_strongMarkov` (`RandomWalk/IIDCodeStrongMarkov.lean:240`) | F3 (superseded by UST version) | 28 mods/5215 |
| independence of increments from frontier | `indepFun_frontier_of_strongMarkov` (`Probability/FrontierIndependence.lean`) | F3 | 31/6148 |
| ℤ-indexed independence from cuts | `iIndepFun_of_indepFun_int_cuts` (`Probability/CutIndependence.lean:20`); `iIndepFun_int_of_two_sides` (`IndependenceTwoSided.lean:19`) | **G** | 1/69 ; 2/349 |
| shift-invariant ⇒ increments independent of future | `indepFun_increment_future_shifted` (`Probability/ShiftIndependenceInduction.lean:78`) | **G** (D : ℕ → Ω → ℤ) | 1/238 |
| Hewitt–Savage | `iid_sequence_hs_zero_one` (`Probability/IIDHewittSavage.lean:14`), `infinitePi_*` in `HewittSavage.lean` | **G** (any measurable `S`) | 2/469 |
| Kolmogorov 0-1 | Mathlib `measure_zero_or_one_of_measurableSet_limsup_atTop` (`ML/Probability/Independence/ZeroOne.lean:229`) | G | — |
| backward σ-algebra / tail triviality | `condExp_ae_eq_mean_of_trivial`, `tendsto_eLpNorm_condExp_iInf`, `integral_mul_eq_mul_integral_of_backward_factorization` (`BackwardIndependenceAssembly.lean`) | **G** | 1/238 |
| renewal-count dichotomy | `ae_infinite_of_geometric_count` (`RenewalCountDichotomy.lean:186`): geometric `μ{≥m+1}=μ{≥m}μ{≥1}` and `Σ μ(G n)=∞` ⇒ infinitely many; `lintegral_encard_setOf_mem` | **G, IMPORT** (this is the abstract step of Prop 3.3) | 1/295 |
| countable regeneration algebra | `map_restrict_iUnion_inter_eq_smul` (`CountableRegenerationAssembly.lean`), `condDistrib_ae_eq_const_of_restrict_map_eq_smul` (`ConditionalLawFromTests.lean`) | **G** | 1/71 ; 1/61 |
| countable Markov chain | `markovTrajectory` (see §2) | **G** | 1/279 |
| maximal inequality (exp-submartingale) | `iidCodeWalk_blockMax_tail` | F3, bounded | 25/4623 |
| Hoeffding (finite alphabet empirical) | `finiteAlphabetHoeffding` (`FiniteAlphabetHoeffding.lean:28`) | G in Fintype α | 1/218 |
| Kolmogorov max inequality | UST `kolmogorov_max` (`LimitTheory/HeavyMaxL2.lean:149`): independent, centred, `|Y i|≤B`; `ε² P[∃j≤m, ε ≤ |S_j|] ≤ Σ E Y_i²` | **G** (bounded) | 2 mods/722 |
| exp-moment maximal tail with 3/2 tail | UST `concentration_max_partialSum` (`Concentration.lean:467`), `heavy_max_bound` (`HeavyMax.lean:97`) | G but 3/2-tail specific | 1/526 ; 4/1239 |
| CLT | Mathlib `tendstoInDistribution_inv_sqrt_mul_sum` (`ML/Probability/CentralLimitTheorem.lean:77`, scalar, var 1); 2-D via Cramér–Wold as in `codeWalk_endpoint_clt` (`IIDWalkEndpointCLT.lean:243`) | pattern | closure of the DD file 23/4104 |
| FCLT (Gaussian) | `IIDWalkFunctionalConvergence` (DD) | F3, bounded, 4th moment | 39/8914 |
| renewal theory / Wald / duality-time reversal / LLT / ladder process | **none** (grep `wald|reversal|renewal theorem|ladder|local limit` in DD+UST; `Reversal.lean` in UST is a 4-step ballot peeling) | MISSING | — |
| two-sided Busemann/measurability pattern | UST `Internal/Thm15/Measurable.lean` (`measurable_busemannFn`, 265 l), `Infrastructure/Walk/StoppedMeasurable.lean` (57 l: functions of the prefix at a coordinate stopping time are measurable) | Step-bound (4-step), pattern | `StoppedMeasurable` closure 57 mods/14885 (drags Frozen preamble, see §4) |

---------------------------------------------------------------------------------------------------

## 4. `~/directed-distance-ust` (570 files, 108,865 lines)

Package: `lakefile.toml` `name = "directedust"`, `[[require]] mathlib v4.36.0-rc2`, `[[require]] DirectedDistances … rev 5c4602b`; `[[lean_lib]] name="DirectedUST" globs=["DirectedUST.+"]`
(no aggregator module by design). Sizes: `Infrastructure/` Brownian 13 files/3041 l; KMT 28/9964; LimitTheory 36/7988 (HeavyTail 28/6081); Mated 11/2819; Mullin 88/30754; Walk 6/1238.

**Important import hazard (measured).** Every module under `Frozen/` begins with the same 3-line DD preamble
(`DirectedDistances.DirectedPath.Extremal`, `Probability.WholeLineGlueLaw`, `Probability.SkorokhodFloorStep`) which costs **49 DD modules / 14,004 lines**.
So any UST module that imports a `Frozen/` file pays that (e.g. `Brownian.Wiener` 56 mods/15263 l; `Brownian.Planar` 58/15369; `Walk.StoppedMeasurable` 57/14885;
`LimitTheory.HeavyTail.TwoSided` 104/26257; `KMT.Planar` 101/26275). Modules with a clean Mathlib-only closure are listed first below.

| Area | Path : key declaration | Generic in step law? | lines | closure |
|---|---|---|---|---|
| i.i.d. strong Markov/blocks | `Infrastructure/Walk/StrongMarkov.lean` (`strongMarkov_inter` :90, `iIndepFun_block` :361, `identDistrib_block`, `IsCoordStoppingTime`, `iterTime`); `IIDShift.lean` | **YES** (countable α) | 441 + 123 | 2 mods/564 |
| BM existence | `Infrastructure/Brownian/LevyCiesielski.lean` (`lcMeasure`, `lcB`, `hasLaw_lcComb`, `lcProcess_brownianOn_one`) | YES (BM on [0,1]) | 212 | 5 mods/874 |
| BM on ℝ≥0 / Wiener measure | `Brownian/Wiener.lean:296 exists_wiener : ∃ μ : Measure ContPath, IsProbabilityMeasure μ ∧ IsBrownianReal (fun t ω => ω.1 t) μ ∧ (∀ᵐ ω ∂μ, ω.1 0 = 0)`, `isBrownianReal_wB`, `wMeasure` on `ℕ → LCSpace`; carrier `ContPath := {ω : ℝ≥0 → ℝ // Continuous ω}` (**not** `C(ℝ≥0,ℝ)`) | YES | 329 | 56 mods/15263 (Frozen preamble) |
| planar BM, two-sided | `Brownian/Planar.lean` (`exists_twoSidedPlanarBM`; `PlanarSpace := Bool × Bool → WSpace`), `Rotation.lean` (`isBrownianReal_rotate`) | YES (independent coordinates; correlated ρ would need a rotation/mixing — pattern in `Rotation.lean`) | 48 + 174 | 58/15369 |
| strong Markov for BM | `Brownian/StrongMarkov.lean:216 strongMarkov_increment_inter_ne_top (hB : IsBrownianReal B P) (hm) (hc : ∀ ω, Continuous (B · ω)) (hτ : IsStoppingTime (Filtration.natural B hm) τ) … P (A ∩ {τ≠⊤} ∩ {B(τ+s)−B τ ∈ G}) = P(A ∩ {τ≠⊤}) * gaussianReal 0 s G`; `Stopping.lean` (`hitLE`, `hitLEFrom`, `dyadicApprox`, `isStoppingTime_hitLEFrom`) | YES | 237 + 342 | 2/579 ; 1/342 — clean (needs only Mathlib) |
| BM maxima/oscillation | `Brownian/Oscillation.lean:147 brownian_sup_tail`, `bm_oscillation_tail`; `GaussianMax.lean` | YES | 261+173 | small |
| Bessel-type processes | **none** (grep `Bessel` in UST: 0 files). DD has the radial-part *definition* `radial3Path` / `bessel3PathLaw` (`Probability/PitmanBessel3.lean`, 399 l) | — | — | — |
| ballot / cycle lemma / hitting-time theorem | `Internal/Prop35/Ballot.lean` (246 l): `G k h`, `Q n a b` counts of 4-step walks in a quadrant, `Gz_succ`, `G_zero_right` (central binomial); `Internal/Prop35/Reversal.lean` (`P[n∈S] ≥ 1/(n+2)`), `Infrastructure/Walk/QuadrantCount*.lean` (Catalan/shuffle lower bound `16^n ≤ 216 n^5 #E_n`) | **NO** (4-step simple walk, `Step` of size 4); no general skip-free hitting-time theorem, no Kemperman | 246 etc. | Ballot: 1 mod/246 |
| renewal-type arguments | `Internal/Prop35/Renewal{1,2}.lean`, `Section3/Lemma34.lean` (i.i.d. excursions between simultaneous running minima via `block`) | NO (4-step) but **pattern** for Lemma "excursions i.i.d." using `iIndepFun_block` | 117+179+276 | Lemma34: 74 mods/16499 |
| gambler's ruin / maximal Hoeffding | `Internal/Walk/RunningMin.lean:70 walkLaw_exists_coordSum_ge`, `walkLaw_forall_coordSum_lt_le` ("Donsker-free" `P[max_{j≤n} S_j<t] ≤ (t+1)/(s+t+1)+4(s+1)²/((∑c²)n)`) | NO (`walkLaw`, bounded c) but proof is a generic stopped-L² computation: PATTERN | 438 | 69/16318 |
| Hewitt–Savage use | `Internal/Section4/Tail.lean:180` calls DD `iid_sequence_hs_zero_one walkLaw (walkLaw.map (exc 0)) exc` with the perm-invariant set `A*` built from i.i.d. excursion lists | pattern | 184 | — |
| FCLT / Donsker | Gaussian: **none** in UST. Heavy-tailed (3/2-stable) two-sided FCLT `heavyTail_twoSided_fclt` (`LimitTheory/HeavyTail/TwoSided.lean:149`), uses DD Skorokhod J1 machinery | heavy-tail only (tail exponent 3/2); not for a Gaussian limit | 284 | 104/26257 |
| KMT strong coupling | `Infrastructure/KMT/*` (Chatterjee route; `OneDim.lean`, `Planar.lean` `exists_kmt_coupling`) | NO (±1 Rademacher walk) | 9964 | OneDim 24 mods/9112 |
| local limit theorem | **none** | — | — | — |
| Busemann/measurability | IA3 `Internal/Thm15/Measurable.lean` (`m1`, `busemannFn`, `measurable_busemannFn`, 265 l); IA4 `Internal/Thm15/Core.lean` (383 l, `lemma_3_2` path form, `exists_isBusemann`) — Mullin-map specific | NO (pattern: Busemann as `Nat.find`-defined measurable function at a stopping time) | 265+383 | 145 mods/22551 |
| independence Hewitt–Savage / stage CI | `Internal/Section4/*` (9.9k lines, Mullin-specific) | NO | — | — |

**Dependency mechanics (not tested).** UST is a Lake package; one can `[[require]]` it in addition to `DirectedDistances`. Lake builds per imported module, so importing only
`DirectedUST.Infrastructure.Walk.StrongMarkov` should build ~2 UST modules, but I have not run Lake (forbidden). Caveat: the repo has `Frozen/Anchors` with `DRAFT_SORRY`-quarantine rules
and a `tools/check.sh` gate; nothing in `Infrastructure/` I opened imports `Anchors`.
Cheapest safe option for the very small generic files (`IIDShift`, `StrongMarkov`, `HeavyMaxL2`, `Stopping`, `Brownian/StrongMarkov`): vendor/copy the file into the new project (all pure Mathlib, author is the same).

---------------------------------------------------------------------------------------------------

## 5. Mathlib at the pin (`ML` = `~/directed-distance-ust/.lake/packages/mathlib/Mathlib/`)

| Need | Present? | File : declaration |
|---|---|---|
| Doob/Kolmogorov-type maximal inequality | Doob's inequality for nonneg submartingales | `Probability/Martingale/OptionalStopping.lean:144 maximal_ineq (hsub : Submartingale f 𝒢 μ) (hnonneg : 0 ≤ f) {ε : ℝ≥0}`; `smul_le_stoppedValue_hittingBtwn` :115. **Kolmogorov's inequality for sums: absent** (UST proves a bounded version; DD has it `private`). |
| Hoeffding / Azuma | YES (sub-Gaussian MGF route) | `Probability/Moments/SubGaussian.lean:779 measure_sum_range_ge_le_of_iIndepFun` (Hoeffding), `:760 sum_of_iIndepFun`, `:895 HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`, `:915 measure_sum_ge_le_of_hasCondSubgaussianMGF` (Azuma-type). No maximal version (UST proved `walkLaw_exists_coordSum_ge`). |
| Strong law | YES | `Probability/StrongLaw.lean:787 strong_law_ae`, `:831 strong_law_Lp`, `:598 strong_law_ae_real` |
| CLT | YES, real-valued, i.i.d., variance 1 | `Probability/CentralLimitTheorem.lean:77 tendstoInDistribution_inv_sqrt_mul_sum`, `:122 …_sub` (general mean/variance version); multi-dim via `Probability/CramerWold.lean` |
| Lévy continuity / tightness / Portmanteau | YES | `MeasureTheory/Measure/LevyConvergence.lean` (`ProbabilityMeasure.tendsto_iff_tendsto_charFun` :214), `Measure/Tight.lean`, `Measure/Portmanteau.lean`. **Prokhorov (tight ⇒ relatively compact in C or D) / Arzelà–Ascoli path-space tightness**: not available (DD docstring `MomentTightnessContinuous.lean:~400` notes the needed Ascoli oleans absent); `Probability/Process/Kolmogorov.lean` defines only `IsKolmogorovProcess`, no Kolmogorov–Chentsov theorem. |
| Renewal theory / Blackwell / Wald | **NO** (`grep -rli renewal|wald` empty). Wald-type identity derivable from `Submartingale.expected_stoppedValue_mono` (`Martingale/OptionalStopping.lean:43`) + `OptionalSampling.lean`. |
| Product/infinite product measures | YES | `Probability/ProductMeasure.lean` (`infinitePiNat` :112, `infinitePi` :354), `Probability/Independence/InfinitePi.lean` (`iIndepFun_infinitePi`) |
| Markov kernels / Ionescu-Tulcea | YES | `Probability/Kernel/IonescuTulcea/Traj.lean` (`traj` :519, `trajFun` :472, `traj_apply`), `PartialTraj.lean`; `Kernel/Invariance.lean`, `Kernel/Irreducible.lean`; no Markov-chain theory (strong Markov, recurrence, h-transform) |
| Optional stopping / sampling | YES | `Martingale/OptionalStopping.lean`, `OptionalSampling.lean` (`stoppedValue_ae_eq_condExp_of_le`), `Process/Stopping.lean`, `Process/HittingTime.lean` |
| Zero–one laws, Borel–Cantelli | YES (Kolmogorov 0-1, `measure_limsup_eq_one` in `BorelCantelli.lean:70`); Hewitt–Savage: NO (DD has it) |
| BM definition & weak Markov | `IsPreBrownianReal`, `IsBrownianReal` (`Probability/BrownianMotion/Basic.lean:75, :302`), `IsPreBrownianReal.indepFun_shift` :253; **existence: no** (UST builds it) |
| Rosenthal / Marcinkiewicz–Zygmund; local limit; Sanov/Cramér large deviations | **NO** (`grep -rli 'rosenthal|local limit|sanov|large deviation'` -> only unrelated hits) |
| Donsker/FCLT; Bessel processes | NO |

---------------------------------------------------------------------------------------------------

## 6. Bottom line

### 6.1 New-paper item -> reusable declaration

Legend: IMPORT = usable as stated (step law enters only through generic hypotheses); PATTERN = copy the proof strategy/skeleton; MISSING = no usable analogue in DD/UST/Mathlib.

| New-paper item | Reusable declaration / status |
|---|---|
| Walk law on `ℕ → I`, `ℤ → I` (I countable ⊂ ℤ²) with i.i.d. steps ν | **IMPORT** Mathlib `Measure.infinitePi`; UST `iidLaw`; shift: `measurePreserving_shiftN`; ℤ-shift pattern `wholePlaneIIDCodeMeasure_map_shift` (uses `Measure.infinitePi_map_piCongrLeft`) |
| Strong Markov at τ_k (Lemma 4.3), i.i.d. excursions/blocks, `T_{k+j}=T_k+T_j∘θ_{T_k}` | **IMPORT** UST `strongMarkov_inter`, `iterTime`, `IsCoordStoppingTime.iterTime`, `iIndepFun_block`, `identDistrib_block`, `flatten_block` (564 lines). Pattern for stopping-time-ness: UST `Section3/Lemma34.lean` |
| Independence across cuts / two-sided / stationarity (Thm 1.7 (i),(ii)) | **IMPORT** `iIndepFun_of_indepFun_int_cuts`, `iIndepFun_int_of_two_sides`, `indepFun_increment_future_shifted` (DD, generic) |
| Hewitt–Savage / tail triviality | **IMPORT** `iid_sequence_hs_zero_one`; `condExp_ae_eq_mean_of_trivial`; usage pattern UST `Section4/Tail.lean` |
| Abstract "Σ P(G_n)=∞ + renewal ⇒ i.o." (Prop 3.3 final step) | **IMPORT** `ae_infinite_of_geometric_count` |
| Regeneration at renewal times (Lemma 4.9 / "verbatim") | PATTERN (`ConditionedVectorRegeneration`, `Renewal*`, `CountableRegenerationAssembly` generic part is IMPORT); needs general U |
| Strict descending ladder process (H,T), renewal function U (3.1)-(3.2) | MISSING (definitions easy: `iterTime` + stopping times; no theory) |
| h-transform law P̂ via kernel (3.3), P̂_z on `ℕ→ℤ×ℤ` | PATTERN + **IMPORT** `markovTrajectory` (needs the kernel `ν(x₂−x₁,y₂−y₁)·U(x₂)/U(x₁)`, Markov-ness requires U harmonic — MISSING) |
| `U` harmonic for killed walk; Lemma 3.8 (3.5) | MISSING (Wiener–Hopf type); Lemma 3.8 pattern = BG25 4.8 (`RenewalTimeCharacterization`, generic rank-enumeration infrastructure, 201 l, IMPORT for the combinatorial part) |
| Lemma 3.9 `U(x)/x→c_U` (renewal theorem + E H_1<∞) | MISSING. Pieces: `strong_law_ae` (Mathlib) for the elementary renewal theorem; `E[H_1]<∞` from finite variance (Wiener–Hopf/Feller XVIII.5) MISSING |
| Lemma 3.10 `P̂[L̂ ≥ x−s forever]=U(s)/U(x)` | PATTERN (`conditioned_walk_barrier_probability` for linear U via counting); general proof = optional stopping on the h-martingale: Mathlib `OptionalStopping` IMPORT + harmonicity MISSING |
| Lemma 3.11 invariance principle of P̂ ([DW20]) | MISSING. DD `lem_cond_walk_bm` only for bounded 3-step via Pitman; statement-level helpers `radial3Path`, `bessel3PathLaw`, `brownianMix`, `UniformOnFun` carrier are PATTERN for stating the limit. BM existence: UST `exists_wiener` (carrier mismatch) |
| Lemma 3.12 `Σ P̂[A_n∩B_n]=∞` | PATTERN: skeleton `conditionedSource_tsum_success_eq_top_of_blockProb` (generic in ν given the RN density; linear U); `sqrt_le_card_regularRecords_of_block` is deterministic but uses `n`-scaling of the 3-step coding; block-tube chaining pattern (`IIDWalkTubeAssembly`); real obstacle = persistence lower bound (§1.3) |
| Prop 3.3 (infinitely many cut vertices) | PATTERN (`BlockBoundAssembly`, `pitmanCodes_ae_infinite_cutVertices`, KMSW-specific) + IMPORT abstract step above |
| §4.5 excursion decomposition, `N_k^L, N_k^R` (4.7) | IMPORT i.i.d.-blocks machinery; stopping-times definitions new |
| [Ber93] Thm 2.3/2.4(i), duality (4.14), time reversal | MISSING (no generic time-reversal; UST `Reversal.lean` is 4-step ballot) |
| Appendix A: Rosenthal; Stone LLT [Sto67]; LDP for empirical measures [DZ10]; [GHS20, 3.13] locality | MISSING (Rosenthal, LLT, LDP). Hoeffding/Chernoff for finite alphabets: `finiteAlphabetHoeffding` (IMPORT only for empirical measures of a *finite* step set; for a countable I the Sanov-type bound is MISSING). Cone-prob lower bound DD `cone_prob_lower_corrected` is by an exact closed-form count for the 3-step walk (explicitly "instead of Denisov–Wachtel") — not reusable |
| Gaussian CLT/FCLT for the (L,R) walk with `2+η` moments | CLT: Mathlib scalar + Cramér–Wold IMPORT (`codeWalk_endpoint_clt` PATTERN). FCLT/Donsker: MISSING (DD FCLT is bounded-step with 4th moments + Skorokhod machinery; UST has only 3/2-stable) |
| Kolmogorov / Doob maximal inequalities | Doob: Mathlib `maximal_ineq` IMPORT; Kolmogorov (bounded): UST `kolmogorov_max` IMPORT/vendor; unbounded L²: easy PATTERN |
| BM tools needed to state limit theorems | UST `LevyCiesielski`, `Stopping`, `StrongMarkov` IMPORT (clean closures 874 / 342 / 579 lines) |

### 6.2 Inputs MISSING everywhere, ranked by (my estimate of) difficulty — hardest first

1. **Lemma 3.11 / [DW20] Thm 2 + Appendix B**: invariance principle for a 2-D walk (unbounded steps, `2+η` moments, correlation ρ) conditioned to keep `L≥0`. Needs: path-space tightness for non-bounded steps (no Kolmogorov–Chentsov/Prokhorov-on-C in Mathlib), a conditioned-BM/BES(3) identification (DLQG1 only gets BES(3) as an endpoint-law identification via Pitman with bounded steps), and the h-transform asymptotics `U(L_n)` ~ `c_U L_n`. Very hard (multi-thousand lines; DLQG1's bounded version is ~13k lines). **However** the paper only consumes a uniform positive tube probability (Lemma 3.12) — if the author accepts reproving 3.12 through a different route (below), the full invariance principle may be avoidable. Whether Lemma 3.11 is also used elsewhere (Theorem 1.6-type scaling statements) should be checked in the paper before deciding; I did not trace this.
2. **Persistence/tube lower bound for the conditioned walk** (replacement for the Pitman transfer): `P_0[L_j≥0 (j≤N/2), tube] ≳ N^{-1/2}`. Needs Stone's LLT + a renewal-type recursion (or Sparre-Andersen). Hard, and it **overlaps** with item 3, so effort is shared.
3. **Local limit theorem [Sto67]** (lattice, aperiodic case; general span needs care) for 1-D (and Appendix A: 2-D) walks with finite variance. Hard (Fourier-analytic; Mathlib has charFun/Lévy continuity, `ZeroOne`, but no LLT). Medium-hard if restricted to finite-variance i.i.d. and `ℤ`-valued with span 1 via characteristic functions.
4. **Wiener–Hopf: `E[H_1]<∞` for mean-zero, finite-variance L** and renewal-function facts (`U` harmonic for the killed walk, `U(0)=1`, `U(x)/x→c_U`). Medium: (a) harmonicity of `U` by a first-ladder decomposition and strong Markov (UST machinery makes this tractable); (b) `E[H_1]<∞` via the Spitzer/Feller argument (for upward skip-free L, ascending ladder height ≡1 may give a short special proof — I did not verify); (c) elementary renewal theorem from `strong_law_ae` is enough for `c·x ≤ U(x) ≤ C·x`.
5. **[Ber93] Thms 2.3 & 2.4(i)** (concatenated excursions with jumps below the minimum replaced by +1 jumps are h-transformed). Medium-hard: statement is a discrete identity of path laws; provable by comparing finite-prefix cylinder probabilities (pattern: DLQG1 `existsUnique_conditionedVectorLaw`) once U is harmonic; requires careful bijection of excursion decompositions.
6. **Rosenthal's maximal inequality** (for `2+η` moments): medium. Could be replaced by a truncation + Kolmogorov + Hoeffding argument if the paper's use only needs polynomial/sub-exponential rates (not verified; the sub-exponential lower bound of Prop 2.11 may force Rosenthal).
7. **Large deviations for empirical measures [DZ10] on a countable alphabet** (Appendix A, conditioned local limit): medium-hard for countable I; easy-ish if reduced to a finite truncation of I using `finiteAlphabetHoeffding` (IMPORT) plus tail control — not verified.
8. **Donsker/FCLT with only `2+η` moments** (if needed anywhere): medium; DD's fdd+tightness template covers bounded steps and needs a moment-based tightness criterion (4th moment today) — Kolmogorov–Chentsov/Ascoli must be supplied.
9. **Time reversal/duality for a general i.i.d. walk (4.14)**: easy (map under `i ↦ n−i`, `infinitePi_map_piCongrLeft`), but not packaged anywhere.
10. **Brownian measure on `C(ℝ≥0, ℝ^k)`** (carrier for DD-style limit statements): easy-medium (transfer `exists_wiener` from the subtype `ContPath`, product of independent copies, `IsBrownianReal` is already in Mathlib).

### 6.3 Things I could not verify
* Whether Lake builds only the imported UST modules when UST is a `require`d dependency (no Lake invocations allowed).
* Whether Lemma 3.11 is needed outside Lemma 3.12 in the new paper (I read only §3 text near L1742-1851, Appendix B headings, and §4.5 opening).
* That `kolmogorov_max` generalizes to unbounded L² increments in a few lines (expected from `maximal_ineq` but not tried).
* The correctness of the elementary-route sketch for persistence (hitting-time theorem + reversal + LLT); it is my derivation, flagged as a sketch.
* `LawInvarianceLimit.lean` (DD `Probability/`) is "generic" per the earlier survey but its closure is **524 modules / 171,104 lines** (it imports `PaperProofs.Section5.Prop516RootedLawConvergence`); do not import it.
