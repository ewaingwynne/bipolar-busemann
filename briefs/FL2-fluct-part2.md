# Brief FL2 — off-frontier infrastructure: fluctuation theory part 2 (FL6–FL8: ladder process, ladder law, U)

Same setting, reason and rules as `briefs/FL1-fluct-part1.md` (read it). Part 1 is DONE and committed:
`BipolarBusemann/Infrastructure/Walk/Fluct/{Basic,Example,Wald,Reversal,Persistence,Recurrence}.lean` — `SkipFreeStepLaw p`,
`walkSum`, `stepVar`, `upProb`, Wald I/II (`wald_integral`, `wald_sq_integral`), reversal (`measurePreserving_revSeq`,
`sum_posProb_mul_negProb`), `persistProb_le`, `negTime`, `ae_negTime_ne_top`, recurrence `measure_exists_walkSum_ge_one`.
Reuse them; do not edit them except to add small missing lemmas (report every change).

Mathematics: `review/plans/fluctuation-design.md` §2, Lemmas F3, F4, F5 (a)–(f), with the S3 correction F5(e): the limsup
bound is 1/(μ − E[H; H > K]). Prove:
- **FL6 (F3)** the strict descending ladder process (3.1): T_0 = 0, H_k = −S_{T_k}, T_{k+1} = min{j > T_k : S_j < −H_k};
  all T_k a.s. finite stopping times; the increments (H_{k+1} − H_k, T_{k+1} − T_k) are i.i.d. with the law of (H_1, T_1)
  (use the vendored `iterTime`, `block`, `iIndepFun_block`, `identDistrib_block`); H_k ≥ k.
- **FL7 (F4)** Green function g(e) := Σ_t P[S_t = e, T > t] = 1/ν₁ for every e ≥ 0 (via reversal + strong Markov at the
  first hitting time of e, which is a.s. finite by recurrence), the exact law P[H_1 = j] = P[a ≤ −j]/ν₁ (j ≥ 1), and
  E[H_1] = σ²/(2ν₁) (finite).
- **FL8 (F5)** the renewal function U(x) := Σ_{k ≥ 0} P[H_k ≤ x] ((3.2); define it ℝ≥0∞- or ℝ-valued — state which and show
  finiteness): (a) U(0) = 1, monotone, U(x) ≤ x + 1; (b) the renewal equation U(x) = 1 + Σ_{j=1}^{x} h(j) U(x − j);
  (c) subadditivity U(x + y) ≤ U(x) + U(y) and |U(x + a) − U(x)| ≤ U(|a|); (d) (x + 1)/μ ≤ U(x) with μ = E H_1 (Wald for the
  ladder sums at η_x := inf{k : H_k > x}); (e) U(x)/x → 1/μ = 2ν₁/σ² (Lemma 3.9 of the paper, `Filter.Tendsto … atTop`);
  (f) harmonicity: for every x ≥ 0, Σ_{a ≥ −x} p{a} U(x + a) = U(x) (the input for the conditioned law P̂).
Statements should be about `p : Measure ℤ` with `[SkipFreeStepLaw p]`; U should take x : ℕ (levels ≥ 0).

Placement: new modules under `BipolarBusemann/Infrastructure/Walk/Fluct/` (e.g. `Ladder.lean`, `LadderLaw.lean`,
`Renewal.lean`, `Harmonic.lean`), each ≤ 1500 lines, `module` headers as in part 1.
Validation: `lake build` of each new module; `#print axioms` of the main theorems ⊆ {propext, Classical.choice, Quot.sound}
(probe in `.lake/probes/fl2/`, deleted afterwards); grep: no `sorry`/`admit`/`axiom`/heartbeat options.
You own ONLY new files in `BipolarBusemann/Infrastructure/Walk/Fluct/` (plus small additions to part-1 files, reported) and
`.lake/probes/fl2/`. Another worker is editing `.lake/probes/surface/` — do not touch it. Hard rules `briefs/_hard_rules.md`.
Stop condition: FL6–FL8 proved and building, or 4 hours — then report exactly what is proved, what is missing, and the
obstruction. Report: files, exact Lean signatures of the main theorems, approach, commands + outputs, axioms.
