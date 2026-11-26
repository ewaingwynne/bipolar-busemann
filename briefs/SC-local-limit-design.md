# Brief SC — design spike C: Prop 2.11 (local limit), Lemma 2.14 (reflection), and transporting it (Prop 4.1, Arg. 4.9)

Goal: a Lean-oriented proof design `review/plans/local-limit-design.md` for (A) Prop 2.11 with Appendix A, (B) Lemma 2.14,
(C) the transport of the reflection symmetry in the first statement of Prop 4.1, Argument 4.9, Lemma 4.10, Prop 1.8 and
Lemma 4.12, and (D) the measurability of the map-valued random variables (extraction into `LocalMap`). Statements are
fixed elsewhere (frozen surface in preparation); you design proofs and the intermediate lemmas.

Ownership: ONLY `review/plans/local-limit-design.md`, a new `tools/ref/locallimit.py` (standard library; import
`tools/ref/kmsw.py`, `kmsw_inverse.py`, `quadrant.py` read-only), untracked probes under `.lake/probes/spikeC/` (delete at
the end). Hard rules `briefs/_hard_rules.md`; no commits, no subagents, no background processes. Another worker is writing
`.lake/probes/surface/`; do not touch it.

Read: `CLAUDE.md`, `PLAN.md` §§5–6, `ERRATA.md` (AUTO-1..12, all S-findings), `review/source-audit/S2.md` (P3, P5, P6,
P13, Q1–Q3 — Appendix A analysis), `S4.md` (the reflection analysis and the intermediate statements IS-1..IS-5),
`review/plans/carriers.md` Rev 2 (§§4, 6: walk-built infinite maps with persistent ids, `LocalMap`, `RestrictRel`,
extraction `Option LocalMap`, stub balls, root = tail dart), `review/audits/AU-carriers-2.md` (F-items), `review/plans/
thm25-design.md` (finite bijection and mirror weights), the paper §2.2 and Appendix A (PDF pages 15–21, 49–52), §4.1 and
§4.4–4.5 (pages 34–36, 41–45), and as a pattern DLQG1's BG25 Prop 3.9 / 5.9 proofs (survey `review/M0-survey-maps.md` §5:
`UIBOTSubexponentialConditioning`, `FiniteAlphabetHoeffding`, `UIBOTLocalLimitIdentification2`, `UIBOTDeterministicComparison`,
`Prop59LocalLimitPassage`, `Probability/LawInvarianceLimit.lean`'s 10-line lemma; sources under `~/ext-src/dlqg1/`).

Design questions:
1. **Lemma A.1 / first statement of Prop 2.11.** Elementary route (AUTO-11): the bundle construction (A.6)–(A.9), a lower
   bound for the middle phase without Stone's LLT (pigeonhole on a box + Kolmogorov/Doob maximal inequality + a
   deterministic connecting path with exact step-count control, or an LLT if that is cheaper — compare), and
   Marcinkiewicz–Zygmund + Doob instead of Rosenthal. Write the complete argument with exponents.
2. **Local convergence (second/third statements).** Uniform edge root on M_{n_k}; Thm 2.5 + Cor 2.6 turn it into the
   conditioned walk with a uniform time; window-frequency concentration by Hoeffding on a truncated alphabet (rate ≫ n^α);
   the deterministic comparison "the radius-r ball of the uniformly rooted finite map equals the radius-r ball of the
   walk-built infinite map of the shifted walk whenever a window event G_K holds" (state G_K precisely; S2-P6) and
   P(G_K) → 1; then DLQG1's `tendsto_iff_localCylinder`. Uniqueness / independence of (ℓ, r, n_k).
3. **Lemma 2.14.** Weighted finite mirror (Thm 2.5 + mirror equivalence of classes, Ω ↦ Ω*), Prop 2.11 for Ω and Ω*
   along the same (n_k) with (ℓ, r) ↦ (r, ℓ), continuity of `LocalMap.mirror`, uniqueness of limits.
4. **Transport (the main open design question).** The paper's Prop 4.1 proof needs that certain submaps of the mirrored
   whole-plane map are measurable functions of independent halves. Compare and recommend:
   (i) operations defined on abstract rooted map classes (`LocalMap`): split, leftmost/rightmost paths, sides, re-rooting
   (S4's IS-2/IS-3 with measurable `Spl`, `a`, `b`, `†`), or
   (ii) a measure-preserving COUPLING Ψ of step sequences with mirror(M_Ω(ξ)) ≅ M_{Ω*}(Ψ ξ) a.s. (a concrete isomorphism of
   walk-built maps), obtained from Lemma 2.14 + an a.s. walk-recovery map Φ : LocalMap → (ℤ → Step) (infinite KMSW
   inverse); then every walk-built construction transports by an isomorphism-invariance lemma, and independence comes
   from functions of independent halves of Ψ ξ. Is Φ well defined and measurable (can step n be recovered from finite
   information around λ_0 a.s.)? Test a recovery algorithm on long finite windows with the Python models; or
   (iii) any other route (e.g. finite-volume version of Prop 4.1 via Thm 2.5 + a limit).
   Give the intermediate statements precisely for the recommended route and list the isomorphism-invariance lemmas needed.
5. **Measurability (D).** Extraction of balls of walk-built maps into `LocalMap` is measurable (each ball stabilizes at
   a stopping time / depends on finitely many steps on events exhausting Ω); same for M̂_{n,∞}, M̂′_{n,∞}, M̊, slices.
Deliverable (≤ 700 lines): routes with complete arguments for the hard steps, packets (Lean-like statements, inputs,
size estimates), Python checks run (commands, results), risks, open questions.
Stop condition: design written, or 4 hours of work.
