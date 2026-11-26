# Brief F0c — frozen-candidate theorem statements (statement surface, part 3)

You write the exact final **theorem statements** (anchors) of the frozen surface, on top of the 243 validated definitions in
`.lake/probes/surface/Carriers.lean` (parts 1–2; do not change them except to fix a genuine error, reported with a diff;
you may ADD definitions that a statement genuinely needs — same one-paragraph format, documented, no fallback). Output:
`.lake/probes/surface/Surface.lean` = the bytes of `Carriers.lean` (assemble with a script, e.g. extend `mkcand.sh`) followed
by the theorem paragraphs, each `theorem name … := by sorry` (these are the only `sorry`s ever allowed: they become
`DRAFT_SORRY` anchors). One paragraph per theorem, docstring with the exact paper statement locator, no blank line inside.

Every statement must be the paper's statement, literally, on these carriers, with ONLY the paper's premises, the
standing assumptions (fields of `Weights`), typing data, and the recorded rulings/AUTO readings (ERRATA.md R1–R3,
AUTO-1..12, and the S1–S4 findings it cites). Never add a premise to make a proof easier; if a statement cannot be written
without one, stop and report it. Quantifier order and constant scopes exactly as printed. Read
`~/.claude/skills/lean-statement-audit/SKILL.md` (you will be audited against it).

Read: `CLAUDE.md`, `PLAN.md` §6, `ERRATA.md` (all), `review/plans/carriers.md` Rev 2 §§6–7 (statement shapes),
`review/audits/AU-carriers.md`, `AU-carriers-2.md`, `review/source-audit/S1.md`–`S4.md` (statement-level findings: S1-P5/P6/P7,
S2-P10/Q1, S3-P7/P11, S4-P5/P6 and the Prop 4.1 / Prop 1.8 conventions), `review/plans/fluctuation-design.md` OQ1 (Lemma 3.11
carrier), `review/plans/local-limit-design.md` (Prop 2.11 and Lemma 2.14 shapes), and the paper (PDF via the Read tool with
`pages`; transcript locators).

Anchors to write (names suggested; splits without a shared witness allowed, report them):
- `thm_1_6` (L379): for XDP ∈ {LDP, SDP}, a.s. (walk law `Weights.lawZ`) every x_k (k ∈ ℤ) exists (AUTO-8) and the Busemann
  function of M_{0,∞} along (x_k) exists (Def 1.5, `BusemannExists`).
- `thm_1_7_i` … `thm_1_7_iv` (L399–415): for EVERY measurable X : Ω → ℤ → ℤ with ∀ᵐ ω, X ω is the Busemann function
  (AUTO-5): (i) the increments X(k) − X(k−1), k ∈ ℤ, are (mutually) independent; (ii) identically distributed for k ≥ 1, and
  for k ≤ 0; (iii) the bounds a.s. for all k ≥ 1; (iv) the law of X(1) is not a Dirac mass.
- `prop_1_8_*` (L445–486): existence of Y along (y_k) (k ≥ 0) and of Y_{−1} along (z_k); (i)–(iv) for Y; (v) Y independent of
  X restricted to [0, ∞) (for measurable versions); Y_{−1} =ᵈ Y. (S4/S1-P7: "stationary" = identically distributed.)
- `thm_2_5` (L702): the KMSW procedure induces a bijection ConeWalk n ℓ r → Mnlr n ℓ r (via `KReps`; state well-definedness
  and bijectivity without choosing a function by `Classical.choose` from mere existence).
- `cor_2_6` (L719–735): under P[E(n,ℓ,r)] > 0, the conditional law of the class of the KMSW map of Z|[0,n−1] given E(n,ℓ,r)
  is `lawMn` (Def 1.3), and C_{n,ℓ,r} = P[E(n,ℓ,r)]/c^{n−1}.
- `prop_2_11` (L918–933): the three statements (sub-exponential bound for some ℓ, r, strictly increasing (n_k), c₁, c₂ > 0,
  α ∈ (0,1); convergence of the uniformly-edge-rooted laws in `ProbabilityMeasure LocalMap` for any such ℓ, r, (n_k); the
  limit is the law of the walk-built rooted M_{−∞,∞} (cylinder-characterized, AUTO-9), is a.s. an infinite bipolar-oriented
  map with no source and no sink (S2-Q1), and does not depend on the choices). Decide and report how "rooted at a uniformly
  chosen edge" is expressed; the current `Weights.lawMnRootedBall` sums over labelled representatives — prefer a class-level
  or per-class-normalized definition if it can be written without fallback (you may replace it; report).
- `lemma_2_13` (L970–985): both parts, a.s. for all n.
- `lemma_2_14` (L1068): mirror_* (law of rooted M_{−∞,∞} for Ω) = law for Ω* (AUTO-4, AUTO-9).
- `lemma_2_15` (L1114): a.s. merging of rightmost (and leftmost) paths to ∞ for all pairs of vertices.
- `lemma_2_18` (L1211): law of M(r) given E(r) is (2.16), C_r = P[E(r)] ∈ (0,1).
- `lemma_2_19` (L1272): for XDP ∈ {LDP, SDP}, leftmost and rightmost, under positive total weight (AUTO-12): M^L, M^R
  conditionally independent given |P| under `lawMLR`.
- `exists_unique_quadrantLaw`: for each x, ∃! μ probability measure with `IsQuadrantLaw W x μ` (non-vacuity of (3.3)–(3.4)).
- `prop_3_3`, `lemma_3_6`, `prop_3_7` (L1559, L1599, L1610): stated for every μ with `IsQuadrantLaw W 0 μ`; Prop 3.7 as
  independence of the two sides as `Option LocalMap`/class-valued random variables (S3-P11; say exactly which roots/flags).
- `lemma_3_11` (L1812): the invariance principle; carrier per fluctuation-design OQ1 (literal step path in `UniformOnFun` of
  uniform convergence on compacts) with the limit built on a probability space carrying independent Brownian motions
  (Mathlib `IsBrownianReal`, continuous paths); |ρ| < 1 comes from (1.3) (S3-P7).
- `lemma_3_14` (L1932): P[D = d] = (3.11) for every finite bead d.
- `prop_4_1` (L2172): for each n, M̂_{n,∞} and M̂′_{n,∞} independent; M̂_{n,∞} (rooted at λ_n) has the law of the quadrant map
  (for any μ with IsQuadrantLaw W 0 μ).
- `lemma_4_7` (L2495) and `lemma_4_12` (L2686): slices independent / identically distributed per side; G_k (k ≥ 1) i.i.d.,
  H_k (k ≥ 1) i.i.d., the two families independent (q ∈ {L, R}).

Validation: `lake env lean .lake/probes/surface/Surface.lean` elaborates with exactly one `sorry` warning per theorem anchor
and nothing else; no other placeholder; a non-vacuity remark per anchor in your report (why its hypotheses are satisfiable
for the real objects, e.g. the triangulation weights). Produce `.lake/probes/surface/ANCHORS.md`: one row per anchor —
Lean name, paper locator, printed statement (paraphrase), every binder classified (source premise / typing / ruling), and
any reading choice.
Ownership: ONLY files under `.lake/probes/surface/`. Another worker is editing `BipolarBusemann/Infrastructure/Walk/Fluct/`
— do not touch it. Hard rules `briefs/_hard_rules.md` (no tracked Lean files, no commits, no subagents, no background
processes). Stop condition: validated, or 4 hours of work. Report: anchor list, ANCHORS.md summary, deviations, open questions.
