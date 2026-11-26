# Brief S3 — refute-first source audit of §3 + Appendix B + [BG25] §4, and of spike B's alternative proofs

Goal: audit paper.txt L1370–2030 (§3: (3.1)–(3.4), Def 3.1, the construction remark L1493–1531, Defs 3.2, 3.5, 3.13,
Prop 3.3, Lemma 3.6, Prop 3.7, Lemmas 3.8–3.12, 3.14 with (3.5)–(3.14), the "verbatim" proofs of Prop 3.3, Lemma 3.6,
Prop 3.7 with their listed changes) and Appendix B (L3347–3477), against the BG25 passages they invoke
(`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L1813–2622: BG25 §§4.1–4.3, Lemmas 4.8–4.15, Props 4.3, 4.7,
Lemma 4.6), refute-first; and refute-check the alternative proofs proposed in `review/plans/fluctuation-design.md`
Parts I–IV (Lemmas F1–F5, H1–H5, the direct route for Lemma 3.12, the B-comb/B-law proof of Prop 4.1's law statement).

Ownership (the only files you may create/edit):
- `review/source-audit/S3.md` (report)
- `tools/ref/walksim.py` and `tools/ref/kmsw.py` (extend only; keep their quick selftests passing; heavy checks behind
  `--full`)

Read: `CLAUDE.md`, `PLAN.md` §§2, 5, `ERRATA.md` (rulings R1–R3, S1 findings), `review/source-audit/S1.md`
(conventions), `review/plans/fluctuation-design.md` (whole), `review/plans/carriers.md` §§4, 8 (how the quadrant map and
cut vertices will be represented), the PDF pages 24–33 and 52–54 (formulas: Read tool on `source/busemann.pdf` with
`pages`), BG25 pages for §4.

Tasks:
1. Statement audit (T/P/Q/F as in S1/S2) of every item in the range: hypotheses, quantifiers, conclusions, the
   a.s. qualifiers, the precise meaning of "conditioning L to stay non-negative in the sense of [BD94]" versus the
   h-transform (3.3)–(3.4) taken as the definition, U(0) = 1, whether P̂ is a probability law, Lemma 3.8's equivalence
   and second statement, Lemma 3.14's formula (3.11) (check that it defines a probability law on beads, i.e. the
   masses sum to 1, at least numerically by truncated enumeration with the reference model), Prop 3.7's independence
   (of which objects, as random elements of what).
2. "Verbatim as [BG25]" claims: for each of Prop 3.3 / BG25 Prop 4.3 + Lemma 4.9, Lemma 3.6 / BG25 Lemma 4.6,
   Lemma 3.12 / BG25 Lemma 4.12, Prop 3.7 / BG25 Prop 4.7 + Lemmas 4.13–4.15 with the five listed changes: read the
   BG25 proof and decide whether every step holds for general steps (−x,y), general U, missing edges / vertices
   without outgoing edges, and the general Boltzmann law. List every BG25 step that uses a triangulation-specific fact
   (three step types, U(x) = x+1, every boundary vertex has an outgoing edge, Pitman, degree bounds) and say whether
   the paper's change list covers it. This is the main deliverable of S3: a step-by-step table.
3. Spike B's alternative proofs (fluctuation-design.md Parts I–IV): try to refute each lemma and each step of the
   direct Lemma 3.12 route (Steps 1–4) and of B-comb/B-law; check constants, inequalities, edge cases (n = 0, x = 0,
   laws where q(x) vanishes at small x, the K4 threshold x1), the use of (2+η) moments in the truncation, and the
   claim that only `a ≤ 1, a = 1 ⇔ b = −1, a ≤ 0 ⇒ b ≥ 0` is used. Verdict per lemma: ACCEPT / ACCEPT-WITH-FIX (give
   the fix) / REJECT (give the counterexample or the broken step).
4. Numerical checks with the reference models where useful (Lemma 3.8 on finite prefixes, Lemma 3.14's mass,
   Lemma 3.10 for small x, s).

Report format (`review/source-audit/S3.md`): as S1 (summary counts; findings with locators, quotes, repairs, evidence;
the BG25 step table; the spike-B verdict table; "Lean-relevant conventions"; commands and outputs; what was not checked).
Stop condition: report done, or 3 hours of work. No Lean work.
