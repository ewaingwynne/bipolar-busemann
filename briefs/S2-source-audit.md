# Brief S2 — refute-first source audit of §§2.2–2.3 + Appendix A, extending the reference model

Goal: audit paper.txt L842–1368 (§2.2: Def 2.9, Remark 2.10, Prop 2.11, Remark 2.12, the conventions L947–969,
Lemma 2.13, (2.12)–(2.13), Lemma 2.14, Lemma 2.15; §2.3: Def 2.16, Def 2.17, Lemma 2.18 (2.15)–(2.18), Lemma 2.19
(2.19)–(2.21)) and Appendix A (L3146–3345: (A.1)–(A.15), Lemma A.1, Remark A.2, proof of Prop 2.11) refute-first, and
extend the reference model to test the finite statements.

Ownership (the only files you may create/edit):
- `review/source-audit/S2.md` (report)
- `tools/ref/kmsw.py` (extend; keep `python3 -I tools/ref/kmsw.py selftest` passing and fast; put new heavy checks
  behind `--full`) and optionally a new `tools/ref/geodesic.py` (pure Python 3 standard library)

Read: `CLAUDE.md`, `PLAN.md` §§2, 5, 6, `ERRATA.md` (incl. S1 findings), `review/source-audit/S1.md` (conventions!),
`tools/ref/kmsw.py`, paper.txt and the PDF pages 15–24 and 49–52 (formulas: use the Read tool on
`source/busemann.pdf` with `pages`), [BG25] v2 `source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` §3.2–3.3
(BG25 Def 3.8, Prop 3.9, Lemma 3.10, Defs 3.13–3.14, Lemma 3.11, Lemma 3.15 and its proof), [GHS20]
`source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex` (Prop 3.16, Lemma 3.13).

Tasks:
1. Statement audit (T/P/Q/F as in S1) of every item in the range, including E-cand-2 (L1076) and E-cand-3 (L987) in
   ERRATA.md. Pay attention to: what "increasing union" and "identified" mean in Def 2.9 (which edges become
   non-missing, when vertices are identified); the a.s. qualifiers in Remark 2.10 and Lemma 2.13 and whether they
   hold for every walk or only a.s.; the exact quantifiers of Prop 2.11 ("for some ℓ, r … there exists (n_k)", "for any
   aforementioned ℓ, r and sequence", "the law does not depend on the choice"); what "rooted at a uniformly chosen
   edge" and "converges in the Benjamini–Schramm local topology for directed planar maps" require (missing edges? the
   orientation of the root?); Lemma 2.14's "for any orientation-reversing homeomorphism"; Def 2.16's "leftmost"
   definition via the three-path region and the claim that it exists and is unique; Def 2.17 footnotes 10–11 and
   whether (2.14) is a probability law (C_{ℓ,r} < ∞); Lemma 2.18 (is the map M(r) in M_r, is C_r ∈ (0,1));
   Lemma 2.19's classes M^L_{ℓ,h}, M^R_{h,r}, M^h_{ℓ,r} (note "Mℓ,r,h" typo?), the claim that Φ is a bijection, and the
   asymmetry remark.
2. Reference-model checks (exhaustive for small sizes, report the ranges):
   (a) Lemma 2.18 / (2.16)–(2.18): for small r and size bound, the probability of each map under the conditioned
       walk equals c^{s(m)} Π ω^{f}/C_r (exact rationals; truncate in size and say how the tail is handled);
   (b) Lemma 2.19 for XDP ∈ {LDP, SDP} and both leftmost and rightmost: enumerate the maps of M_{ℓ,r} up to a size bound,
       compute the leftmost (rightmost) XDP geodesic from source to sink, cut, and check: the pieces lie in the stated
       classes; gluing is inverse to cutting; Φ is a bijection onto M^h_{ℓ,r} (the maps with XDP distance h) up to the
       size bound; (2.19), (2.20) and the factorization (2.21); and the conditional independence numerically
       (exact for a size-truncated Boltzmann law is not possible — instead check the bijection and weight identity,
       which imply it);
   (c) Lemma A.1: implement the construction (A.6) and steps (1)–(3) and 1–5 for several (a1,b1,a2,b2) with
       a1 > b1 ≥ 1, b2 > a2 ≥ 1, and check that the deterministic step sequences never leave Z²≥1, end at (ℓ,1), have
       the claimed lengths (A.7), (A.9) and landing points (A.8), and that ℓ = r = m+1, d are as in (A.6);
   (d) Lemma 2.13 and Remark 2.10 on finite windows: for random long walks, the rightmost/leftmost paths of the finite
       maps M_{−j,n}, M_{n,j} behave as (2.11) predicts once the boundaries have stabilized (state precisely what you
       can and cannot check finitely).
3. Appendix A analysis: for each cited input ([Sto67, Cor 1], Rosenthal [Ros70], [DZ10 Cor 6.5.10, Thm 6.5.12],
   [GHS20, Lemma 3.13], [She16 §4.2], [Che17 §3.2]) say exactly what statement is used, whether the use is correct
   in the general setting, and whether a weaker elementary statement would do (e.g. Kolmogorov/Doob instead of
   Rosenthal given the exponents; finite-alphabet Hoeffding on a truncation of I instead of [DZ10], as DLQG1 did for
   BG25 Prop 3.9). Check every exponent claim ((A.10)–(A.14)), and whether "k ≥ [n^α]" and the step counts are
   consistent. Check the [GHS20, Lemma 3.13] locality claim for the general step set (is "Z|[−N,N] determines B(r)
   w.h.p." true when steps (−x,y) have unbounded x, y?).
4. Check every "verbatim as [BG25]" / "[GHS20]" claim in the range against those texts in the general setting.

Report format (`review/source-audit/S2.md`): as S1 (summary counts, findings with locators, quotes, proposed repairs,
evidence; "Lean-relevant conventions"; commands and outputs; what was not checked).
Stop condition: report done, or 3 hours of work. No Lean work.
