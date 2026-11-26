# Brief S4 — refute-first source audit of §4 + [BG25] §5, with finite-window model checks

Goal: audit paper.txt L2031–3143 (§4: Remark 4.0, §4.1 setup with β_n (4.1), M̂_{n,∞}, M̂′_{n,∞}, Prop 4.1, Lemma 4.2,
τ_k (4.2), Lemma 4.3; §4.2 proof of Thm 1.6 = [BG25 §5.2] with four changes; §4.3 Lemmas 4.4, 4.5, θ_k (4.4),
Def 4.6, Lemmas 4.7, 4.8, proofs of Thm 1.7(i)–(iv); §4.4 the reflected objects, Argument 4.9, Lemma 4.10, proof of
Prop 1.8, (4.6), Def 4.11, Lemma 4.12; §4.5 proof of Prop 4.1 (first statement via the reflection of Lemma 2.14,
Lemma 4.13 with (4.7)–(4.12), the law statement via [Ber93] and (4.13)–(4.14))) refute-first, against the BG25 passages
it invokes (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L2623–3131: Prop 5.1 statement, Lemmas 5.2–5.7,
proofs of Thm 1.4 and Thm 1.7, and L3261–3700 §5.5 for comparison with Lemma 4.13).

Ownership (the only files you may create/edit):
- `review/source-audit/S4.md` (report)
- `tools/ref/quadrant.py` (extend; keep its quick selftest passing; heavy checks behind `--full`). Do NOT edit
  `tools/ref/kmsw.py` (another worker owns it) — import from it.

Read: `CLAUDE.md`, `PLAN.md` §§2, 5, 6, `ERRATA.md` (rulings + S1, S3 findings), `review/source-audit/S1.md` and `S3.md`
(conventions and the BG25 step table method), `review/plans/carriers.md` §§4–7 (how the infinite maps, sides of paths,
`LocalMap` and the Busemann predicate will be represented), `review/plans/fluctuation-design.md` Part IV (the proof of
Prop 4.1's law statement that replaces [Ber93]), the PDF pages 33–49 (Read tool on `source/busemann.pdf` with `pages`).

Tasks:
1. Statement audit (T/P/Q/F as in S1–S3), including E-cand-1 (L2317) and E-cand-4 (L2626) in ERRATA.md. Pay attention
   to: quantifiers and a.s. scopes of Prop 4.1, Lemmas 4.2–4.5, 4.7, 4.8, 4.10, 4.12; whether M̂_{n,∞}, M̂′_{n,∞} are
   well defined for every walk or a.s.; which random objects are independent / identically distributed and as random
   elements of what; Thm 1.7(ii)'s two families; the meaning of "Y independent of X|[0,∞)"; "Y_{−1} =ᵈ Y".
2. "Verbatim as [BG25]" claims (Thm 1.6 via BG25 Lemmas 5.2, 5.3 and Thm 1.4's proof with changes (1)–(4); Lemmas
   4.4, 4.5, 4.7, 4.8 via BG25 Lemmas 5.4–5.7; Thm 1.7(i)–(iii) via BG25 after Lemma 5.7): step table as in S3 §3 —
   for each BG25 step, the triangulation-specific facts used, whether it holds for general faces and with vertices
   without outgoing edges on β_0^L (Remark 2.12), and whether the change list covers it.
3. The reflection arguments: (a) the first statement of Prop 4.1 (L2725–2815): check every measurability claim
   ("M̂′_{τ1,∞} is measurable with respect to (M_0^L, λ0)", etc.) and say precisely what must be true of Lemma 2.14 for
   the transfer to work. Lemma 2.14 will be frozen as an equality of laws of rooted map classes (`LocalMap`,
   carriers.md §6). Does the argument need more, e.g. that the two submaps M_0^L, M_0^R are measurable functions of
   the rooted map class of (M_{−∞,∞}, λ0), or a coupling ϕ(M) ≅ M*(Ψξ)? Propose the minimal precise intermediate
   statement(s). (b) Argument 4.9 (L2597–2622) and its applications (Lemma 4.10, Prop 1.8, Lemma 4.12): write the
   argument out as a list of precise steps, and flag every step whose justification is only "by the reflection
   symmetry" or "by the strong Markov property" without saying which objects are transported.
4. Lemma 4.13 (L2844–3061): check (4.7)–(4.12) and the four induction properties; check on finite windows with the
   reference model (for long random walks: the stopping times N_k^L, N_k^R, the claims that λ_j for N_k^R ≤ j ≤ N_k^L − 1
   lie weakly right of β_0^L ∪ β_0, and that the concatenated walk Ẑ of (4.9) builds the submap right of β_0 — state
   what can be checked on finite stages); Lemma 4.3 ((4.3), τ_{−k} = T_k, τ_k = first hitting of −k by R) and Lemma 4.2
   on finite stages; Lemma 4.8's identity on finite approximations if feasible; Thm 1.7(iv)'s examples (beads d_1, d_2).
5. Compare the paper's law-statement proof of Prop 4.1 ((4.13)–(4.14), [Ber93]) with fluctuation-design.md Part IV
   (B-comb/B-law): is the design's proof a valid replacement; does it need anything from Lemma 4.13 beyond what the
   paper proves.

Report format (`review/source-audit/S4.md`): as S1/S3 (summary counts; findings with locators, quotes, repairs,
evidence; BG25 step table; the reflection analysis with the proposed intermediate statements; "Lean-relevant
conventions"; commands and outputs; what was not checked).
Stop condition: report done, or 3 hours of work. No Lean work.
