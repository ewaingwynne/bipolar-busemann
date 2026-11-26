# Brief S1 — refute-first source audit of §§1–2.1 + KMSW19 §2, with a Python reference model

Goal: audit paper.txt L80–841 (§1, §2.1: Defs 1.1–1.5, the weights Ω and assumptions (1.3)–(1.10), Thms 1.6–1.7 and
Prop 1.8 statements, Defs 2.1–2.3, Remark 2.4, Thm 2.5, (2.3), Cor 2.6 with (2.4)–(2.6), Lemmas 2.7–2.8 with (2.7)–(2.9))
refute-first, and build a Python reference model of the general-face KMSW procedure that tests the finite statements.

Ownership (the only files you may create/edit):
- `review/source-audit/S1.md` (report)
- `tools/ref/kmsw.py` (reference model; pure Python 3 standard library; run with `python3 -I`)

Read: `source/paper.txt` (and `source/busemann.pdf` pages 1–15 for formulas — the transcript garbles them),
`source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt` §2 (bijection proof; their convention swaps left/right and
draws south→north, see paper footnote 8), `source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` §3.1 (BG25 Defs 3.1–3.3,
Thm 3.5, Lemma 3.6, Def 3.7 — the triangulation special case). `PLAN.md`, `ERRATA.md` (candidate errata E-cand-*).

Tasks:
1. Statement audit. For every definition and numbered statement in the range: transcribe hypotheses, quantifiers,
   conclusion; flag ambiguities, missing premises, typos, false statements, unstated conventions (e.g. what "planar map"
   and "isomorphism" mean, rooted or not, where source/sink sit, whether loops/multi-edges are allowed, what "size" is,
   how Def 2.3 (1)(a)/(1)(b)/(2)(a)/(2)(b) orient and place edges, which edges are missing). For each "consequence"
   claim (e.g. (1.9) from (1.4)–(1.5); ρ ∈ (−1,0) from (1.3); c < ∞) check the derivation. Classify each finding
   T (typo) / P (precision issue with a unique repair) / Q (question needing an author/orchestrator reading) /
   F (false as stated, with a counterexample).
2. Reference model `tools/ref/kmsw.py`: implement Def 2.3 for an arbitrary finite walk with steps in
   I = {(1,−1)} ∪ {(−x,y): x,y ≥ 0}, producing an explicit combinatorial map (darts, rotation, edge involution,
   orientation, missing flags, the four boundaries, the active edge, faces with left/right boundary paths and types).
   Self-tests (a `selftest()` entry point, run by `python3 -I tools/ref/kmsw.py selftest`):
   (a) Euler characteristic / planarity and acyclicity of every stage for all walks up to a size bound;
   (b) Lemma 2.7 (1)–(4) and Lemma 2.8 for all walks with ≤ 6 steps and step coordinates ≤ 3 (and random longer ones);
   (c) Thm 2.5: for n ≤ 7 (or as far as feasible) enumerate the cone walks of Thm 2.5 for every (ℓ, r), build the maps,
       check they are bipolar with no missing edges, source/sink on the outer face, left/right boundary lengths ℓ, r,
       n edges, pairwise non-isomorphic (canonical form of the unrooted directed planar map), and compare the total
       Σ_{ℓ,r} count with the Baxter numbers 1, 2, 6, 22, 92, 422, 2074, … (plane bipolar orientations with n edges,
       Bonichon–Bousquet-Mélou–Fusy) — a mismatch is a finding, not a bug to hide;
   (d) Cor 2.6 / (2.4)–(2.6): each (−x,y) step gives exactly one face of type (y+1, x+1), and Π ν(steps) =
       c^{n−1} Π ω_{a,b}^{f_{a,b}} for random weights satisfying (1.3)–(1.5) (exact rational arithmetic);
   (e) mirror: for every cone map m above, the mirror image (rotation inverted, orientations kept) is isomorphic to the
       map of some cone walk with boundary lengths (r, ℓ) and face types (a,b) ↦ (b,a) (this is the finite input of
       Lemma 2.14; report the counts).
   Keep the model readable; it will be reused by later audits (S2: Lemma 2.19 cut/glue; Lemma 3.14).
3. Check E-cand-* in ERRATA.md that fall in your range, and every "verbatim as [BG25]" or "[KMSW19]" claim in the range
   (e.g. Thm 2.5's conventions versus KMSW19 Thm 2 after the reflection/rotation in footnote 8).

Report format (`review/source-audit/S1.md`): summary counts T/P/Q/F; one entry per finding with paper.txt locator, quote,
problem, proposed reading or repair, evidence (oracle output); a section "Lean-relevant conventions" listing the exact
conventions a Lean carrier must fix (isomorphism notion, rooting, boundary conventions, missing edges, degenerate cases
n=1, x=0 or y=0 steps); the exact selftest commands and outputs.

Stop condition: report done, or 3 hours of work. Do not start Lean work.
