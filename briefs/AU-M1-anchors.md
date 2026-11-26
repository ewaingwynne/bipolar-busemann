# Brief AU-M1-anchors — independent pre-approval audit of the 35 theorem anchors

Goal: a fresh, refute-first statement audit of every theorem anchor in the candidate `.lake/probes/surface/Surface.lean`
(sha256 c920567252072780d45022e71759541b6a7c86e91eec4a8db4ea0772e766f625; theorems start after the definitions; the author
of the statements is NOT you), following `~/.claude/skills/lean-statement-audit/SKILL.md` (read it fully: pre-approval
mode — there is no manifest yet, so pin the candidate by its hash and declaration names instead). Its verdicts decide
what goes to the paper's author for approval.

Ownership: ONLY `review/audits/AU-M1-anchors.md` (report) and untracked probes under `.lake/probes/auA/` (delete at the
end). Do NOT edit `.lake/probes/surface/` (read only). Hard rules `briefs/_hard_rules.md` (no commits, no subagents, no
background processes; use `timeout`). Another worker is editing `BipolarBusemann/Infrastructure/Walk/CondWalk/`.

Read first: the paper statement for each anchor (PDF via the Read tool on `source/busemann.pdf` with `pages`, transcript
`source/paper.txt` for locators), then `ERRATA.md` (rulings R1–R3, AUTO-1..12, source findings S1–S4), then the candidate.
Only after your own reconstruction read `.lake/probes/surface/ANCHORS.md` (the writer's binder table and reading choices
RC-1..RC-20) and compare.

For EACH anchor:
1. Reconstruct premises, quantifier order, conclusion, constant/witness scope from the PDF.
2. Five-bin binder test on the Lean statement (expand every project-owned definition the statement uses far enough to
   see its logical content: e.g. `BusemannExists`, `IsBusemann`, `IsQuadrantLaw`, `IsPlaneLaw`, `Weights.lawMnRooted`,
   `KReps`, `leftPart?`, `hatMap`, `sliceG`, `xk`, `LocalMap.mirror`, `conditionedLimitPath`).
3. Verdict ACCEPT / ACCEPT-WITH-FIX (give the exact replacement text) / REJECT, with the decisive reason.
Pay particular attention to: vacuity (Option-valued objects that could be `none`, statements about laws of maps that
could be satisfied by junk; F0c open question 2 proposes adding a.s. `isSome` conjuncts to Prop 3.7, Lemmas 4.7, 4.12 —
decide), weakening (∃ where the paper says ∀, a.s. scopes per k instead of jointly, "for some ℓ, r" vs "any aforementioned"
in Prop 2.11), hidden premises inside instance binders, Lemma 2.13's positional identification of missing lower-left
edges (F0c open question 1; S2-P2) and whether the second part needs a vertex clause (open question 5), Lemma 2.19's
elementary conditional-independence form (is it equivalent to the paper's?), Lemma 3.11's carrier (`UniformOnFun`, step
paths, the limit object and its law), Prop 2.11's uniform edge rooting (`lawMnRooted`, per-class normalization), Thm 1.7 /
Prop 1.8's "for every measurable version" (AUTO-5) and the ambient space `ℤ → Step` (open question 3).
Also check at the end: the split decisions (no shared witness lost), that every numbered paper result planned as an anchor in
`PLAN.md` §6 appears, and the five open questions of `ANCHORS.md` (answer each).

Elaborate any decisive check in a probe (`cd ~/bipolar-busemann && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" &&
lake env lean .lake/probes/auA/<F>.lean`; a probe may `import` nothing project-owned, so copy the candidate and append
`example`s, e.g. to unfold a definition or test a degenerate case).
Report (`review/audits/AU-M1-anchors.md`): verdict table (anchor — verdict — one-line reason), per-anchor findings with exact
fix text, answers to the open questions, residual risks. Stop condition: all 35 audited, or 4 hours (then report the exact
coverage).
