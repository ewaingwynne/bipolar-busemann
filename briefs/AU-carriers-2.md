# Brief AU-carriers-2 — fresh delta review of carriers.md Rev 2

Goal: a second, independent refute-first review of the carrier design, now at Rev 2 (`review/plans/carriers.md`; the
"Rev 2 changes" table at the top maps each first-audit item to its resolution). The first audit is
`review/audits/AU-carriers.md` (blockers B1–B6). Decide for each of B1–B6, and for each Rev-2 definition, ACCEPT /
ACCEPT-WITH-FIX / REJECT, re-deriving the semantics yourself. You did not write the design or the first audit.

Ownership: ONLY `review/audits/AU-carriers-2.md` and untracked probes under `.lake/probes/auC2/` (delete at the end).
Run probes with `cd ~/bipolar-busemann && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean <file>`.
Hard rules `briefs/_hard_rules.md` apply. Do not touch `review/source-audit/S4.md` or `tools/ref/quadrant.py`.

Read: `CLAUDE.md`, `ERRATA.md`, `review/source-audit/S1.md` (conventions), `review/audits/AU-carriers.md`,
`review/plans/carriers.md` (Rev 2), `tools/ref/kmsw.py`; DLQG1 `Probability/BSLocalCriterion.lean`,
`BSLocalCylinderMeasurable.lean`, `PlanarMap/CombinatorialMap.lean`, `MirrorMap.lean` under `~/ext-src/dlqg1/DirectedDistances/`.

Focus:
1. B1 `LocalMap` with `RestrictRel`: is every point a genuine compatible ball sequence of a rooted locally finite map;
   does DLQG1's criterion apply (re-elaborate the two applications as a `module` probe); is extraction `Option LocalMap`
   free of fallback values; is the stub-ball convention (distance ≤ r, far ends as stubs) generating the BS topology
   of BG25 Def 3.8 (paper L927); root = tail dart of the root edge.
2. B2 `xWest` via `Nat.count`: `none` exactly when too few vertices; Thm 1.6's `Thm16` shape (asserting all x_k exist).
3. B3 leftmost/rightmost outgoing rule: re-check on the Fig. 3 final stage and on a few random walks by your own
   computation (use `tools/ref/kmsw.py` as the map source; write any script in `.lake/probes/auC2/`), and check that it
   matches the paper's definition (L316–333) at interior vertices and S1-Q2 at boundary vertices; check the whole-plane
   double-limit design (`evLimBot`, `glue_mono`, M1, M2) for well-definedness and for a hidden choice.
4. B4 face types of stage maps (`KState.faceTypes`) versus `faceType` on `Mnlr`; B5 `MAll`, `MapWM`, `leftPart?`
   (∃!-choice legitimacy: is uniqueness up to isomorphism really what is chosen); B6 `KState.wf`.
5. Anything in Rev 2 that introduces a NEW junk branch, default, or valid-locus-only semantics. In particular judge
   `lawOfPartial` (Q10: mass 0 on `none`) against the alternative "law on `Option LocalMap`" and recommend one.

Report (`review/audits/AU-carriers-2.md`): verdict table, findings with probe text and output, required fixes, residual
risks. Stop condition: report done, or 2 hours of work. No tracked Lean files.
