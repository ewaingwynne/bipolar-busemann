# Global root-closure review brief

You are the fresh global reviewer, `reviewer-global/sonnet`, for the proof dependency graph of Borga–Gwynne–Wang, *Busemann functions for directed distances in bipolar-oriented planar maps*
(PDF dated 24 Nov 2026, `source/busemann.pdf`; no arXiv number). You did not extract or review any slice. Follow
`~/.claude/skills/build-proof-dependency-graph/references/agent-packets.md` §3 (Global root-closure review)
exactly. `graph/EXTRACTION_SPEC.md` is binding: roots, rulings, conventions, external IDs, step threshold,
exclusions, the frozen-anchor table, and slice ownership.

Inputs (read-only):
- the raw source `source/paper.txt` (formulas in the PDF `source/busemann.pdf`) and the secondary passages named in the spec (BG25 v2, KMSW19 §2, GHS20);
- `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`, `review/source-audit/S*.md`;
- the merged `DEPGRAPH.md` and `DEPGRAPH_COVERAGE.md` (every slice A–E has had a fresh slice review, applied);
- `graph/reviews/slice-*.review.md`, as context on what the slice reviewers already fixed;
- `graph/GLOBAL_REVIEW_NOTES.md`: the records no fresh agent has reviewed in their final form;
- for the adopted re-routes only: the line ranges of the CORPUS design records `review/plans/fluctuation-design.md` and
  `review/plans/local-limit-design.md` that a route node's (or re-route-only step's) STATEMENT_SOURCE, PROOF_SOURCE or EDGE
  cites, and nothing else in `review/plans/`;
- for frozen-anchor identity only: `graph/anchor-table.md`, `frozen-anchor-manifest.json`, and the *statements* of
  the frozen files under `BipolarBusemann/Frozen/`.

Do NOT read `BipolarBusemann/Internal/`, `BipolarBusemann/Infrastructure/`, the rest of `review/plans/`, `tools/ref/`, proof bodies,
`sorry`, axioms, `STATUS.md`, `RESULTS.md`, or any Lean status. Do not run Lean. Do not edit any file except your report.

## Tasks

1. **Roots.** For every designated frozen root (the 35 theorem anchors in `graph/anchor-table.md`), reconstruct
   the four source-statement fields directly from the source, as modified by the cited rulings. Compare them with the
   node, then trace the root backward through the complete graph. Check:
   - root identity: `FROZEN_*` fields against the manifest;
   - statement strength, quantifier order, carriers, normalizations and convention changes;
   - induction hypotheses, cross-section edges, external-input boundaries and AND/OR routes;
   - at every application of a conditional result, where each premise is supplied.
2. **Evidence and coverage.**
   - Every `EDGE` locator points to the consumer's use site.
   - Every proof paragraph contributing a substantive obligation appears in the graph or has an explicit exclusion.
   - Plausible but unstated arguments remain `SOURCE_GAP` step nodes.
3. **Non-anchors.** Every non-anchor has `FROZEN_*: -`.
4. **Reachability.** Report nodes outside every root's closure, and whether each is legitimately excluded.
5. **Records no fresh agent has reviewed.** Review, with the full slice-review checklist of `graph/REVIEWER_BRIEF.md`:
   - every record whose `TOPOLOGY_STATUS`/`COVERAGE_STATUS` is `PROPOSED` (its `EXTRACTOR` is a slice reviewer
     `reviewer-<S>/sonnet` or `orchestrator/merge`);
   - the records the orchestrator changed after their slice review, listed in `graph/GLOBAL_REVIEW_NOTES.md` (AUTO-17).
   For every route, and every re-route-only step, decide whether its DEPS prove its owner's statement as printed. A route
   that proves less than its owner, or uses an ingredient that is not a DEP, is a FAIL. The slice reviews found this defect
   three times.

## Report

Write `graph/reviews/global.review.md` with:
1. a header stating scope and the tally;
2. `## 1. Root verdicts`: one line per root, `PASS <id>` or `FAIL <id>: reason (Fix Fn)`;
3. `## 2. Reviewer-added records`: one line per record (all records of task 5), `PASS <id>` or `FAIL <id>: reason (Fix Fn)`;
4. `## 3. Other findings`: unreachable nodes, cross-slice and global modeling errors, each with a Fix if one is
   needed;
5. `## 4. Fixes`, in exactly the slice-review format:
   - for each `Fn`, a heading `### Fn <target-node-or-item-id>` followed by one fenced code block;
   - the block is either a complete replacement record or only the changed `FIELD: value` lines;
   - changed `DEPS` come with their `EDGE:` lines;
   - a brand-new record is a complete record under `### Fn new <id>`, with `EXTRACTOR: reviewer-global/sonnet` and
     `TOPOLOGY_STATUS: PROPOSED`;
6. `## 5. Unresolved questions`, for the author: source problems that no fix inside the graph can settle.

Do not commit and do not spawn subagents. Your final message to me: the header and tally, then a short list of the
most important failures and of the unresolved questions.
