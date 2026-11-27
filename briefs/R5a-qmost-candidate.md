# Brief R5a: candidate for the repaired `IsQMostGeodesic` (author ruling R5, option R-a)

## Goal

Ruling R5 (`ERRATA.md`) repairs the frozen definition `IsQMostGeodesic` to match the paper's Definition 3.5 literally. In
the paper, any other XDP geodesic from `x` to ∞ must lie in the submap to the **right** of `p` **and to the left of the
rightmost directed path from `x` to ∞**. Both bounding paths, with their vertices and edges, are included. For the
rightmost version, swap left and right.

You write a **candidate** of the repaired definitions in a probe. You do not edit the frozen files. Two fresh reviewers
then check your candidate, and a separate freeze step applies it.

## Background (read)

- `review/approvals/M5-surface-amendment.md`: the problem and option R-a.
- `review/plans/section34-design.md` §9 (F1), §2 (checks A and A′), and Appendix A (`sd_checks.py`; its mode `Ap` is the
  finite model of the repair).
- Frozen definitions:
  - `Frozen/Quadrant/{IsQMostGeodesic,IsInfGeodesic,qGeodFrom,qGeod,qGeodY,thetaX,sliceG,sliceH,qSideMap,coalescence_opt}`;
  - `Frozen/Infinite/{SideEdgesHalf,LeftFacesHalf,RightFacesHalf,FaceAdjHalf,faceSideHalf,rightPathHalf,leftPathHalf,rightOutHalf,leftOutHalf,edgeEnd}`;
  - the anchors `lemma_3_6`, `lemma_4_7`, `lemma_4_12` and `prop_3_7`.
- Source: `source/paper.txt` L1586–L1598 (Definition 3.5). Check the formulas against the PDF.

## Deliverables

1. **Candidate file.** Write `.lake/probes/r5/Candidate.lean`. It must elaborate together with the frozen surface:
   import the frozen modules and redefine under a fresh namespace or with primed names. It contains:
   - **`BetweenEdgesHalf ζ P B left`** (name indicative): the edges of the closed region strictly on the right (resp.
     left) of the infinite path with edge set `P` and on the left (resp. right) of the barrier path with edge set `B`.
     Both paths start at the same vertex. Build it with the frozen `faceSideHalf` and `FaceAdjHalf` machinery:
     - seed with the faces on the right of the edges of `P` that are not in `B`;
     - close under dual adjacency across edges not in `P ∪ B`;
     - never enter the external face;
     - take the edges bounding those faces, plus `P` and `B`.

     Decide carefully, and state your decision in the docstring, which literal clauses of Def 3.5 the construction
     implements. Cover the degenerate case where `p` follows `B` for a while or entirely.
   - **The repaired `IsQMostGeodesic'`:**
     `IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈ BetweenEdgesHalf ζ (range p) (barrier) (!left)`.
     Here `barrier` is the edge set of `rightPathHalf ζ · x` for `left = true` and of `leftPathHalf ζ · x` for
     `left = false`.
   - **Dependants** copied with only the reference changed: `qGeodFrom'`, `qGeod'`, `qGeodY'`, `thetaX'`, `sliceG'`,
     `sliceH'`, `qSideMap'`, and any other frozen definition that transitively uses `IsQMostGeodesic`. List them all;
     `grep -rl` in `Frozen/` is a start, but chase the dependencies.
   - **The four anchor statements** re-stated verbatim over the primed definitions, as `example`s ending in `sorry`
     (probe only). This shows that they elaborate.
   - Every docstring states its `paper.txt` locator, and the new docstrings correct the old false claim that the barrier
     clause is implied.
2. **Agreement on boundary starts.** If cheap, prove a sanity lemma in the probe: for a start `x` on the external face,
   the new and old side conditions agree. Otherwise give an argument plus the finite check.
3. **Finite validation.** Port the candidate's exact semantics to Python, starting from `sd_checks.py` mode `Ap` in the
   design's Appendix A. Copy it into `.lake/probes/r5/`; it imports `tools/ref/*` read-only. Show that the candidate gives
   a unique leftmost/rightmost geodesic, equal to the greedy one, in every case of checks A and A′:
   - interior ties for maps with ≤ 7 and ≤ 8 edges;
   - boundary starts;
   - source starts.
   Report the counts. Also report a negative control: the old definition fails on the same cases.
4. **Report.** Give:
   - the candidate's text;
   - the full list of affected frozen declarations, with their files;
   - the Python check output;
   - any choice made where Def 3.5 is ambiguous.

## Rules

- Write only `.lake/probes/r5/` and a report file `review/plans/r5-candidate.md`, which contains the candidate text and
  the checks.
- Do not edit any frozen file, the manifest, `STATUS.md`, `ERRATA.md` or `PLAN.md`. No subagents. No background processes.
- Hard rules: `briefs/_hard_rules.md`. `sorry` is allowed only in the probe.
- Keep the probe directory: the reviewers will read `Candidate.lean`.

## Stop condition

Stop when 1–4 are done, or after 3 hours.
