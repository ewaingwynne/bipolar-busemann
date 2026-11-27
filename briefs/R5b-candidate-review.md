# Brief R5b — fresh adversarial review of the R5 candidate definitions (one of two independent reviews)

You are a fresh reviewer. You did not write the candidate. The author ruled R5 (`ERRATA.md`): the frozen
`IsQMostGeodesic` must be repaired to the literal Definition 3.5. AUTO-23 extends the same repair to `sliceH`, following
Definition 4.11. A worker produced a candidate in `.lake/probes/r5/Candidate.lean`, with the report
`review/plans/r5-candidate.md`. Your verdict decides whether it may be frozen. Two such reviews are required, and they
must both ACCEPT.

## Read

- **Background:** `ERRATA.md` R5, AUTO-23; `review/approvals/M5-surface-amendment.md`; `review/plans/section34-design.md` §9.
- **Source:** `source/paper.txt` Definition 3.5 (L1586–L1598); Definition 4.11 and Figure 10 (about L2580 and L2676–L2700);
  the uses in Lemma 3.6 (L1599–L1603), Lemma 4.10, Lemma 4.12 (L2640–L2700) and Prop 3.7 (L1610–L1620). Check formulas
  against the PDF `source/busemann.pdf`.
- **Frozen definitions being replaced:** `Frozen/Quadrant/{IsQMostGeodesic,qGeodFrom,qGeod,qGeodY,thetaX,sliceG,sliceH,qSideMap}`.
- **Frozen definitions used:** `Frozen/Infinite/{SideEdgesHalf,LeftFacesHalf,RightFacesHalf,FaceAdjHalf,faceSideHalf,rightPathHalf,leftPathHalf,betaEdgesHalf,edgeEnd}`.
- **The candidate:** `.lake/probes/r5/Candidate.lean`, the report, and the Python checks (`.lake/probes/r5/{sd_checks,r5_check,h_check}.py`).
  The Python checks import `tools/ref/*`.

## Review tasks

1. **Fidelity of `IsQMostGeodesic'` to Def 3.5.** Reconstruct the definition from the PDF independently, then compare.
   - Is "contained in the submap to the right of `p` and to the left of the rightmost directed path from `x`, including
     the vertices and edges on these paths" exactly `BetweenEdgesHalf (range p) (rightPathEdgesHalf x) right`?
   - Check the seeding rule: edges of `B` never seed.
   - Check the closure across neither `P` nor `B`, and that the external face is excluded.
   - Check the degenerate case where `p` runs along `B`, and the choice of `rightPathHalf` as "the rightmost directed path
     from `x` to ∞". It is iterated from `x`. Is that the paper's meaning, and does the path exist for every `x`?
   - Check the left/right mirror.
2. **Fidelity of `sliceH'` to Def 4.11.** Is the face set `BetweenFacesHalf … ∩ CutFacesHalf …` the region the definition
   and Figure 10 describe? Are the seeds and barriers for the two boundary geodesics correct?
3. **Unchanged behaviour where the old definition was right.**
   - Boundary and source starts: the new and old predicates should agree. The report gives an argument plus a finite
     check; assess the argument.
   - `sliceG'` and `qSideMap'` keep their face sets. Is that right?
4. **Dependants.** Are all transitive dependants listed and re-pointed? Do the four anchor statements, re-stated in the
   probe, read the same as before?
5. **Independent rerun.** Rerun the Python checks yourself (`python3 -I .lake/probes/r5/r5_check.py 7`, and
   `h_check.py 7`), and spot-check that the Python semantics match the Lean definitions line by line. Try to find one
   counterexample by hand, or by extending the script. Likely places: a finite map where `p` and `B` share a middle
   stretch, or a vertex `x` with out-degree 1.
6. **Elaboration.** Compile the candidate: `lake env lean .lake/probes/r5/Candidate.lean`.

## Output

Write `review/audits/R5b-review-<N>.md`, where `N` is your reviewer number from the prompt. It contains:
- one line per declaration, `ACCEPT <name>` or `REJECT <name>: reason`, and the same for each anchor statement;
- your reconstruction of Def 3.5 and Def 4.11;
- the commands you ran and their outputs;
- for every REJECT, the exact fix.

## Rules

- Read-only, except your review file and a scratch copy of the scripts under `.lake/probes/r5b-<N>/`, which you delete
  afterwards.
- Do not edit the candidate or any frozen file.
- No subagents. No background processes.
