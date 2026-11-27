# Audit brief AU-IN7: sealed anchor `BipolarBusemann.lemma_2_15_right` (Lemma 2.15, rightmost directed paths merge)

You are the same fresh auditor as for AU-IN2 (`P/briefs/AU-IN2-lemma213s.md`). Audit this second anchor afterwards, under
the same rules (`~/.claude/skills/lean-statement-audit/SKILL.md`, `P/CLAUDE.md`, `P/ERRATA.md`). Do not spawn subagents.

## Target and baselines

- **Manifest entry:** `thm.lemma_2_15_right.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.lemma_2_15_right`.
- **Baseline:** the freeze `8d25a12`. Confirm with `git -C P log -- BipolarBusemann/Frozen/Anchors/lemma_2_15_right.lean`
  that only the seal changed it.
- **Seal commit:** the latest commit touching that file.
- **Source:** `P/source/paper.txt`, checked against the PDF:
  - Lemma 2.15 and its proof, L1114 to about L1140;
  - the definitions of leftmost and rightmost directed paths, L316–L333.
- **Source audit:** `P/review/source-audit/S2.md` P8 (the indexing of Lemma 2.15) and the item at line 50 (the proof's use
  of Lemma 2.13 at L1125–1128).
- **Definitions in the closure:** `rightPathPlane`, `rightOutPlane`, `planeLim`, `KState.rightOut`, `Weights.lawZ`.
  - They were audited at M1; bind to that audit if their bytes are unchanged.
  - Re-read `rightPathPlane` and `rightOutPlane` in full.
  - Check that `rightPathPlane ξ n (t, σ)` is the `(n+1)`-st edge of the rightmost directed path from the vertex
    `[(t, σ)]`, with the paper's indexing.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table.
   - The anchor states the right case only: for all `p q : ℤ × Bool`, both paths are defined forever and they merge
     (`∃ s t, ∀ n, … (s + n) = … (t + n)`).
   - Is "merge" the paper's notion, i.e. eventually coincide? Is the index shift faithful? Is quantifying over all
     `(j, σ)` vertices, with one a.s. event, the paper's "almost surely … for all vertices"?
   - The left case is a separate draft anchor (`lemma_2_15_left`), out of scope.
3. **Inhabitation.** `W.lawZ` is a probability measure, so the statement is not vacuous.
4. **Seal.** Only the proof body changed. Run `lake build` and `leanprobe.py axioms`.
5. **Provider sanity.**
   - Read `P/BipolarBusemann/Internal/Anchors/lemma_2_15_right.lean` and `Internal/Boundary/{RightOut,MergeUR,MergeSeq,Merge}.lean`
     (415 lines).
   - Confirm no smuggled hypothesis and no imported draft anchor or provider.
   - It imports the sealed Lemma 2.13 chains; that is allowed.

## Output

Write `P/review/audits/AU-IN7-lemma215r.md`, with the same verdict lines as AU-IN2. Probes go in `P/.lake/probes/AU-IN7/`;
delete them afterwards.
