# Audit brief AU-Q: sealed anchor `BipolarBusemann.prop_3_3` (Prop 3.3: a.s. infinitely many cut vertices)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit.

Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read it in full first.
Read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-19). Do not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.prop_3_3.v1` (state `SEALED`). The implementation is `BipolarBusemann.Internal.prop_3_3` in
  `BipolarBusemann.Internal.Anchors.prop_3_3`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/prop_3_3.lean`. The baseline is the freeze `8d25a12`; the seal
  commit is `17c8dea`.
- **Source:** `P/source/paper.txt` §3, with formulas in the PDF:
  - Def 3.1, the quadrant map built from Ẑ: L1470–L1545;
  - Def 3.2, cut vertices: L1548–L1556;
  - Prop 3.3: L1559–L1562;
  - Lemma 3.8 and the proof of Prop 3.3 (BG25 Prop 4.3 verbatim): L1700–L1770.
- **Source audit:** `P/review/source-audit/S3.md`, items P4 and P5 (the cut-vertex definition and the "separating"
  claim).
- **Definitions used:** `CutVertex`, `leftBdyVtx`, `eastVtx`, `ulEntry`, `lrEntry`, `edgeEnd`, `endId`, `stageN`,
  `evLim`, `IsQuadrantLaw`, `Step`, and the measurable space on `ℕ → Step`. They were audited at M1
  (`P/review/audits/AU-M1-defs.md`).
  - Bind to that audit if the bytes are unchanged since `8d25a12`.
  - Re-read `CutVertex`, `leftBdyVtx` and `eastVtx` in full in any case.
  - Check them against Def 3.2: "v is on both the left and the right boundary", as S3-P5 fixed it.

## Tasks (skill order)

1. **Pin.** Path, export, kind, and the ABI (`leanprobe.py abi` against the manifest).
2. **Reconstruct and table.** Reconstruct Prop 3.3 and fill in the five-bin table for `(W) (μ) (hμ)`; fail on EXCESS.
   Check in particular:
   - quantifying over every μ with `IsQuadrantLaw W 0 μ` matches "under P̂_{(0,0)}" (uniqueness is the sealed
     `exists_unique_quadrantLaw`);
   - `{v : ℕ | CutVertex ζ v}.Infinite` is "infinitely many cut vertices";
   - vertex ids as `ℕ` (`endId` values) are a faithful encoding of the vertices of the quadrant map, so that distinct
     ids are distinct vertices and the set is not inflated by aliasing. This is the crucial check. Read `endId` and the
     persistent-id design (`P/review/plans/carriers.md` §4, context only).
   - the left and right boundaries are read off the eventual lists correctly. If `ulEntry`/`lrEntry` are `none`
     when the eventual limit does not exist, could a non-cut vertex count as a cut vertex?
3. **Inhabitation.** `IsQuadrantLaw W 0 μ` is satisfiable (the sealed `exists_unique_quadrantLaw`), and the conclusion
   is not vacuous.
4. **Seal.**
   - The diff `git -C P diff 8d25a12 17c8dea -- BipolarBusemann/Frozen/Anchors/prop_3_3.lean` changes only the proof body.
   - `lake build` succeeds on the anchor.
   - `leanprobe.py axioms` reports nothing beyond the standard axioms.
5. **Provider sanity (no smuggling).** Read `P/BipolarBusemann/Internal/Anchors/prop_3_3.lean` and
   `P/BipolarBusemann/Internal/Quadrant/*.lean`, and skim the generic `Infrastructure/Walk/CondWalk/Lemma312/{Regen,RegenComb}.lean`
   (`ae_infinite_cutTimes`). Confirm:
   - no hypothesis is assumed that the source proves;
   - the only a.s. walk condition used, `L̂ ≥ 0`, is proved from `IsQuadrantLaw`;
   - the forward half of Lemma 3.8 (`lemma_3_8_forward`) is correct;
   - no draft anchor or other provider is imported.

Transient Lean checks go in `P/.lake/probes/AU-Q/`; delete them afterwards. Build with:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-Q/X.lean`.
Another worker is writing `Internal/LocalLimit/{Ball,Exhaust}*`; ignore those files.

## Output

Write `P/review/audits/AU-Q-prop33.md`. It must contain the verdict lines of the skill, each with the commands and outputs
that support it, plus any finding:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Do not edit any other file and do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and
any finding.
