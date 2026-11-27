# Audit brief AU-K: sealed anchor `BipolarBusemann.thm_2_5` (Thm 2.5, the KMSW bijection)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the
code you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read
it in full first. Read `P/CLAUDE.md` and `P/ERRATA.md`: R1–R4, AUTO-1…AUTO-19, and the S1 findings on Def 2.3, in
particular S1-P4 and the AUTO-2 forced reading. Do not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.thm_2_5.v1` in `P/frozen-anchor-manifest.json`, state `SEALED`, with its ABI hash. The
  implementation is `BipolarBusemann.Internal.thm_2_5` in `BipolarBusemann.Internal.Anchors.thm_2_5`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/thm_2_5.lean`. Its approved `DRAFT_SORRY` baseline is the freeze
  `8d25a12`, and the seal commit is `737854f`.
- **Source:** `P/source/paper.txt`:
  - Def 1.1–1.3 (L80–L190);
  - Def 2.1–2.3 (L540–L680);
  - Thm 2.5 (L700–L715);
  - (2.3), the cone event.

  Also read [KMSW19] §2 in `P/source/secondary/kmsw19-arxiv-1511.04068v2/`, the proof of the bijection. The source audit
  is `P/review/source-audit/S1.md`. The design is `P/review/plans/thm25-design.md`, read for context only, not as the
  source.
- **Definitions:** `ConeWalk`, `IsConeWalk`, `partSum`, `runSteps`, `KState` and its `step`/`stepEast`/
  `stepFace`/`init`, `KReps`, `KIso`, `Mnlr`, `isoSetoid`, `Rep`, `IsMnLR`, `IsBipolar`, `leftLen`, `rightLen`,
  `DIso`, and DLQG1 `DirectedMapWithMissing`. They were audited at M1 in `P/review/audits/AU-M1-defs.md` and
  `AU-carriers*.md`.
  - If a definition's bytes are unchanged since `8d25a12` (`git -C P log --oneline -- <file>`), bind to that audit.
  - Re-read `KReps`, `KIso`, `DIso`, `IsConeWalk` and `IsBipolar` in full in any case.

## Tasks (skill order)

1. **Pin.** Check path, export, kind, and the ABI via
   `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.thm_2_5 BipolarBusemann.thm_2_5` against the
   manifest.
2. **Reconstruct and table.** Reconstruct Thm 2.5 from the source: the KMSW procedure restricted to cone walks of n − 1
   steps from (0,0) to (ℓ−1, −r+1), staying in [0,∞)×[−r+1,∞), is a bijection onto M_{n,ℓ,r}. Then fill in the five-bin
   table for `(n ℓ r) (hn hℓ hr)` and fail on EXCESS. Check in particular:
   - that the conjunction of the two `∃!`s is exactly "a bijection, with the class of a walk given by `KReps`";
   - that `KReps` is relational and not vacuous;
   - that `KIso.outer` and `DIso.outer` compare the right faces;
   - that `Mnlr` is a class type up to orientation-preserving isomorphism, and that its members are bipolar with the
     right boundary lengths;
   - that `n − 1` steps is `w.length + 1 = n`.
3. **Inhabitation.** Show the conclusion is non-vacuous: `ConeWalk n ℓ r` is inhabited for some n, ℓ, r (for example
   n = 1, ℓ = r = 1). Ideally also show that `KReps` holds for a concrete walk.
4. **Seal.** Confirm that the only change from the baseline is the proof body
   `by exact BipolarBusemann.Internal.thm_2_5 n ℓ r hn hℓ hr` (`git -C P diff 8d25a12 737854f -- <file>`). Then build the
   anchor with `lake build` and run `leanprobe.py axioms` on it.
5. **Provider sanity (no smuggling).**
   - Read `P/BipolarBusemann/Internal/Anchors/thm_2_5.lean` and `P/BipolarBusemann/Internal/KMSW/Thm25*.lean`.
   - Skim the chain they use: `Q*.lean`, `Glue*.lean`, `Peel*.lean`, `PeelQ*.lean`, `PeelR*.lean` (about 12k lines, so
     skim for definitions of `Prop` packages and their non-vacuity lemmas), and `Internal/Maps/FaceShape*.lean`.
   - Confirm that no hypothesis is assumed that the source proves.
   - Confirm that `IsQ` / `IsQ1` / `IsFinal` / `AdmRun` / `Plan.OK` / `Plan.Junc` / `PendHyp` / `FaceHyp` are either
     discharged for the real objects or come with non-vacuity lemmas (`isQ_kmapQ_init`, `isQ_kmapQ_runSteps`,
     `plan_ok`).
   - Confirm that no draft anchor or other provider is imported.
   - Confirm that `markRep` really uses the face-shape lemma and not an assumption.

Transient Lean checks go in `P/.lake/probes/AU-K/`; delete them afterwards. Build with
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-K/X.lean`. Disk is tight,
about 16 GB, so run no full builds. Another worker is writing `Internal/LocalLimit/Window*.lean`; ignore those files.

## Output

Write `P/review/audits/AU-K-thm25.md` with the verdict lines of the skill, each with its commands and outputs, plus any
finding:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- final `STATUS: PROVED | FAIL`

Do not edit any other file and do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and
any finding.
