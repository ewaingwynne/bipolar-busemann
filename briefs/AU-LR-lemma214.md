# Audit brief AU-LR: sealed anchor `BipolarBusemann.lemma_2_14` (Lemma 2.14: reflection of the plane law)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit.

Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read it in full first.
Read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-21; in particular AUTO-4 and AUTO-9, and S2-P7: "the statement
is distributional"). Do not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.lemma_2_14.v1`, state `SEALED`.
- **Implementation:** `BipolarBusemann.Internal.lemma_2_14` in `BipolarBusemann.Internal.Anchors.lemma_2_14`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/lemma_2_14.lean`. The baseline is `8d25a12`; the seal commit is
  `77af79d`.
- **Source:** `P/source/paper.txt`, checked against the PDF:
  - (2.12) dual weights, L1045–L1060;
  - Lemma 2.14, L1068–L1070;
  - its proof and use, L1070–L1100.
- **Source audit:** `P/review/source-audit/S2.md` (P7, P8).
- **Definitions:** `Weights.dual`, `LocalMap.mirror`, `Weights.IsPlaneLaw`, `LocalMap` with its measurable space. These
  were audited at M1. Bind to that audit if the bytes are unchanged since `8d25a12`. In any case, re-read
  `LocalMap.mirror` (what does it invert, and what does it keep?), `Weights.dual` and `IsPlaneLaw` in full.

## Tasks (skill order)

1. **Pin.** Check the ABI: `leanprobe.py abi` against the manifest.
2. **Reconstruct and table.** Reconstruct Lemma 2.14 and fill in the five-bin table; fail on EXCESS. Check in particular:
   - Is the paper's "reflection" exactly `LocalMap.mirror`? It should be the orientation-reversing homeomorphism of
     the plane that keeps edge orientations and the root.
   - Is the paper's claim the law equality `(law of (M^Ω, λ_0)) ∘ mirror⁻¹ = law of (M^{Ω*}, λ_0)`? (S2-P7 says it is
     distributional.)
   - Does quantifying over all `μ`, `μ'` satisfying `IsPlaneLaw` add or drop anything?
3. **Inhabitation.** Show `IsPlaneLaw` is satisfiable for `W` and for `W.dual` (the sealed `prop_2_11_limit`
   provides measures), so the statement is not vacuous.
4. **Seal.**
   - The diff `git -C P diff 8d25a12 77af79d` changes only the proof body.
   - `lake build` of the anchor succeeds.
   - `leanprobe.py axioms` shows only standard axioms.
5. **Provider sanity.** Read the provider, `Internal/LocalLimit/Reflect.lean` and `Internal/Mirror/*`. Confirm:
   - no smuggled hypothesis;
   - the sealed `prop_2_11_limit` is used legitimately;
   - `lawMnRooted_dual` is proved, not assumed;
   - no draft anchor or provider is imported.

Put transient checks in `P/.lake/probes/AU-LR/` and delete them afterwards. Run no full builds. Another worker is writing
`Internal/CutGlue/*`; ignore those files.

## Output

Write `P/review/audits/AU-LR-lemma214.md` with the verdict lines of the skill, each with its commands and outputs, and any
finding. The verdict lines are `DECLARATION_FIDELITY`, the five-bin table, inhabitation, `SEAL`, `AXIOMS`, and
`STATUS: PROVED | FAIL`.

Do not edit any other file and do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and
any finding.
