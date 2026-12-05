# Audit brief AU-LAST: sealed anchors `prop_1_8_v` and `lemma_4_12`

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Read first:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full. Follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`, in particular R5, R6 and AUTO-28 through AUTO-31.
- `P/review/audits/AU-L47.md` and `AU-P18a-prop18-y.md`. Bind to them for shared definitions whose bytes are unchanged.

## Targets

`thm.prop_1_8_v.v2` and `thm.lemma_4_12.v3`, both SEALED.

- **Implementations.** `Internal/Anchors/{prop_1_8_v,lemma_4_12}.lean`.
- **Baseline.** `2ac4754`.
- **Source.** `P/source/paper.txt`: Prop 1.8(v) at L482, and Lemma 4.12 at L2686–2688, with its proof and the definition of
  H^q_k (Definition 4.11, around L2676–2680). Check every formula against the PDF.
- **Definitions in the closure.** `sliceH`: the repaired barrier-difference region; read its docstring. Also `sliceG`,
  `qGeodY`, `yVtx`, `MapWM`, `IndepFun` of the `ℕ → ℤ` processes, and `iIndepFun` over `ℕ+`.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - **prop_1_8_v.** Is `IndepFun (fun ξ k => Y ξ k) (fun ξ k => X ξ k) W.lawZ`, as processes `ℕ → ℤ`, the paper's "Y is
     independent of X|[0,∞)"? Is it non-degenerate, given that both are measurable? Are the hypotheses jointly satisfiable
     via `thm_1_6` and `prop_1_8_exists_y`?
   - **lemma_4_12.** Is `sliceH` the paper's H^q_k (Definition 4.11), including at "pinch" indices, where a quadrant cut
     vertex lies on both rays? The repaired region should contain the faces between `P_{y_{k-1}}[→t]` and the boundary
     edge. Check the four conjuncts, read from the frozen statement:
     - a.s. all `G_k`, `H_k` (k ≥ 1) are defined;
     - G i.i.d.;
     - H i.i.d.;
     - G ⟂ H as processes over ℕ+.
3. **Inhabitation.** Prove the satisfiability of every hypothesis with compiled probes.
4. **Seal.** Confirm the only change from the baseline is the proof body. Run `lake build`, `python3 -I tools/leanprobe.py
   axioms` and `python3 -I tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the providers, `Internal/Section4/RestS1Assembly.lean` (`prop_1_8_v_final`, `lemma_4_12_final`), `SideMirrorGeod`
     (`sideMirror`) and `HTransportMain` (`hTransport`).
   - Trace that every conditional helper on the chain is discharged.
   - Check that every Prop package has its a.s. lemma: `QMirror`, `QMirrorV`, `HalfHat`, `SliceGood5` and the rest. Grep for
     the `ae_` lemmas.
   - Confirm no DRAFT_SORRY anchor remains. Every theorem anchor in the manifest should now be SEALED.

Put transient checks in `P/.lake/probes/AU-LAST/` and delete them afterwards. Run no full builds.

## Output

Write `P/review/audits/AU-LAST.md`. For each anchor, give the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for both anchors and any findings.
