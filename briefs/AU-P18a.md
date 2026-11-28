# Audit brief AU-P18a: sealed anchors `prop_1_8_exists_y`, `prop_1_8_iii`, `prop_1_8_iv` (Proposition 1.8: Busemann function along y_k)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Read first:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full. Follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`: R6 (the quiver hazard), AUTO-5 and AUTO-8.
- `P/review/audits/AU-T16-thm16.md` and `P/review/audits/AU-T17-thm17-iii-iv.md`. These anchors are the y_k analogues of
  `thm_1_6` and `thm_1_7_iii/iv`. Bind to those audits for shared definitions whose bytes are unchanged.

## Targets

All three anchors are SEALED; check the manifest for the version ids:
- `thm.prop_1_8_exists_y.v1`
- `thm.prop_1_8_iii.v2`
- `thm.prop_1_8_iv.v2`

The implementations are in `Internal/Anchors/prop_1_8_{exists_y,iii,iv}.lean`. The baseline is `2ac4754` (tag
`surface-v3`).

**Source.** `P/source/paper.txt` L440–490 (Proposition 1.8 and Definition 1.5). Check every formula against
`P/source/busemann.pdf`.

**Definitions in the closure.** `yVtx` (the vertices of the leftmost path β_0^V from x_0), `BusemannExistsAlong` and
`BusemannAlong` with `K = Set.Ici 0`, `IsBusemann`, `Admissible`.

## Tasks (skill order), for each anchor

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - **The index set.** `K = Set.Ici 0 ⊆ ℤ`, with `yVtx … k.toNat`. Is `{y_k}_{k ≥ 0}` the paper's sequence: y_0 = x_0, and
     y_k the k-th vertex of β_0^V? Is the `toNat` coercion harmless on `K`?
   - **Existence conjunct.** Is it non-vacuous, i.e. does `BusemannExists` demand an admissible sequence (F2)? Is the
     measurable-version strengthening as in `thm_1_6`?
   - **(iii).** Check the sign conventions against the frozen `IsBusemann`, the range `k : ℕ+`, and the use of natural
     subtraction `(k : ℕ) - 1`.
   - **(iv).** Is the support statement non-degenerate, given `hY`?
   - **Carrier.** Check it via `pp.explicit`.
3. **Inhabitation.** The hypotheses of (iii) and (iv) are satisfiable via `prop_1_8_exists_y` conjunct 2.
4. **Seal.** Confirm that only the proof body changed. Then run:
   - `lake build`
   - `python3 -I tools/leanprobe.py axioms`
   - `python3 -I tools/quiver_scan.py`
5. **Provider sanity.**
   - Read the providers.
   - Skim `Internal/Section4/Prop18Y*.lean` and `Prop18B*.lean`.
   - Confirm no conditional helper is assumed: `ae_prop18_z_of_exists` must not be on these anchors' chain.
   - Confirm no DRAFT_SORRY anchor or provider is in the import closure.
   - For (iv), confirm that the two positive-probability events use only frozen `Weights` fields.

Put transient checks in `P/.lake/probes/AU-P18a/` and delete them when you finish. Run no full builds. Other workers write
`Internal/Section4/BdCore*` and `BdDict*`; ignore them.

## Output

Write `P/review/audits/AU-P18a-prop18-y.md`. For each anchor, give the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file, and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for all three anchors, and any findings.
