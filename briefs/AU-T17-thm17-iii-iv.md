# Audit brief AU-T17: sealed anchors `BipolarBusemann.thm_1_7_iii` and `BipolarBusemann.thm_1_7_iv` (Theorem 1.7 (iii), (iv))

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Read first:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full. Follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`, in particular:
  - **R6**, the quiver hazard: every distance must elaborate with `instQuiverHalfPlane`.
  - **AUTO-5**, Theorem 1.7 item conventions.
  - **AUTO-8**, the measurable version of `X`.
- `P/review/audits/AU-T16-thm16.md`. It is the audit of `thm_1_6`, which shares `BusemannAlong`, `IsBusemann`, `Admissible` and
  `xk`. Bind to it for the shared definitions if their bytes are unchanged.

## Targets

- **Anchors:** `thm.thm_1_7_iii.v1` and `thm.thm_1_7_iv.v1`, both SEALED.
  - The implementations are `BipolarBusemann.Internal.thm_1_7_iii` and `BipolarBusemann.Internal.thm_1_7_iv`, in
    `Internal/Anchors/thm_1_7_{iii,iv}.lean`.
- **Baseline:** `2ac4754` (tag `surface-v3`). The seal is the latest commit touching each anchor file.
- **Source:** `P/source/paper.txt` L399–420, Theorem 1.7 and the remark after it. Check every formula against
  `P/source/busemann.pdf`. Also read the proof in §4: search for "Theorem 1.7", "(iii)" and "(iv)". Compare with [BG25]
  Theorem 1.7 in `P/source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`.

## Tasks (skill order), for each anchor

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table and fail on EXCESS. Check in particular:
   - **(iii).**
     - The sign conventions: LDP gives `X(k) − X(k−1) ≤ −1`; SDP gives `≥ −1`. Do these match the paper's printed (iii)
       under the frozen `IsBusemann` convention, `U(k') − U(k)` = the limit of `d(x_{k'}, w) − d(x_k, w)`?
     - The range is `k ≥ 1`, and the statement is almost sure for all `k` simultaneously.
   - **(iv).**
     - "The support of the law of X(1) is not a singleton". Is the frozen `¬ ∃ c, (W.lawZ.map (X · 1)).support = {c}` faithful?
     - Does Mathlib's `Measure.support` have the intended meaning on `ℤ` with its discrete topology? Check the instances in
       `pp.explicit`.
     - Could the statement hold for a degenerate reason, for example a measure whose support is empty?
   - **The hypotheses `hX`, `hB`.** They are an arbitrary measurable `X` with the a.s. `BusemannAlong` predicate, the paper's
     "let X be the Busemann function as in Theorem 1.6". `IsBusemann` alone is weaker than Definition 1.5 (AU-T16 note). Does
     that make (iii)/(iv) weaker or stronger than the paper? Hypotheses that are weaker than the paper's give a stronger
     theorem, which is fine. Confirm that the hypotheses are satisfiable: the sealed `thm_1_6` conjunct 2 supplies such an `X`.
3. **Inhabitation.** The hypotheses `hX`, `hB` are jointly satisfiable via `thm_1_6`; cite it. `W.lawZ` is a probability
   measure.
4. **Seal.** Check that the only change from the baseline is the proof body. Run:
   - `lake build` on both anchor modules;
   - `python3 -I tools/leanprobe.py axioms <module> <decl>` for each;
   - `python3 -I tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the providers and skim `Internal/Section4/Thm17*.lean`. Confirm that no conditional helper's hypothesis is assumed
     rather than discharged.
   - Confirm that no DRAFT_SORRY anchor or provider is in the import closure. Check the manifest states.
   - For (iv), check that the two positive-probability events in `Thm17Main` really are positive-probability for every
     `Weights`. The provider uses (1.3)/(1.4) via `Thm17Wts`. Read the `Weights` fields to confirm that these conditions are
     part of the frozen `Weights`, not new assumptions.

Put transient checks in `P/.lake/probes/AU-T17/` and delete them afterwards. Run no full builds. Other workers write
`Internal/Section4/GeoMeas*`; ignore them.

## Output

Write `P/review/audits/AU-T17-thm17-iii-iv.md`. For each anchor, give the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for both anchors and any findings.
