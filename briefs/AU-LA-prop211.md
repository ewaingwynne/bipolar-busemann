# Audit brief AU-LA: sealed anchor `BipolarBusemann.prop_2_11_exists` (Prop 2.11, first statement)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read it in
full first. Also read `P/CLAUDE.md` and `P/ERRATA.md`: R1–R4, AUTO-1…AUTO-19, E-cand-2 (the exponent is `n_k^α`), and
AUTO-11/AUTO-17 (the adopted Appendix A route). Do not spawn subagents.

## Target and baseline

- **Manifest entry.** `thm.prop_2_11_exists.v1` in `P/frozen-anchor-manifest.json`: state `SEALED`, ABI hash,
  implementation `BipolarBusemann.Internal.prop_2_11_exists` in `BipolarBusemann.Internal.Anchors.prop_2_11_exists`.
- **Frozen file.** `P/BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`. Its approved `DRAFT_SORRY` baseline is the
  freeze commit `8d25a12`; the seal commit is `6d78a27`.
- **Source.** `P/source/paper.txt`:
  - Prop 2.11, first statement, L918–L926;
  - the event `E(n, ℓ, r)` of (2.3), L713–L715;
  - Lemma A.1, L3166–L3180;
  - its use in the proof of Prop 2.11, L3302–L3304.

  Formulas are in the PDF `P/source/busemann.pdf`. The source audit is `P/review/source-audit/S2.md` (T1 = E-cand-2,
  P13).
- **Definitions.** The statement uses the frozen definitions `coneEvent`, `Zwalk`, `incr`, `Weights`, `Weights.lawZ`,
  `Weights.nu`, `Weights.nuMass` and `Step.vec`. These were audited at M1 (`P/review/audits/AU-M1-defs.md`).
  - If a definition's bytes are unchanged since `8d25a12` (`git -C P log --oneline -- <file>`), bind to that audit.
  - Re-read the bodies of `coneEvent`, `Zwalk` and `incr` in any case.

## Tasks (skill order)

1. **Pin.** Check path, export, kind, and the ABI, by running
   `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.prop_2_11_exists BipolarBusemann.prop_2_11_exists` and
   comparing with the manifest.
2. **Reconstruct and table.** Reconstruct the statement independently from the source, then fill the five-bin binder table
   for `(W : Weights)` and every existential; fail on EXCESS. Check in particular:
   - the quantifier order: ℓ, r, the sequence and the constants may depend on Ω (that is, on `W`), and nothing else;
   - that `α ∈ (0,1)` is at least as strong as the paper's claim. The paper says "for some α ∈ (0,1)". Lemma A.1 gives
     any α in `(1/2 + 1/(2+η), 1)`; the anchor only needs one.
   - that `StrictMono n` with `n k ≥ 1` matches "infinite increasing sequence of distinct positive integers";
   - that indexing by `k ≥ 0` rather than `k ≥ 1` is harmless;
   - that `coneEvent (n k) ℓ r` is exactly `E(n_k, ℓ, r)` of (2.3), including the time convention `n − 1` and the
     translated cone `[0, ∞) × [−r+1, ∞)`;
   - that the bound `ofReal (c₁ exp(−c₂ n_k^α))` is the E-cand-2-corrected form.
3. **Inhabitation.** The conclusion is not vacuous: `lawZ` is a probability measure and the bound is positive.
4. **Seal.** Confirm that the only change from the baseline is the proof body
   `by exact BipolarBusemann.Internal.prop_2_11_exists W`: run
   `git -C P diff 8d25a12 6d78a27 -- BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`. Then run
   `lake build BipolarBusemann.Frozen.Anchors.prop_2_11_exists` and `leanprobe.py axioms` on the anchor.
5. **Provider sanity (no smuggling).**
   - Read `P/BipolarBusemann/Internal/Anchors/prop_2_11_exists.lean` and `P/BipolarBusemann/Internal/LocalLimit/*.lean`,
     which cover the connector, paths, middle phase and assembly.
   - Skim `P/BipolarBusemann/Infrastructure/{Arith,Probability/{Truncation,HoeffdingMax,Pigeonhole},Walk/FixedPath}.lean`.
   - Confirm:
     - no hypothesis is assumed that the source proves;
     - every `Prop` package has a non-vacuity lemma (`PathNums.Supported` via `exists_pathNums`, `MiddleWindow` via
       `exists_middleWindow`);
     - no draft anchor or other provider is imported;
     - the two-sided to one-sided transfer (`measurePreserving_twoToOne`, `coneEvent_eq_preimage`) is correct;
     - no constant depends on `k`.
   - The proof follows the adopted AUTO-11/AUTO-17 route (truncation, pigeonhole, Hoeffding, exact connector) rather
     than [Sto67] and Rosenthal. Check that this route proves the statement as printed.

Transient Lean checks go in `P/.lake/probes/AU-LA/` and are deleted afterwards. Build with:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-LA/X.lean`.
Another worker is writing `BipolarBusemann/Internal/KMSW/Thm25*.lean` and `Internal/Anchors/thm_2_5.lean`; ignore those files.

## Output

Write `P/review/audits/AU-LA-prop211.md` with the verdict lines of the skill, each with the commands and outputs that
support it, and any finding:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- a final `STATUS: PROVED | FAIL`

Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply. Final message: the verdict
lines and any finding.
