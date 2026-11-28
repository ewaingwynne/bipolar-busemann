# Audit brief AU-P18b: sealed anchors `prop_1_8_exists_z` and `prop_1_8_law_z` (Proposition 1.8: z_k, and Y_{-1} =ᵈ Y)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Do not spawn subagents.

Before you start, read:
- `~/.claude/skills/lean-statement-audit/SKILL.md`, in full. Follow it exactly.
- `P/CLAUDE.md`.
- `P/ERRATA.md`, in particular R6, AUTO-5, AUTO-8 and AUTO-29.
- `P/review/audits/AU-P18a-prop18-y.md`. It audits the y_k analogues; bind to it for shared definitions whose bytes are unchanged.

## Targets

- **Anchors:** `thm.prop_1_8_exists_z.v1` and `thm.prop_1_8_law_z.v1`, both SEALED.
- **Implementations:** in `Internal/Anchors/prop_1_8_{exists_z,law_z}.lean`.
- **Baseline:** `2ac4754`.
- **Source:** `P/source/paper.txt` L440–490, in particular L484–486, which cover z_k, Y_{-1} and the equality in law. Check every
  formula against the PDF.
- **Definitions in the closure:** `zVtx`, the vertices of the leftmost path β_{-1}^V from x_{-1}. Also `xk`, `IdentDistrib` on
  `ℕ → ℤ`, and the product σ-algebra.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table and fail on EXCESS. Check in particular:
   - Is `zVtx ζ k` the paper's z_k? That is: z_0 = x_{-1}, and z_k is the k-th vertex of the leftmost path from x_{-1}.
   - Is `exists_z` non-vacuous, as for `exists_y`?
   - For `law_z`: is `IdentDistrib Y₁ Y W.lawZ W.lawZ` the paper's Y_{-1} =ᵈ Y, as random elements of `ℕ → ℤ` (the whole process,
     not only the marginals)?
   - The `law_z` hypotheses take arbitrary measurable versions `Y`, `Y₁` with the a.s. Busemann predicate. Are they jointly
     satisfiable? Use `exists_y` and `exists_z`, conjunct 2.
   - Could `law_z` hold for a degenerate reason, for example because the hypotheses are unsatisfiable, or `IdentDistrib` is
     vacuous for non-measurable functions?
3. **Inhabitation.** Discharge the `law_z` hypotheses with the two `exists` anchors. A compiled probe is wanted.
4. **Seal.** Confirm only the proof body changed. Run:
   - `lake build`
   - `python3 -I tools/leanprobe.py axioms`
   - `python3 -I tools/quiver_scan.py`
5. **Provider sanity.**
   - Read the providers.
   - Skim `Internal/Section4/BdDict*.lean`, `BdCore*.lean` and `Prop18YZ.lean`.
   - Confirm that `ae_prop18_z_of_exists` is discharged by `prop18_z_unconditional`, not assumed.
   - Confirm the law_z route (uniqueness + `law_hat_tau (-1)`) has no assumed hypothesis.
   - Confirm no DRAFT_SORRY anchor or provider is in the import closure.

Put transient checks in `P/.lake/probes/AU-P18b/` and delete them when you finish. Run no full builds. Other workers write
`Internal/Section4/BdCoreRoot*` and `BdDictFinal*`; ignore them.

## Output

Write `P/review/audits/AU-P18b-prop18-z.md`. For each anchor, give the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file, and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for both anchors and any findings.
