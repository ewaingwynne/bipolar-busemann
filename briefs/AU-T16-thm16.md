# Audit brief AU-T16: sealed anchor `BipolarBusemann.thm_1_6` (Theorem 1.6, existence of the Busemann function along the boundary of M_{0,∞})

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly; read it in full first. Then read:
- `P/CLAUDE.md`;
- `P/ERRATA.md`, in particular:
  - R6, the quiver hazard: `HalfPlane ζ` is a `def` equal to `ℕ`, so a distance must elaborate with `instQuiverHalfPlane`, not the order category on ℕ;
  - AUTO-3: the frozen M_{0,∞} is the walk-built map;
  - AUTO-8: every x_k exists, and there is a measurable version X (BGW26a convention).

Do not spawn subagents.

## Target

- **Anchor:** `thm.thm_1_6.v1`, SEALED. The implementation is `BipolarBusemann.Internal.thm_1_6`
  (`BipolarBusemann/Internal/Anchors/thm_1_6.lean`).
- **Baseline:** the R6 re-freeze `2ac4754` (tag `surface-v3`). The seal is the latest commit touching
  `BipolarBusemann/Frozen/Anchors/thm_1_6.lean`.
- **Source:** `P/source/paper.txt`; check every formula against `P/source/busemann.pdf`.
  - Definition 1.5 is at L356–378.
  - Theorem 1.6 is at L379–393.
  - The proof is in §4. Find it by searching for "Proof of Theorem 1.6".
  - Also read [BG25] Theorem 1.4 and its proof (`P/source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`).
- **Definitions in the closure:**
  - `BipolarBusemann/Frozen/Busemann/*`: `BusemannAlong`, `BusemannExistsAlong`, `BusemannExists`, `IsBusemann`,
    `Admissible`, `XDPKind_fin_opt`;
  - `XDPKind.dist` with `instQuiverHalfPlane`;
  - `HalfPlane`, `xk`, `shiftSeq`, `Weights.lawZ`.

## Tasks (skill order)

1. **Pin.** Check the ABI.
2. **Reconstruct and tabulate.** Build the five-bin table; fail on EXCESS. Check in particular:
   - **Definition 1.5.** Is `IsBusemann` faithful to Definition 1.5? Check:
     - the quantification over every admissible sequence `w`;
     - the eventual equality of the distance differences with `U(k') − U(k)`;
     - the normalisation `U(0) = 0`;
     - the index set `K = ℤ`.
     Is `Admissible` the paper's admissible sequence, with injectivity, reachability and the "eventually" clauses?
   - **Vacuity (F2).** `IsBusemann` is vacuous if no admissible sequence exists. Decide whether the frozen statement
     `thm_1_6` could be proved trivially without one.
     - Does `BusemannExists` demand uniqueness or an admissible sequence?
     - Did the provider in fact prove one exists (`ae_east_admissible` in `Internal/Section4/Thm16East.lean`)?
     Report this explicitly. If the frozen statement is weaker than Definition 1.5 intends, that is a finding for the
     author, not a FAIL of the seal, provided the provider proves the strong form anyway.
   - **Carrier.** Run `set_option pp.explicit true` on the anchor statement and on `IsBusemann`'s body. Confirm that
     every distance elaborates on `HalfPlane (shiftSeq ξ 0)` with `instQuiverHalfPlane`.
   - **Conjunct 2.** It is the measurable-version strengthening of AUTO-8. Is the measurability of
     `X : (ℤ → Step) → ℤ → ℤ` meaningful (product σ-algebra)? Is the a.s. clause the same Busemann predicate?
   - **Boundary vertices.** Are both XDP kinds covered? Is `xk (shiftSeq ξ 0)` the paper's {x_k}_{k∈ℤ}, the boundary
     vertices of M_{0,∞}?
3. **Inhabitation.**
   - `Weights` has instances.
   - The a.s. statement is not about a null event. `W.lawZ` is a probability measure; cite where this is proved.
4. **Seal.** The only change from the baseline is the proof body. Run:
   - `lake build BipolarBusemann.Frozen.Anchors.thm_1_6`;
   - `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.thm_1_6 BipolarBusemann.thm_1_6`;
   - `python3 -I tools/quiver_scan.py`.
5. **Provider sanity.**
   - Read the provider, `Internal/Section4/Thm16*.lean`, `Internal/Section4/CommonCut*.lean` and
     `Internal/Section4/QBusLim.lean` (`busLim`, `busAlong_eq_of_isBusemann`, `isBusemann_busAlong`).
   - Conditional helpers (any `_of_…` lemma, `HatCtx`) must be discharged for the real objects, not assumed. Confirm
     `ae_hatCtx` discharges `HatCtx`.
   - Confirm that no DRAFT_SORRY anchor or provider is imported. Check the manifest states and the import closure of
     the provider.

Put transient checks in `P/.lake/probes/AU-T16/` and delete them afterwards. Run no full builds. Another worker writes
`Internal/Section4/HatPrime*`; ignore it.

## Output

Write `P/review/audits/AU-T16-thm16.md` with the skill's verdict lines:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings, including the F2 vacuity assessment. Do not edit any other file and do not commit. The hard rules in
`P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
