# Audit brief AU-W1: sealed anchor `BipolarBusemann.exists_unique_quadrantLaw` ((3.3)–(3.4): existence and uniqueness of the conditioned law)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code you
audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read the skill in
full first. Also read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-19). Do not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.exists_unique_quadrantLaw.v1` in `P/frozen-anchor-manifest.json`. State `SEALED`, with its ABI
  hash; implementation `BipolarBusemann.Internal.exists_unique_quadrantLaw` in
  `BipolarBusemann.Internal.Anchors.exists_unique_quadrantLaw`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`.
  - Its approved `DRAFT_SORRY` baseline is the version at commit `8d25a12`
    (`git -C P show 8d25a12:BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`).
  - The seal commit is `b0f4ef4`.
- **Source:** `P/source/paper.txt` §3, (3.1)–(3.4), L1380–L1450. For formulas use the PDF `P/source/busemann.pdf`; the
  transcript garbles hats and fractions.
- **Source audit:** `P/review/source-audit/S3.md`, items P1, P2 and Q1 on (3.3)/(3.4).
- **Definitions:** the statement uses the frozen definitions `IsQuadrantLaw`, `Weights`, `Weights.nu`, `Weights.U`,
  `partSum`, `Step`, `Step.vec`, `ladderH`/`ladderT`, `Weights.lawN` and the Step measurable space. They were audited
  at M1 (`P/review/audits/AU-M1-defs.md`).
  - If a definition's bytes are unchanged since the freeze (`git -C P log --oneline -- <file>`; the freeze is `8d25a12`),
    bind to that audit.
  - Otherwise audit it.
  - Either way, re-read the bodies of `IsQuadrantLaw` and `Weights.U`.

## Tasks (skill order: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. **Pin identity:** path, export, kind, and ABI. Check
   `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw BipolarBusemann.exists_unique_quadrantLaw`
   against the manifest.
2. **Reconstruct and table.**
   - Reconstruct (3.3)–(3.4) and the claim "P̂_z is the law of a Markov chain" independently from the source. This is the
     existence and uniqueness of the law of the conditioned walk started at height x.
   - Build the five-bin binder table for `(W : Weights) (x : ℕ)`, and fail on EXCESS.
   - Check in particular:
     - that `IsQuadrantLaw` is exactly the h-transform prefix formula;
     - that `W.U` is the paper's U of (3.2), including `U(0) = 1`;
     - that the start height `y` of R̂ is legitimately absent;
     - that uniqueness among probability measures is the right reading of "the law".
3. **Inhabitation:** the conclusion is not vacuous (an IsQuadrantLaw measure exists for every W and x), and `W.U x > 0` so
   that the formula makes sense.
4. **Seal:** the only change from the baseline is the proof body `by exact BipolarBusemann.Internal.exists_unique_quadrantLaw W x`
   (`git -C P diff 8d25a12 b0f4ef4 -- BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`). Then compile with
   `lake build BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw` and run
   `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw BipolarBusemann.exists_unique_quadrantLaw`.
5. **Provider sanity (no smuggling).**
   - Read `P/BipolarBusemann/Internal/Anchors/exists_unique_quadrantLaw.lean` and `P/BipolarBusemann/Internal/Walk/*.lean`.
     Skim the generic library they call: `P/BipolarBusemann/Infrastructure/Walk/CondWalk/{Kernel,Density,Unique,Trajectory}.lean`
     and `Fluct/{Basic,Ladder,LadderLaw,RenewalCore,Renewal,Harmonic}.lean`.
   - Confirm the following:
     - no hypothesis is assumed that the source proves;
     - every `Prop` package has a non-vacuity lemma;
     - no draft anchor or other provider is imported;
     - the `SkipFreeStepLaw` instance and `U_eq_renewalU` really derive from the `Weights` fields, with no hidden
       assumption;
     - the cylinder and `partSum` identifications are correct.

Transient Lean checks go in `P/.lake/probes/AU-W1/` and must be deleted afterwards. Build with:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-W1/X.lean`.
Another worker is writing `BipolarBusemann/Internal/KMSW/PeelQ*.lean`; ignore those files.

## Output

Write `P/review/audits/AU-W1-quadrant-law.md`. It contains the verdict lines of the skill, each with the commands and outputs
that support it, plus any finding. The verdict lines are `DECLARATION_FIDELITY`, the five-bin table, inhabitation,
`SEAL`, `AXIOMS` and a final `STATUS: PROVED | FAIL`. Do not edit any other file; do not commit. Hard rules:
`P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
