# Audit brief AU-CG: sealed anchors `BipolarBusemann.lemma_2_19_leftmost` and `BipolarBusemann.lemma_2_19_rightmost` (Lemma 2.19)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for **two sealed theorems**; read it
in full first. Read `P/CLAUDE.md` and `P/ERRATA.md`, in particular R1–R5, AUTO-12 (the premise `C_{ℓ,r} > 0`) and
AUTO-14 (the a.s.-defined conjunct). Do not spawn subagents.

## Targets and baselines

- **Manifest entries:** `thm.lemma_2_19_leftmost.v1` and `thm.lemma_2_19_rightmost.v2`, both state `SEALED`. The `.v2`
  is the R5 successor; only its docstring locator changed.
- **Implementations:** `BipolarBusemann.Internal.lemma_2_19_{leftmost,rightmost}`.
- **Baselines:**
  - leftmost: the freeze `8d25a12`;
  - rightmost: the re-freeze `0f3ea9f` (tag `surface-v2`), where its v2 bytes were set.
- **Seal commit:** `1412040`.
- **Source:** `P/source/paper.txt`, checked against the PDF:
  - Def 2.16 (leftmost/rightmost geodesics, L1180–L1200);
  - Def 2.17 and (2.14) (the law of M ∈ M_{ℓ,r}, L1190–L1210);
  - Lemma 2.19 and its proof, (2.17)–(2.21), L1255–L1368.
- **Source audit:** `P/review/source-audit/S2.md`, P9–P12.
- **Definitions:** `Weights.lawMLR`, `Weights.massMLR`, `MLR`, `MAll`, `leftPart?`, `rightPart?`, `geodLen?`,
  `leftPartOfRightmost?`, `rightPartOfRightmost?`, `IsLeftmostGeodesic`, `IsRightmostGeodesic`, `IsXDPGeodesic`,
  `LeftFaces`, `RightFaces`, `SideDarts`, `IsRestriction`, `IsLeftPart`, `IsRightPart`, the `OfRightmost` variants,
  `XDPKind.dist`.
  - They were audited at M1. If their bytes are unchanged since `8d25a12`, bind to that audit.
  - Re-read `leftPart?`, `IsRestriction`, `IsLeftPart` and `lawMLR` in full.

## Tasks (skill order), for each anchor

1. **Pin.** Check the ABI with `leanprobe.py abi` against the manifest.
2. **Reconstruct and tabulate.** Reconstruct the statement independently and build the five-bin table; fail on EXCESS.
   Check in particular:
   - Are `M^L` and `M^R` really the submaps left and right of the leftmost geodesic, including the geodesic itself,
     with the right root and marked face? Read the frozen `IsRestriction` and `IsLeftPart` precisely.
   - Is the conditional independence given `|P| = h` the paper's claim, with `cond` and with `h` ranging over all
     values?
   - Is the premise `C_{ℓ,r} > 0` (AUTO-12) faithful? The provider does not use it.
   - Is the rightmost version's use of the `OfRightmost` parts the paper's "same holds verbatim if P is the rightmost
     XDP geodesic"?
3. **Inhabitation.** The hypotheses are satisfiable. The sealed `lemma_2_18` and the mirror give `massMLR > 0` for some
   `W`, `ℓ`, `r`; you can also use `exampleWeights` with `ℓ = r = 1`. The conclusion is not vacuous.
4. **Seal.** Confirm that the only change from each baseline is the proof body
   (`git -C P diff <baseline> 1412040 -- <file>`). Run `lake build` on both anchors and `leanprobe.py axioms`.
5. **Provider sanity.**
   - Read the providers and `P/BipolarBusemann/Internal/CutGlue/{Phi,Weight,Lemma219}*.lean`.
   - Skim the chain (`Separation`, `LConn`, `Restrict`, `Pieces`, `Leftmost`, `Parts`, `Seam`, `SeamGeod`,
     `Inverse`; about 20k lines) for `Prop` packages and their non-vacuity lemmas.
   - Confirm no smuggled hypothesis.
   - Confirm that ported DLQG1 code is attributed (`PROVENANCE.md`).
   - Confirm that no draft anchor or provider is imported.

Put transient checks in `P/.lake/probes/AU-CG/` and delete them afterwards. Run no full builds. Another worker is writing
`Internal/Transport/*`; ignore those files.

## Output

Write `P/review/audits/AU-CG-lemma219.md`. For each anchor, give the skill's verdict lines with the commands and outputs
behind each:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines for both anchors and any findings.
