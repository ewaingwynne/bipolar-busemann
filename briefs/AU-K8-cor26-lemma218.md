# Audit brief AU-K8: sealed anchors `BipolarBusemann.cor_2_6` (Cor 2.6) and `BipolarBusemann.lemma_2_18` (Lemma 2.18)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for **two sealed theorems**; read the
skill in full first. Read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-19, and S1-T1: in (2.5)
`c^{#(-1,1)}` should read `c^{#(1,-1)}`). Do not spawn subagents.

## Targets and baselines

- Manifest entries `thm.cor_2_6.v1` and `thm.lemma_2_18.v1`, state `SEALED`. Implementations:
  `BipolarBusemann.Internal.cor_2_6` and `BipolarBusemann.Internal.lemma_2_18` in `BipolarBusemann.Internal.Anchors.*`.
- Frozen files `P/BipolarBusemann/Frozen/Anchors/{cor_2_6,lemma_2_18}.lean`. The baseline is the freeze `8d25a12`; the
  seal commit is `a88016a`.
- Source `P/source/paper.txt`:
  - Cor 2.6 and (2.4)–(2.6): L715–L735.
  - Def 1.3 and (1.2), the law of `M_{n,ℓ,r}` and `C_{n,ℓ,r}`: L180–L200.
  - `E(r)`, `τ_r` and Lemma 2.18 with (2.15)–(2.18): L1205–L1245.
  - Def 2.17 and (2.14): L1190–L1210.

  Check formulas against the PDF `P/source/busemann.pdf`. Source audits: `P/review/source-audit/S1.md` (T1) and
  `S2.md`.
- Definitions used by the statements:
  - `coneEvent`, `walkPrefix`, `runSteps`, `KReps`;
  - `Weights.lawMn`, `Weights.massMn`, `Weights.c`, `weight`, `weightRep`, `faceCount`, `faceType`;
  - `eventR`, `tauR`, `Mnlr`, `Weights.lawZ`, `Weights.nuMass`.

  They were audited at M1 (`P/review/audits/AU-M1-defs.md`). Bind to that audit if the bytes are unchanged since
  `8d25a12`. Re-read `lawMn`, `massMn`, `weight`, `faceType`, `eventR` and `tauR` in full.

## Tasks (skill order), for each anchor

1. **Pin.** Check the ABI with `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.<name> BipolarBusemann.<name>`
   against the manifest.
2. **Reconstruct and table.** Reconstruct the statement independently from the source, fill the five-bin table, and fail
   on EXCESS. Check these points:
   - **Cor 2.6:**
     - the conditional law of the class equals `lawMn {c}` for every `c`;
     - `C_{n,ℓ,r} > 0`;
     - `C_{n,ℓ,r} = P[E]/c^{n−1}`, with the S1-T1-corrected exponent;
     - the hypothesis `0 < P[E]` is the paper's;
     - `walkPrefix ξ (n − 1)` is `Z|[0, n−1]`'s increments.
   - **Lemma 2.18:**
     - `0 < P[E(r)] < 1`;
     - the law (2.16) with `s(c) = n`;
     - the stopping time `τ_r` is the paper's;
     - the "lies in `M_r`" part is the null-complement conjunct;
     - indexing by `(ℓ, n)` with `Mnlr n ℓ r` gives the class set `M_r = ∪_ℓ M_{ℓ,r}`.
   - **Both:** the face-type orientation `ν(face x y) = c·ω_{y+1,x+1}` ↔ `faceCount (y+1) (x+1)`, checked against (1.8)
     and Def 1.2.
3. **Inhabitation.** Show the hypotheses are satisfiable. For Cor 2.6, for example `n = ℓ = r = 1`, with
   `P[E] > 0` for some `W`; AU-W1 has an explicit `Weights`. Show the conclusions are not vacuous.
4. **Seal.** Confirm the only change from the baseline is the proof body:
   `git -C P diff 8d25a12 a88016a -- BipolarBusemann/Frozen/Anchors/{cor_2_6,lemma_2_18}.lean`. Then run `lake build`
   on both anchors and `leanprobe.py axioms`.
5. **Provider sanity (no smuggling).** Read the providers and `P/BipolarBusemann/Internal/KMSW/{Cor26,Lemma218}*.lean`.
   Confirm:
   - no assumed hypothesis;
   - the use of the sealed Thm 2.5 chain is legitimate;
   - the recurrence argument for `{τ_r = ∞}` null (new `SkipFreeStepLaw` instance for `−R`) derives from the
     `Weights` fields;
   - no draft anchor or other provider is imported.

Put transient Lean checks in `P/.lake/probes/AU-K8/` and delete them afterwards. Compile with
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-K8/X.lean`. Disk is tight, so
run no full builds. Another worker is writing `Internal/Infinite/*`; ignore those files.

## Output

Write `P/review/audits/AU-K8-cor26-lemma218.md`. For each anchor, give the verdict lines of the skill, each with its
commands and outputs:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. Hard rules: `P/briefs/_hard_rules.md`.

Final message: the verdict lines for both anchors, and any findings.
