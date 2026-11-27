# Audit brief AU-LC: sealed anchor `BipolarBusemann.prop_2_11_limit_properties` (Prop 2.11, third statement)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly, for a **sealed theorem**; read the
skill in full first. Also read `P/CLAUDE.md` and `P/ERRATA.md` (R1–R4, AUTO-1…AUTO-21). Do not spawn subagents.

## Target and baseline

- **Manifest entry:** `thm.prop_2_11_limit_properties.v1` (state `SEALED`). The implementation is
  `BipolarBusemann.Internal.prop_2_11_limit_properties` in `BipolarBusemann.Internal.Anchors.prop_2_11_limit_properties`.
- **Frozen file:** `P/BipolarBusemann/Frozen/Anchors/prop_2_11_limit_properties.lean`. The baseline is `8d25a12`; the
  seal commit is `68a5fa9`.
- **Source:** `P/source/paper.txt`. Check formulas against the PDF.
  - Prop 2.11, L918–L935, in particular L927–L929: "an infinite bipolar-oriented planar map without sink or source".
  - Def 2.9 (`M_{−∞,∞}`), L842–L880.
- **Source audit:** `P/review/source-audit/S2.md`, Q1 (the "no sink and no source" claim) and P6.
- **Definitions used:** `ballOfPlane`, `LocalMap`, `LocalMap.IsLocallyPlanar`, `LocalMap.IsInfinite`, `Vtx`, `Glue`,
  `instQuiverVtx`, `endId`, `Weights.lawZ`.
  - They were audited at M1 (`P/review/audits/AU-M1-defs.md`).
  - If the bytes are unchanged since `8d25a12`, bind to that audit.
  - Re-read `Vtx`, `Glue`, `instQuiverVtx`, `IsLocallyPlanar` and `IsInfinite` in full regardless.

## Tasks (skill order)

1. **Pin.** Check the ABI with `leanprobe.py abi` against the manifest.
2. **Reconstruct and table.** Reconstruct the third statement independently, build the five-bin table, and fail on
   EXCESS. Check in particular:
   - Is the quiver on `Vtx ξ` really the whole-plane map? Its edges are all `λ_j`, `j ∈ ℤ`, with `Glue` as vertex
     identification. Could `Glue`, as frozen, identify too little or too much, and would that make "every vertex has in-
     and out-edges" or "no cycle" easier than the paper's statement?
   - Are "locally planar" (every ball is planar) and "infinite" (balls grow) faithful readings of "infinite planar map"?
   - "Bipolar-oriented with no sink and no source" means acyclic, plus every vertex has an incoming and an outgoing edge.
     Is anything missing, for example local finiteness?
3. **Inhabitation.** The conclusion is not vacuous: `lawZ` is a probability measure, and the a.s. set is non-empty.
4. **Seal.** Confirm the only change from the baseline is the proof body
   (`git -C P diff 8d25a12 68a5fa9 -- BipolarBusemann/Frozen/Anchors/prop_2_11_limit_properties.lean`). Then build the anchor
   with `lake build` and run `leanprobe.py axioms` on it.
5. **Provider sanity (no smuggling).**
   - Read `P/BipolarBusemann/Internal/Anchors/prop_2_11_limit_properties.lean` and
     `P/BipolarBusemann/Internal/LocalLimit/Props*.lean`.
   - Skim the chain they use: `Exhaust*` (`ae_vertexExh`), `Ball*`, `Internal/Infinite/*` (`glue_mono`,
     `present_is_lam`), and K1K3/K4a (`acycAll`, `isQ_kmapQ`).
   - Confirm that no hypothesis is assumed that the source proves, that every conditional helper is discharged, and that
     no draft anchor or other provider is imported.

Put transient Lean checks in `P/.lake/probes/AU-LC/` and delete them afterwards. Disk is tight, so run no full builds.
Another worker is writing `Internal/CutGlue/*`; ignore those files.

## Output

Write `P/review/audits/AU-LC-prop211-properties.md`. Give the verdict lines of the skill, each with its commands and
outputs: `DECLARATION_FIDELITY`, the five-bin table, inhabitation, `SEAL`, `AXIOMS`, and `STATUS: PROVED | FAIL`. Add any
finding. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any finding.
