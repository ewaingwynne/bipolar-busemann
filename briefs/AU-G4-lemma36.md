# Audit brief AU-G4: sealed anchor `BipolarBusemann.lemma_3_6` (Lemma 3.6), and the repaired definitions `IsInfGeodesic` and `IsQMostGeodesic`

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/bipolar-busemann`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly; read it in full first. Read
`P/CLAUDE.md` and `P/ERRATA.md`, in particular:
- R5 (the barrier repair of `IsQMostGeodesic`) and AUTO-23/24;
- R6 (finding F7: `IsInfGeodesic` measured distance in the wrong quiver) and AUTO-25.

Do not spawn subagents.

## Why this audit is special

The previous text-level reviews (the M1 audits, and R5b-review-1/2) missed F7. The text of `IsInfGeodesic` looked right,
but it elaborated at `V := ℕ` with Mathlib's order-category quiver. **Every definition in this audit must be checked after
elaboration**:
- use `set_option pp.explicit true` and `#print`;
- run `python3 -I P/tools/quiver_scan.py`;
- confirm that each distance or path predicate resolves at `HalfPlane ζ` with `instQuiverHalfPlane ζ`.

## Targets

1. **Definitions, re-audited after R5 and R6:**
   - `def.IsInfGeodesic.v2` (`Frozen/Quadrant/IsInfGeodesic.lean`);
   - `def.IsQMostGeodesic.v3` (`Frozen/Quadrant/IsQMostGeodesic.lean`);
   - its closure members `BetweenEdgesHalf`, `BetweenFacesHalf`, `rightPathEdgesHalf`, `leftPathEdgesHalf`,
     `rightPathHalf`, `leftPathHalf`, `FaceAdjHalf`, `faceSideHalf`, `HalfPlane`, `instQuiverHalfPlane`, `XDPKind.dist`.

   Check against Definition 3.5 (`P/source/paper.txt:L1586-1598`, against the PDF):
   - "infinite XDP geodesic from x": every finite subpath is an XDP geodesic in the half-plane map;
   - "leftmost": every other infinite XDP geodesic from x lies to the right of p and to the left of the rightmost
     directed path from x, including the vertices and edges on these paths.
2. **Anchor:** `thm.lemma_3_6.v3`, SEALED. The implementation is `BipolarBusemann.Internal.lemma_3_6`.
   - Statement: `∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p, IsQMostGeodesic left xdp ζ x p`.
   - Source: Lemma 3.6 (`paper.txt:L1599-1603`) and its proof (L1856–1860, "verbatim as [BG25, Lemma 4.6]").
   - Baseline: the R6 re-freeze `2ac4754` (tag `surface-v3`). The seal commit is the latest commit touching
     `BipolarBusemann/Frozen/Anchors/lemma_3_6.lean`.

## Tasks (skill order)

1. **Pin.** Check the ABI of the anchor and of both definitions against the manifest
   (`python3 -I P/tools/leanprobe.py abi …`).
2. **Reconstruct and tabulate.** Build the five-bin table for the anchor; fail on EXCESS. Check in particular:
   - Is `∀ x : HalfPlane ζ` (every vertex id) the paper's "every vertex x of M̂"?
   - Is uniqueness as functions `ℕ → ℕ` (edge ids) faithful?
   - Is the barrier clause the literal Definition 3.5? Check both `left` values, and both `xdp` kinds (LDP and SDP).
3. **Inhabitation.** The statement is not vacuous: `IsQuadrantLaw` has a solution (sealed `exists_unique_quadrantLaw`).
   Also check that the definitions are satisfiable for real objects. The provider proves existence. Confirm that a
   q-most geodesic is in fact produced, rather than the `∃!` holding for a degenerate reason.
4. **Seal.** The only change from `2ac4754` is the proof body. Run `lake build` and `leanprobe.py axioms`.
5. **Provider sanity.**
   - Read `P/BipolarBusemann/Internal/Anchors/lemma_3_6.lean` and skim `P/BipolarBusemann/Internal/Quadrant/InfGeod*.lean`
     (about 4500 lines) and `FinGeod*.lean`.
   - The `Prop` packages `BarrierLink`, `LocalOut` and `RestrictLink` must be discharged by theorems (`localOut_true`,
     `localOut_false`, `beadRestrictLink`), not assumed by the provider.
   - Confirm no smuggled hypothesis, and that no DRAFT_SORRY anchor or provider is imported.

Put transient checks in `P/.lake/probes/AU-G4/` and delete them afterwards. Run no full builds. Another worker writes
`Infrastructure/Brownian/*`; ignore it.

## Output

Write `P/review/audits/AU-G4-lemma36.md`. Give verdicts for the two definitions (DEFINITION_FIDELITY with the elaborated
forms) and for the anchor:
- `DECLARATION_FIDELITY`
- the five-bin table
- inhabitation
- `SEAL`
- `AXIOMS`
- `STATUS: PROVED | FAIL`

Add any findings. Do not edit any other file and do not commit. The hard rules in `P/briefs/_hard_rules.md` apply.

Final message: the verdict lines and any findings.
