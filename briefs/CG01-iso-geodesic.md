# Brief CG01: isomorphism invariance of the frozen side/part definitions, and geodesic basics (packets CG0 and CG1)

## Goal

This brief covers packets CG0 and CG1 of `review/plans/maps-side-design.md`. Read §3, especially §3.1–§3.4 and the step
list S1, S2 and S11, and the packet table in §6. They open the Lemma 2.19 chain:
CG0/1 → CG2 → CG3 → … → CG12.

## Frozen objects (read precisely; design §3.1 summarizes them)

- `Frozen/Geodesic/*`: `faceOf`, `FaceAdj`, `MapFace`, `LeftFaces`, `RightFaces`, `SideDarts`, `IsDartPath`,
  `IsDartPathFromTo`, `IsSimplePath`, `IsXDPGeodesic`, `IsLeftmostGeodesic`, `IsRightmostGeodesic`, `IsRestriction`,
  `IsLeftPart`, `IsRightPart`, `IsLeftPartOfRightmost`, `IsRightPartOfRightmost`, `leftPart?`, `rightPart?`, `geodLen?`,
  `leftPartOfRightmost?`, `rightPartOfRightmost?`, `XDPKind`, `XDPKind.dist`.
- `Frozen/Maps/*`: `DIso`, `isoSetoid`, `IsBipolar`, `MAll`, `MLR`, `MapWM`, and the rest.

## Deliverables (names indicative; rule 12)

1. **CG0, `DIso` transport (S11).** Every frozen predicate and function listed above is invariant under `DIso`:
   - a `DIso M M'` maps faces to faces, `FaceAdj` to `FaceAdj`, `LeftFaces`/`RightFaces`/`SideDarts` of a dart path to
     those of the image path, XDP geodesics to XDP geodesics, leftmost to leftmost, and restrictions to restrictions,
     with the marked face handled;
   - consequently `leftPart?`, `rightPart?`, `geodLen?` and the `OfRightmost` variants are well defined on classes,
     i.e. independent of the representative.

   State the class-level statement in the form the frozen `MAll`/`MLR` quotients need.
2. **CG1, geodesic basics (S1, S2).** For `IsBipolar M` and each `XDPKind`:
   - an XDP geodesic from the source to the sink exists;
   - all XDP geodesics between two vertices have the same length, the value of `XDPKind.dist` as a natural number;
   - the prefix property holds: a prefix of a geodesic is a geodesic between its endpoints;
   - `geodLen?` is `some` of that length.

   DLQG1's `DirectedDistances.PlanarMap.GeneralEndpointGeodesic` and `DirectedPath/*` are on the allowed list; reuse
   them where the carriers match.
3. **Non-vacuity.** Show the transported predicates on a concrete map: the one-edge map and a two-edge map, using
   `Thm25` or `Cor26` concrete examples if helpful.

## Placement and validation

- New modules go in `BipolarBusemann/Internal/CutGlue/*.lean` (≤ 1500 lines each, module headers).
- AUTO-21 allows porting lemmas from DLQG1 `PlanarPath*` files. Each ported file gets this header:
  ```
  -- Adapted from DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b, <file>), Apache-2.0.
  ```
  Report every ported file, so the orchestrator can log it in `PROVENANCE.md`.
- Never import a DRAFT_SORRY anchor or any provider.
- Validation: `lake build` per module, `#print axioms` in a probe (deleted afterwards), and a grep for forbidden
  constructs. The hard rules are in `briefs/_hard_rules.md`.

## Ownership

ONLY new files under `BipolarBusemann/Internal/CutGlue/`, plus `.lake/probes/cg01/`. Another worker writes
`Internal/LocalLimit/Exhaust*` and `Infrastructure/Walk/Fluct/Oscillation*`.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. Report:
- files and signatures;
- the approach;
- commands and their outputs;
- axioms;
- ported files with their sources.
