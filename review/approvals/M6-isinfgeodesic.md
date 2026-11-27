# Author packet M6: frozen defect F7 in `IsInfGeodesic` (ruling R6 requested)

## Finding F7 (machine-checked)

The frozen definition `IsInfGeodesic` (`BipolarBusemann/Frozen/Quadrant/IsInfGeodesic.lean`, Definition 3.5's "infinite
XDP geodesic") ends with:

```
∀ a b : ℕ, a ≤ b → ∃ u v : ℕ, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
  X.dist (u : HalfPlane ζ) (v : HalfPlane ζ) = (((b - a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
```

`HalfPlane ζ` is a `def` equal to `ℕ`. The ascription `(u : HalfPlane ζ)` therefore leaves `u : ℕ`, and Lean resolves
the quiver of `X.dist` at `V := ℕ`. The file also does not import the instance `instQuiverHalfPlane`: the freeze tool
computed imports from textual dependencies and missed the instance. Mathlib's instance there is the order category of `ℕ`, with one arrow `u ⟶ v` for
each `u ≤ v`, loops included. It is not the half-plane map's quiver `instQuiverHalfPlane ζ`.

In that quiver:
- the LDP distance is `⊤` or `⊥`;
- the SDP distance is at most 1, or `⊤`.

So the clause "distance = b − a + 1" fails already for `a = 0`, `b = 1`.

Consequences:
- No `p` satisfies `IsInfGeodesic`, and `IsQMostGeodesic` is never satisfied.
- `lemma_3_6` is **false** as frozen, for every nonzero measure.
- **Proof:** `review/evidence/R6-lemma_3_6_false.lean` (`not_isInfGeodesic`, `lemma_3_6_false`; axioms `propext`,
  `Classical.choice`, `Quot.sound`). It was found by the G4 worker and reproduced by the orchestrator.
- **Scope.** A metaprogram scan of every frozen constant lists the quiver instance at each `dist` / `fin?` /
  `Quiver.Path` / `Reachable` / `Admissible` / `IsBusemann` occurrence (`review/evidence/R6-QuiverScan.lean.txt`). Every
  occurrence is at `HalfPlane ζ`, `Vtx ξ`, `MapVertex` or a generic `V`, except the three in `IsInfGeodesic`. Nothing
  else is affected.
- **Dependants.** The same twelve manifest entries as R5 depend on it:
  - definitions `IsQMostGeodesic`, `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG`, `sliceH`, `qSideMap`;
  - draft anchors `lemma_3_6`, `prop_3_7`, `lemma_4_7`, `lemma_4_12`.
  - No sealed theorem is affected.

## Proposed ruling R6 (recommended)

Make two changes to `IsInfGeodesic.lean`:
- add `public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane`;
- change `X.dist (u : HalfPlane ζ) (v : HalfPlane ζ)` to `XDPKind.dist (V := HalfPlane ζ) X u v`.

Probe `.lake/probes/r6/Cand.lean` tests both versions:
- with the import, the new text elaborates to `@XDPKind.dist X (HalfPlane ζ) (instQuiverHalfPlane ζ) u v`;
- the old text still elaborates at `ℕ`, even with the import. That is the distance in
the quiver of the half-plane map, which is the meaning the docstring and Definition 3.5 already state.

Apply it as a versioned re-freeze, exactly like R5:
- `def.IsInfGeodesic` becomes `.v2`;
- the eight dependant definitions and four draft anchors become `.v3`, with the same bytes and recomputed closure
  hashes;
- no theorem statement text changes;
- the graph is re-anchored (AUTO).

After the re-freeze, the G4 worker's internal `IsInfGeodesicHP` (`Internal/Quadrant/InfGeodGlue.lean`) is literally the
repaired definition. Lemma 3.6 then proceeds on the existing design.

## Process change (orchestrator, AUTO)

The M1 audits and the two R5 reviews read the text, which looks right; the defect is only visible after elaboration. The
quiver-instance scan will be added to `tools/check.sh` as a gate step. It fails if any frozen constant resolves a distance
or path predicate at `V = ℕ` (or any other unexpected carrier).
