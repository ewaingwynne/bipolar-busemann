# Brief K1K3 — the map of a KMSW state (QMap, kmap, local gluing) and planarity/acyclicity of every stage

Goal: packets K1 and K3 of `review/plans/thm25-design.md` (read §§1–5 and the packet table; K2, the face-shape lemma, is a
separate packet). Build on K0 (`BipolarBusemann/Internal/KMSW/*`: `KState.Inv`, `inv_runSteps`, `wf_runSteps`, `wf_stage`,
no-default lemmas, `lemma_2_7_lengths`, …) and the FROZEN definitions (`BipolarBusemann/Frozen/KMSW/*`: `KState`, `step`,
`runSteps`, `outerCycle`, `faceCycle`, `phi?`, `faceTypes`, `KIso`, `KReps`; `Frozen/Maps/*`: `DIso`, `IsBipolar`, `Mnlr`,
`Rep`; `Frozen/Infinite/*`: `KSub`, `KSubDM`; DLQG1 `DirectedMapWithMissing`, `CombinatorialMap`,
`PlanarMap.CombinatorialMapEulerBound.eulerChar_le_two_of_isConnected`).
1. **K1** the abstract marked map of a state: `QMap` (or reuse the design's name), `QIso`, vertices as rotation orbits,
   `kmap s : DirectedMapWithMissing (Fin (2 * s.E.length))` for every reachable `s` together with a `KIso s (kmap s)` — i.e.
   prove `∀ w, ∃ M, Nonempty (KIso (runSteps w) M)` constructively (this discharges the existence half of `KReps` for stage
   states), and the local gluing description `kmap (s.step t) ≅ glue (kmap s) t` as the design states it.
2. **K3** planarity and acyclicity of every stage map (invariant I11 of `review/audits/AU-M1-defs.md`): the map of
   `runSteps w` is connected with Euler characteristic 2 (via the DLQG1 upper bound and the design's lower bound), and its
   orientation (present edges) is acyclic; also the external face is the outer cycle (`outerCycle`) and missing edges lie on
   it. Name the main theorems e.g. `exists_kiso_runSteps`, `kmap_isPlanar`, `kmap_isAcyclic`, `kmap_outer`.
Test statements first on random walks (`#eval` probe in `.lake/probes/k1/`), cross-check with `tools/ref/kmsw.py` where useful.
Placement: new modules under `BipolarBusemann/Internal/KMSW/` (do not edit K0 files except small additive lemmas in NEW files),
≤ 1500 lines each. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`. Validation: `lake build` per module; `#print axioms`
(probe, deleted); grep. Hard rules `briefs/_hard_rules.md`. Ownership: ONLY new files in `BipolarBusemann/Internal/KMSW/` and
`.lake/probes/k1/`. Another worker writes `graph/packets/`.
Stop condition: K1 and K3 proved, or 4 hours (partial landings with exact status are useful). Report: files, signatures,
approach, commands + outputs, axioms, deviations from the design.
