# Brief LL-Q1 — Prop 2.11, third statement: the provider of `prop_2_11_limit_properties`

## Goal

Prove the frozen anchor `prop_2_11_limit_properties` (`BipolarBusemann/Frozen/Anchors/prop_2_11_limit_properties.lean`)
in its registered provider:
- module `BipolarBusemann.Internal.Anchors.prop_2_11_limit_properties`;
- export `BipolarBusemann.Internal.prop_2_11_limit_properties`, with exactly the anchor's statement.

```lean
theorem prop_2_11_limit_properties (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.IsLocallyPlanar ∧ x.IsInfinite) ∧
      (∀ v : Vtx ξ, (∃ w : Vtx ξ, Nonempty (w ⟶ v)) ∧ (∃ w : Vtx ξ, Nonempty (v ⟶ w))) ∧
      (∀ (v : Vtx ξ) (p : Quiver.Path v v), p.length = 0)
```

Background: the source is `source/paper.txt` L927–L929 and `review/source-audit/S2.md` Q1. Design §2.5 of
`review/plans/local-limit-design.md` flags "no sink, no source" as a risk. The suggested route below is simpler than
that design outline; use it, or a better one.

## Suggested route

1. **The map exists.** Use LL-B3b `ae_ballOfPlane_ne_none` and LL-B5 / LL-B23:
   - `ballOfPlane_eq_some_of_vertexExh`;
   - `ballOfPlane_ball_eq` (each ball of the plane map is the ball `BFun K r ξ` of a finite stage).

   **Locally planar.** A stub ball of a planar finite map is planar. Prove this generically for the frozen `ballCls`
   carrier. If it is false for stub balls in general, find the right argument, for example a ball of a stage seen as a
   submap of a larger stage. Report what is needed.

   **Infinite.** The plane map is locally finite and connected, and has infinitely many edges (all `λ_j`, `j ∈ ℤ`). So
   the balls grow without bound.
2. **No sink, no source.** On `VertexExh` (a.s., `ae_vertexExh`), every vertex `v = [(j, σ)]` of `Vtx ξ` is interior
   (`IntV`) in some stage `stage ξ a k`. In that stage, use the completed marked map `kmapQ`. It is `IsQ`
   (`isQ_kmapQ_runSteps`), with a unique source and a unique sink, both on the outer face. An interior vertex is neither,
   so it has an incoming and an outgoing dart there. Those darts are present, because missing edges lie on the outer
   cycle (`kmap_missing_mem_outer`; check the exact names in K1K3 and K4a). Present edges are `λ_i`'s
   (`present_is_lam`, LL-B1). Transport them to `Vtx ξ` via `Glue` / `endId`, where `endId` gives the stage's vertex ids.
3. **Acyclic.** A closed quiver path `v → … → v` in `Vtx ξ` uses finitely many edges `λ_{j_1..j_m}`. Their `Glue`
   identifications are all realized at one start `a`, by `glue_mono` (they persist for smaller `a`). So the path is a
   directed cycle of present edges in the finite stage `stage ξ a k` for `k` large. That contradicts `kmap_isAcyclic`
   (K1K3). Hence every closed path has length 0.

## Existing material

- LL-B1 `Internal/Infinite/*`: `glue_mono`, `Emb`, `embed_run`, `Loc`, `IntV`, `present_is_lam`, `lamId_inj`.
- LL-B23 `Internal/LocalLimit/Ball*`.
- LL-B3b `Internal/LocalLimit/Exhaust*`: `ae_vertexExh`, `VertexExh`, `ae_ballOfPlane_ne_none`.
- LL-B5 `Internal/LocalLimit/Limit*`: `localMap_ball_compat`.
- K0–K4a `Internal/KMSW/*`: `kmap_isAcyclic`, `kmap_isPlanar`, `isQ_kmapQ_runSteps`, `Good.vt_eq_iff`, `kmap_missing_iff`.
- Frozen: `Frozen/Infinite/{Vtx,Glue,instQuiverVtx,endId,stage}`, `Frozen/Local/{LocalMap_IsLocallyPlanar,LocalMap_IsInfinite,RFMap,ballCls,...}`.

## Placement and validation

- **Files:** new modules `BipolarBusemann/Internal/LocalLimit/Props*.lean`. The provider stub
  `Internal/Anchors/prop_2_11_limit_properties.lean` is the ONLY existing file you may edit; replace its body. Keep each
  file ≤ 1500 lines, with a module header.
- **Imports:** sealed anchors and their provider chains are allowed. Never import a DRAFT_SORRY anchor or another
  provider.
- **Validation:**
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor, with body `Internal.prop_2_11_limit_properties W`, must elaborate;
  - `#print axioms`;
  - grep for forbidden constructs;
  - hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/LocalLimit/Props*.lean`, `Internal/Anchors/prop_2_11_limit_properties.lean`, and
`.lake/probes/llq1/`. Another worker writes `Internal/CutGlue/*`.

## Stop condition and report

Stop when the provider is proved, or after 4 hours. Partial landings in the order 3, 2, 1 are useful.

Report: files, signatures, approach (especially the local planarity of stub balls), commands and their outputs, and
axioms.
