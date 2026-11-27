# Spike E (design only): Lemmas 2.13, 2.15 and 2.19 — infinite-map boundaries, rightmost merging, finite geodesic cut-and-glue

You are a design worker. You write no Lean that lands in `BipolarBusemann/`. Probes in `.lake/probes/se/` are allowed and
must be deleted afterwards. Your output is one design document,
`review/plans/maps-side-design.md`, in the style of `review/plans/thm25-design.md` and
`review/plans/local-limit-design.md`. Read both of those first for format and depth.

## Targets (frozen anchors, DRAFT_SORRY; read their statements)

- **`lemma_2_13_boundaries`, `lemma_2_13_submap`.** These cover the boundaries of `M_{n,∞}` and its identification as a
  submap of `M_{−∞,∞}`, including the positional identification of the missing lower-left edges with `β_n^L` (AUTO-14,
  S2-P2).
- **`lemma_2_15_right`, `lemma_2_15_left`.** Rightmost and leftmost geodesics from `λ_n` and their merging. The leftmost
  case uses Lemma 2.14 (mirror). Lemma 2.14 itself is planned in local-limit-design §3; treat it as available.
- **`lemma_2_19_leftmost`, `lemma_2_19_rightmost`.** For the Boltzmann map `M ∈ M_{ℓ,r}` (law `lawMLR`, Def 2.17), cut
  along the leftmost (or rightmost) XDP geodesic `P` from source to sink. The parts `M^L` and `M^R` are conditionally
  independent given `|P|`. This needs the cut map `Φ` and the glue map, and the factorization of the weight. AUTO-12 adds
  the premise `C_{ℓ,r} > 0`. The rightmost case follows by mirror (`Internal/Mirror/*`, committed).

## Sources

- `source/paper.txt`:
  - §1.2 (Defs 1.2, 1.4, 1.5, L80–L380);
  - §2.2–2.3 (Def 2.9 through Lemma 2.19, L842–L1368);
  - check formulas against the PDF.
- Source audit `review/source-audit/S2.md`: P1–P12, Q1–Q6.
- [BG25 v2] (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`): the triangulation versions, for patterns.
- DLQG1, as a pattern only and read-only. Its `GeneralEndpointGeodesic`, `DirectedPath/*`, `CutGlue`/`Split` files show how
  DLQG1 did cut-and-glue for triangulations. Measure their closure with `python3 -I tools/closure/clos.py` before
  proposing any import. The allowed set is `Infrastructure/DLQG1Imports.lean`.
- `DEPGRAPH.md` nodes `lem:2.13*`, `lem:2.15*`, `lem:2.19*`, `def:2.16*`, `def:2.17*`, `eq:2.17`–`eq:2.21`,
  `claim:2.13#dual-properties`. These give the reviewed proof topology: every step you must cover.

## Proved material to build on (read signatures)

- KMSW library `Internal/KMSW/*`: `Thm25*`, `Cor26*`, `Lemma218*`, `Q*`, `Peel*`.
- Face-shape lemma `Internal/Maps/FaceShape*`.
- Mirror `Internal/Mirror/*`.
- Infinite stages `Internal/Infinite/*`: `glue_mono`, `Emb`, `Loc`, `selTime_mono`/`selTime_embed`,
  `leftOutPlane_eq_of_interior`.
- Quadrant map `Internal/Quadrant/*`.
- Local-limit pieces `Internal/LocalLimit/*`.

The frozen carriers are in `Frozen/{Maps,Geodesic,Infinite,Local}/*`: `MAll`, `MLR`, `MapWM`, `IsLeftmostGeodesic`,
`IsRightmostGeodesic`, `leftPart?`, `rightPart?`, `geodLen?`, `XDPKind.dist`, `Weights.lawMLR`, `Weights.massMLR`,
`betaL`, `betaR`, `HalfPlane`, `Vtx`, `stage`, and others.

## What the design must contain

1. **Per anchor, the proof as precise steps.** Use Lean-like statements of every intermediate lemma, named after the
   graph nodes. Give each step's inputs, whether proved, planned elsewhere, or new.
2. **For Lemma 2.19, the full cut-and-glue construction on the frozen carriers.**
   - What `M^L` and `M^R` are as objects, read off from the frozen `leftPart?`/`rightPart?` definitions.
   - The inverse glue map, and why `Φ` is a bijection onto the right product set (Lemma 2.19's `Φ`, (2.19)–(2.21)).
   - The weight factorization `weight M = weight M^L · weight M^R` (faces split; the geodesic's own faces).
   - How conditional independence follows on a countable space.

   Check every claim numerically with `tools/ref/geodesic.py` (read it first; extend it in a probe copy). Report the
   checks with counts.
3. **For Lemma 2.13 and Lemma 2.15**, how they follow from the LL-B1 embedding, the eventual-limit machinery and Remark
   2.10. Name the a.s. events (oscillation) they need and where those come from.
4. **A packet table.** Use Sonnet-sized packets of 600–1500 Lean lines each, with dependencies and size estimates. Mark
   Fable candidates.
5. **Risks, ranked, and open questions for the orchestrator.** Name anything that might need an author ruling. For any
   such item, say exactly what the frozen statement says and why it might not be provable as frozen.

## Rules

- Read-only except `review/plans/maps-side-design.md` and your probes.
- Do not edit frozen files, the graph, `STATUS.md`, `ERRATA.md` or `PLAN.md`. No subagents. No background processes.
- Other workers are writing Lean under `Internal/LocalLimit/{Ball,Exhaust}*`; do not touch them.

## Final message

A summary: the packet table, the top risks, the numeric checks with their outcomes, and any statement you believe is not
provable as frozen (with the reason).
