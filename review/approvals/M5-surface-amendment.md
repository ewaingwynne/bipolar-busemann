# Approval packet M5: amendment of the frozen surface

This packet collects every frozen-surface decision held so far. Nothing in it changes a theorem statement's wording; one
item changes a definition the statements use.

## Decision 1: F1, `IsQMostGeodesic` degenerates at interior start vertices (spike D, `review/plans/section34-design.md` §9)

**Frozen definition** (`Frozen/Quadrant/IsQMostGeodesic.lean`): `p` is the leftmost XDP geodesic from `x` to ∞ if every
other XDP geodesic from `x` to ∞ lies in `SideEdgesHalf ζ (range p) right`. That set is the edges of `p` together with
the faces reachable from the right of `p` by dual adjacency, never crossing `p`.

**Paper, Def 3.5 (L1586–1593).** The other geodesic must lie right of `p` *and left of the rightmost directed path from
`x` to ∞*. The frozen docstring calls this second clause "implied". The face-set definition `LeftFacesHalf` was written
for paths that start on the boundary.

**Defect.** When `x` is an interior vertex, the faces around `x` connect the left and the right of `p(0)` without crossing
`p`. Both side closures then contain the same core, and the side condition is almost vacuous. As a result,
`∃! p, IsQMostGeodesic …` asserts that the infinite XDP geodesic from `x` is unique, which fails whenever there is a tie.

- **`lemma_3_6`** (`∀ x : HalfPlane ζ`) is false for weight systems with positive-probability ties at interior
  vertices.
- **`lemma_4_12`, first conjunct and the `H_k` part:** `qGeodY` evaluates the definition at the interior vertices `y_k`,
  so `sliceH` is `none` with positive probability.
- **Unaffected:** boundary and source starts, which cover `lemma_4_7`, the `G_k` part of `lemma_4_12`, and `prop_3_7`.

**Evidence (finite model with the same closures).**
- Interior starts: the two sides overlap in 2977 of 2977 cases. Boundary and source starts: 0 of 28,585.
- Interior ties: the frozen version is non-unique in 376 of 441 cases (maps with ≤ 7 edges) and 3481 of 4177 (≤ 8 edges).
- Minimal example: edges `0→1, 0→1, 0→2, 2→1, 2→1`, start vertex 2.
- The claim that such ties occur with positive probability on the infinite map is argued, not machine-checked. A single
  weight system with a positive-probability tie refutes the `∀ W` statement.

**Options.**
- **(R-a) Recommended.** Restore Def 3.5: add a barrier along the extreme directed path `B` from `x` (the rightmost path
  for `left = true`). Seed only from the faces right of the edges of `p` not in `B`, and close under dual adjacency across
  edges in neither `p` nor `B`.
  - In the finite model the result is unique and equal to the greedy geodesic in every tested case: 441/441 and
    4177/4177 interior, 3742/3742 boundary, 2950/2950 source.
  - It re-freezes `IsQMostGeodesic` and its dependants `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG`, `sliceH`,
    `qSideMap`, and the ABI hashes of `lemma_3_6`, `lemma_4_7`, `lemma_4_12`, `prop_3_7`.
  - No theorem statement's wording changes, and boundary starts behave exactly as before. The new definitions get two
    fresh reviews before re-freezing.
- **(R-b)** Keep the definition, but restrict `lemma_3_6` to source and boundary vertices, and compute `qGeodY` in the
  quadrant map `M̂_{0,∞}`, where the `y_k` are boundary vertices. This is weaker than the paper's Lemma 3.6 for interior
  vertices, and it changes `sliceH`.
- **(R-c)** Delete the `H_k` conjuncts of `lemma_4_12` and restrict `lemma_3_6` as in (R-b). This is the weakest option.

## Decision 2: M-1/M-2, stale docstring locators (`ERRATA.md`)

Seven frozen docstrings and manifest `source.range` fields cite stale or too-narrow line ranges: `prop_1_8_iii`,
`prop_1_8_iv`, `prop_1_8_v`, `stage`, `lemma_2_18`, `lemma_2_19_rightmost`, `prop_2_11_limit`. Statements and ABI hashes
are unaffected.

- **Recommended:** fix them in the same re-freeze as Decision 1.
- **Alternative:** leave them; the graph already uses the correct lines.

## For information (no decision needed): `review/approvals/next-packet-pending.md` items 2–5

- The Def 1.5(1) common sequence is a source gap that the formalization proves.
- The Prop 3.7 premise is used at Prop 1.8(v) and Lemma 4.12.
- The re-routes for [Ber93] (B-comb) and Lemma 3.12 are already settled.
- Two caveats on the Prop 2.11 third statement.
- Also from spike D, F2: `IsBusemann` is vacuous without an admissible sequence. The Def 1.5(1) common-sequence lemma
  supplies one, so the anchors are fine.
