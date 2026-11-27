# Items held for the next author packet

These are collected here so that the author is asked once, at the next phase boundary, rather than item by item
(CLAUDE.md, Approvals). None of them blocks current work.

## Decisions

1. **M-1 and M-2: stale locators in frozen docstrings and in the manifest `source.range`** (ERRATA.md, metadata errata).
   The affected declarations are `prop_1_8_iii`, `prop_1_8_iv`, `prop_1_8_v`, `stage`, `lemma_2_18`,
   `lemma_2_19_rightmost` and `prop_2_11_limit`. Statements and ABI hashes are unaffected. The fix rewrites the
   docstring locators and re-seals the manifest entries. It touches frozen-file bytes, so it needs a ruling.
   - Recommended: approve the re-seal.
   - Alternative: leave the docstrings as they are; the graph already uses the right lines.

## For information (source findings from the M3 graph reviews; no action needed for the formalization)

2. **Def 1.5(1) with K = ℤ** (`thm:1.6#common-sequence`, SOURCE_GAP). Thm 1.6 needs one sequence `{w_j}` that every
   `x_k` reaches. The paper's "verbatim as [BG25]" proof does not supply it: BG25 (1.2) has no such clause, and change
   (4) does not add one. The formalization proves it as part of Thm 1.6.
3. **The premise of Prop 3.7 at Prop 1.8(v) and Lemma 4.12.** Prop 3.7 is stated for the quadrant map M̂ and applied
   inside M̂_{0,∞}. The premise comes from Prop 4.1 together with a distance/geodesic comparison (S4-P8), and the paper
   does not say so. The graph now has the edge.
4. **[Ber93] and Lemma 3.12** (both already settled by AUTO-10). The law statement of Prop 4.1 is formalized by the
   B-comb route, not [Ber93] (whose statement nobody here has read). Lemma 3.12 is formalized by the direct route, not
   the literal BG25 route (which needs P[E_N] > 0 for every N plus a support theorem, S3-P8).
5. **`prop_2_11_limit_properties` (AU-LC, FYI).** The audit found no defect but recorded two caveats about the frozen
   statement, which the author approved in R4. First, the ball conjunct (on `LocalMap`) and the quiver conjuncts (on
   `Vtx ξ`) are tied only by the shared walk ξ; no theorem in the statement says they describe the same map. Second, local
   finiteness of the quiver on `Vtx ξ` is not asserted, although `LocalMap` builds it in for the ball side. A strengthened
   statement is possible but not needed for the paper's uses.

