# AU-IN7: audit of `BipolarBusemann.lemma_2_15_right` (Lemma 2.15, rightmost directed paths merge)

Auditor: fresh Sonnet (same as AU-IN2). Manifest entry `thm.lemma_2_15_right.v1`, state SEALED. Source `paper.txt:L1114-1118` and the proof L1120-1140; checked against `source/busemann.pdf` p.20 (page image read) and the definitions of rightmost directed paths (L316-333).

## Pin
- `leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_15_right BipolarBusemann.lemma_2_15_right` gives `235c44386a95f1301f596de12c1160cb95f50009ebbd531b02a94f2172c108f0`, equal to the manifest value. `check_frozen_anchors.py` gives `FROZEN-ANCHOR GUARD OK`.
- `git log` for the file: 8d25a12 (freeze), 7bdc875 (seal). Seal commit = 7bdc875.

## Reconstruction
PDF Lemma 2.15: a.s., for every vertex x of M_{-inf,inf}, P_x^R is the rightmost directed path from x to infinity; for all vertices x, y, P_x^R and P_y^R merge: there are s, t in Z>=0 depending on x, y with P_x^R(s+n) = P_y^R(t+n) for all n in Z>=0. Same for leftmost (separate draft anchor lemma_2_15_left, out of scope). Proof: every vertex is some lambda_i^+ (no sink, no source); by Lemma 2.13 the non-missing edges of the boundary of M_{i,inf} are {lambda_i} u P_x^R; for i<j the two edge sets differ by finitely many edges, so the paths merge.

## Definition read-through
- `rightOutPlane ξ j σ = planeLim KState.rightOut ξ j σ`: time of the rightmost outgoing edge at the vertex class [(j,σ)] (sigma = true: head lambda_j^+, false: tail lambda_j^-, consistent with betaR starting at `(n,true)` = lambda_n^+ and betaL at `(n,false)`), as the double limit a -> -inf, k -> inf, with `none` if the limit does not exist (never occurs on the a.s. event: the anchor proves `isSome`).
- `KState.rightOut s v = some (d/2)` iff exactly one outgoing dart satisfies `isRightOut` (the dart whose right neighbour is not outgoing, or is itself). This mirrors the paper's leftmost rule (the edge immediately to its left is directed toward v) for the right side; bound to AU-M1-defs.
- `rightPathPlane ξ 0 p = rightOutPlane ξ p.1 p.2`; `rightPathPlane ξ (n+1) p = (rightOutPlane ξ p.1 p.2).bind (fun t => rightPathPlane ξ n (t,true))`: the (n+1)-st edge of the rightmost path from [p]; the head of lambda_t is the vertex (t,true). 0-based enumeration, the repair suggested by S2-P8 ("enumerate from 0"). The merge condition is invariant under the 0/1-based shift because s, t are existentially quantified over N, so the anchor is exactly the paper's statement.

## Five-bin table
| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (structure, fields omega, eta, eta_pos, nonDiag, sum_left, sum_right, moment) | STANDING | standing assumptions (1.3)-(1.5), `paper.txt:L185-229`; AU-M1-defs |

Counts: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0. Remaining variables (xi, p, q, n, s, t) are bound in the conclusion. No hypotheses, no Prop alias.

## Per-conjunct source map
- (1) `forall n, (rightPathPlane xi n p).isSome` and (2) the same for q: "denote by P_x^R the rightmost directed path from x to infinity", i.e. the path exists and is infinite (every vertex has an outgoing edge at every step: no sink, Prop 2.11). The paper presupposes this; stating it is a faithful (not stronger) reading, and it makes the `none` fallback of `planeLim` unusable.
- (3) `exists s t : N, forall n : N, P(s+n) p = P(t+n) q`: "there are some s, t in Z>=0 depending on x and y such that P_x^R(s+n) = P_y^R(t+n) for all n in Z>=0". Same quantifier order: s, t depend on (p, q), chosen after them, and uniform in n. Equality of `Option ℤ` times is equality of edges (edges are identified with lambda_t times); "merge" is eventual coincidence, which is the paper's notion verbatim.
- Quantification: `forall p q : Z x Bool` inside a single `ae xi`. Each vertex of M_{-inf,inf} is some class [(j,sigma)] (every vertex is an endpoint of an edge lambda_j; the proof uses lambda_i^+ = x, covered by sigma = true), so this is "for every vertex x, y" in the a.s. statement ("The following almost surely holds ... for every vertex ... for all vertices"). Several representatives of one vertex are all covered, which is harmless (stronger-looking, equal in content).
- Index shift: Lean n >= 0 is the (n+1)-st edge; paper P(k) starts at 1 for beta (L961) and is unspecified for P_x^R (S2-P8). The merge statement is shift-invariant, so no loss.
- Only the right case is stated; the left case is lemma_2_15_left (separate anchor).

## Inhabitation
`Exhaust.instIsProbabilityMeasureLawZ W` for all W; `exampleWeights` exists. Transient probe: `example (W) : <anchor type> := lemma_2_15_right W` compiles; `lemma_2_15_right ConnectorExample.exampleWeights` elaborates. Probe deleted.

## Seal
- `git diff 8d25a12 7bdc875 -- .../lemma_2_15_right.lean`: only `by sorry` to `by exact BipolarBusemann.Internal.lemma_2_15_right W`.
- `lake build` of the two anchor modules: successful. `leanprobe.py axioms`: `["propext","Classical.choice","Quot.sound"]`. `leanprobe.py externals`: PROVED, externals [], closure_size 59595.

## Provider sanity
- `Internal/Anchors/lemma_2_15_right.lean`: statement verbatim; proof uses `ae_vertexExh`, `ae_oscZ`, `rightPathPlane_isSome`, `rightPathPlane_reduce` (reduce to heads (t0,true)), `rightPathPlane_merge_true`. No added hypothesis.
- RightOut, MergeUR, MergeSeq, Merge (plus the Boundary files above): no `sorry`/`admit`/`native_decide`/`set_option`/`axiom`/`unsafe`; no draft-anchor import (externals empty, no sorryAx in closure); no DLQG1 import.
- Merge route deviates from the paper's proof (finite symmetric difference of time sets of the two paths, via sealed boundary chains) but proves exactly the stated conclusion. Sealed Lemma 2.13 chains used: allowed.

## Verdict
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0
INHABITATION: OK
SEAL: OK (proof-body-only change from 8d25a12)
AXIOMS: propext, Classical.choice, Quot.sound
STATUS: PROVED

## Findings
1. Note: conjuncts (1)-(2) (path exists forever) are presupposed by the paper; including them is a faithful strengthening of form only, and it is necessary for the Option-valued encoding to be meaningful.
2. Note: 0-based indexing vs the paper's undefined enumeration (S2-P8); equivalent for the merge statement.
3. Note: the left case remains a separate draft anchor (`lemma_2_15_left`), not audited here.
