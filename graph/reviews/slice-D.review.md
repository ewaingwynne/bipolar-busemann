# Slice D topology review

REVIEWER: reviewer-D/sonnet
SCOPE: slice D (paper.txt L2031-L2540 = Sections 4.1-4.3 incl. the proofs of Thm 1.6 and Thm 1.7(i)-(iv); [BG25 v2] bg25-v2.txt L2739-L3131). Records reviewed: the 81 nodes of DEPGRAPH.md and the 85 items of DEPGRAPH_COVERAGE.md whose EXTRACTOR is `extractor-D/sonnet` (counts agree with the brief). Slices A-C and E records, and the orchestrator `cov:` items, were read only as context (including the AUTO-16 changes: lem:4.2#edge-level, thm:1.6#finite-distances, lem:4.7#slices-defined, which are reviewed like any other record below).
SPANS RE-READ: paper.txt L2025-L2545 in full; bg25-v2.txt L2735-L3135 in full; graph/EXTRACTION_SPEC.md; graph/REVIEWER_BRIEF.md; review/source-audit/S4.md (findings P1-P10, Q1, step table of section 3); ERRATA.md AUTO-16 and the C review for format; paper.txt L345-L372 (Definition 1.5) and BG25 L314-L327 (Theorem 1.4 statement, (1.2)); graph/anchor-table.md rows of the 8 slice-D anchors; DEPGRAPH.md records of context nodes referenced by D edges (eq:3.1#Tk-finite, eq:2.10, ext:rw-oscillation, lem:2.13.submap, lem:2.13#no-crossing, def:2.9#identification, def:2.11#edge-enumeration, def:betaL/betaR, def:xk, def:CutVertex, def:firstBead, def:IsBead, lem:3.14, def:IsBusemann, def:BusemannExists, thm:1.6). No Lean file, proof body, STATUS.md, plans or tools/ref was read.
MECHANICAL CHECKS (script over the merged files): the 8 anchor nodes (def:betaV, def:hatMap, def:hatMap_prime, prop:4.1, def:tauK, def:thetaX, def:sliceG, lem:4.7) have FROZEN_FILE/DECL/ANCHOR_ID/ABI and CONTRACT_ID/VERSION equal to graph/anchor-table.md; no non-anchor D node has a FROZEN_* value; DEPS/ROUTES and EDGE targets agree one-to-one in all 81 nodes; no dangling target; no EDGE has a pipe character beyond the two separators; every D node has a consumer; all 69 slice-D items of graph/inventory.json are present in the coverage file (plus 16 added items), every D node occurs in at least one D item, every NODE named by a D item exists. Line locators were checked by printing the cited lines. The proposed fixes add edges only toward nodes that cannot reach their consumers (no cycle). In fix blocks an `EDGE:` line replaces the existing EDGE line to the same target; `DEPS:` lines give the full new list.
TALLY: nodes 56 PASS / 25 FAIL (81); coverage items 81 PASS / 4 FAIL (85); 26 node fixes (F1-F26, F22 a new node) and 4 coverage fixes (C1-C4).

Rulings and notes (no fix required):
(a) Replacement-sentence edges. As in the C review (note a), direct edges from an assembly node to the targets of a paper replacement sentence (thm:1.6#proof -> bg25:lem5.2, bg25:lem5.3, prop:4.1, prop:3.3; lem:4.4 -> lem:3.6; lem:4.7 -> lem:4.5; thm:1.7.i/ii#proof -> lem:4.7, thm:1.6) are accepted as use-site edges although the child steps already reach those targets; the locator is the sentence that invokes the replacement. For prop:4.1 and prop:3.3 the locator is the roadmap sentence L2299-L2301 ("two main ingredients"); I accept it for the same reason.
(b) The four changes to Thm 1.6 (S4 section 3). Change (1) is modelled at bg25:lem5.2 (hypotheses), bg25:lem5.2#law-hat and #reachable-hat; change (2) at bg25:lem5.2#stopping-time (Lemma 4.3), #law-hat (Prop 4.1), #paths-k-ge-1 and #paths-k-le-neg1 (Lemma 2.13, with the v1 numbering typo E-cand-1) and def:tauK; change (3) at bg25:lem5.3#cut-vertices-on-common-path (Prop 3.3), #cut-in-all-l (4.1) and #common-right-boundary (4.2); change (4) at thm:1.6#property. All BG25 substantive steps of Lemma 5.2, Lemma 5.3 and the proof of Thm 1.4 are nodes. What is NOT modelled is the one place where the paper's Definition 1.5 is stronger than BG25's (1.2): clause (1), the existence of a single admissible sequence {w_j} reached from every x_k (BG25 Theorem 1.4 has no such clause; change (4) mentions none). That is F20-F22.
(c) AUTO-16 nodes. lem:4.2#edge-level: PROOF_SOURCE L2169-L2171 (the paper's sentence "Lemma 4.2 below will show that this definition is equivalent") is the right place, and the content matches S4-P1(i); only a DEP is missing (F8). thm:1.6#finite-distances: PROOF_SOURCE BG25 L2871-L2873 (the definition (5.4) where XDP(x_k,z) is used) is acceptable; its EDGE locators at the change-(4) line L2323 are acceptable because that is where (1.12) with finiteness replaces (1.2). lem:4.7#slices-defined: PROOF_SOURCE L2465 ("Such numbers exist by Lemma 4.4") is exactly the prose that invokes the bridge; PASS.
(d) Typos read as corrected: [BG25, Lemma 3.8] (L2317) = v2 Lemma 3.10 = Lemma 2.13; theta_k pair depends on (k,k') (S4-P9(i)); the BG25 text "reached from x_k or x_k'" in the proof of Thm 1.4 is read as "from both" (as in the BG25 statement (1.2)); not counted.
(e) Remark L2254-L2260 (R downward skip-free) and the strong-Markov remark L2098-L2102 are modelled (lem:4.3#finite, lem:4.3#stopping-time).
(f) Statement fields: all 8 anchors and all lemma-level nodes were reconstructed from the raw statements; no premise is added, dropped or reordered. SOURCE_HYPOTHESES of step nodes name proof inputs, which is acceptable for steps. For prop:4.1 the `mu` with IsQuadrantLaw in the hypotheses is the frozen form of 'the law of the quadrant map' (read as scope). lem:4.4/4.5/4.8 carry 'XDP in {LDP, SDP}' and q from the section convention (L2338-L2341); fine.

## 1. Node verdicts

FAIL def:betaV: STATEMENT_SOURCE and the def:2.9 EDGE cite L2096-L2108; (4.1) and its lead-in sentence are L2104-L2108 (L2096-L2103 is the Lemma 4.2/4.3 roadmap) (Fix F1)
PASS def:4.1#beta-in-Mn
FAIL def:4.1#simple-boundary: SOURCE_CONCLUSION includes the claim that beta_n and beta_n^R are not disjoint and the boundary of M-hat is not simple; that sentence is L2165-L2168, outside the cited L2144-L2147, and belongs to the flags/boundaries node (Fix F2)
FAIL def:4.1#flags-and-boundaries: SOURCE_CONCLUSION omits the sentence at L2165-L2168 (the boundary beta_n u lambda_n u beta_n^R of M-hat is not simple), which lies inside its own span; it is stated nowhere else (Fix F3)
PASS def:hatMap
PASS def:hatMap_prime
PASS prop:4.1
PASS lem:4.2#vertex-is-tail
FAIL lem:4.2#left-boundary-segment: STATEMENT_SOURCE, PROOF_SOURCE and two EDGE locators stop at L2208; the last two claims of the node (non-missing edges, choice of k puts the tail on beta_n) are L2209-L2212, and the uniqueness-of-leftmost sentence is L2204-L2205 not L2201-L2203 (Fix F4)
FAIL lem:4.2#meets-beta: locators L2208-L2219 start in the previous node and end before the asserted conclusion "In any case ... intersects beta_n at some point y" (L2221-L2222) (Fix F5)
FAIL lem:4.2#concatenate: locators L2216-L2222 cover the meets-beta text; the concatenation sentence is L2222-L2226 and the three EDGE locators must point into it (Fix F6)
PASS lem:4.2#second-claim
FAIL lem:4.2: the three EDGE locators to left-boundary-segment, meets-beta, concatenate repeat the wrong child spans (Fix F7)
FAIL lem:4.2#edge-level: DEPS lack def:hatMap_prime although the conclusion is about edges of M-hat-prime off beta_n and unreachability is applied to its vertices (Fix F8)
PASS lem:4.2#bg25-equivalence
PASS def:tauK
PASS eq:4.2#tau-exists
FAIL lem:4.3#finite: the finiteness of eta_k = inf{n: R(n) = -k} is attributed to eq:3.1#Tk-finite, which is the statement for the ladder epochs of L only; the R half needs inf R = -infinity (eq:2.10, oscillation) which is not a DEP (Fix F10)
FAIL lem:4.3#left-not-yet: uses that x_{-k-1} is a vertex of beta_0^L west of x_{-k} (L2272-L2273), i.e. the enumeration def:xk, which is not a DEP (Fix F11)
FAIL lem:4.3#left-case-2b: the SOURCE_GAP (S4-P2) is about which new lower-left vertex is x_{-k-1} under the definition of x_k, but def:xk is not a DEP (Fix F12)
PASS lem:4.3#left-induction
FAIL lem:4.3#right-sink: hypothesis x_{k+1} = beta_0^R(k)^+ (L2284-L2285) is the enumeration def:xk, not a DEP (Fix F13)
PASS lem:4.3#right-case-1b
PASS lem:4.3#right-induction
FAIL lem:4.3: STATEMENT_SOURCE and three EDGE locators end at L2250; the claim lambda_{tau_k} = beta_0^R(k) is L2251 (Fix F9)
PASS lem:4.3#stopping-time
PASS bg25:lem5.2#stopping-time
PASS bg25:lem5.2#law-Mtau
PASS bg25:lem5.2#law-hat
PASS bg25:lem5.2#paths-k-ge-1
FAIL bg25:lem5.2#paths-k-le-neg1: EDGE to def:2.3#case-2b is wrong: "every non-missing edge is first added as an active edge" (BG25 L2797-L2800) and "every non-missing edge not in M_{tau_k,inf} was added before tau_k" (L2806-L2807) are the enumeration E(M_{0,j}) = {lambda_i}, def:2.11#edge-enumeration, not Case (2)(b) (Fix F14)
FAIL bg25:lem5.2#reachable-hat: locators stop at L2815; the conclusion "any such directed path is in fact contained in M-hat" is L2816-L2817 (Fix F15)
FAIL bg25:lem5.2: PROOF_SOURCE and the reachable-hat EDGE end at L2815 (proof ends L2817) (Fix F16)
PASS bg25:lem5.3#common-right-boundary
PASS bg25:lem5.3#cut-vertices-on-common-path
FAIL bg25:lem5.3#cut-in-all-l: (i) STATEMENT/PROOF locators L2846-L2850 stop before the conclusion "is also a cut vertex of M-hat_{tau_l}" (L2852-L2853); (ii) premise discharge: v_m is on the right boundary of M-hat_{tau_l} only by bg25:lem5.3#common-right-boundary, and "cut vertex" is def:CutVertex (on both boundaries); neither is a direct DEP (Fix F17)
FAIL bg25:lem5.3#finite-complement: locators L2850-L2858 start inside the previous node and stop before "It follows that only finitely many vertices of M_{0,inf} ... avoiding v_m" (L2860-L2861); the node spans L2853-L2861 (Fix F18)
FAIL bg25:lem5.3: EDGE locators for cut-in-all-l and finite-complement repeat the wrong child spans (Fix F19)
PASS thm:1.6#choose-z
PASS thm:1.6#finite-distances
PASS thm:1.6#define-X
PASS thm:1.6#property
FAIL thm:1.6#uniqueness: Definition 1.5(2) uniqueness is over sequences satisfying clause (1); uniqueness of U needs at least one admissible sequence, which no node provides (see new node thm:1.6#common-sequence) (Fix F20)
FAIL thm:1.6#all-K: the conclusion "exists in the sense of Definition 1.5" includes clause (1): one sequence {w_j} of distinct vertices such that every x_k, k in Z, reaches w_j for all large j. BG25 (1.2) has no such clause and change (4) mentions none, so no node supplies it (new node thm:1.6#common-sequence, SOURCE_GAP) (Fix F21)
PASS thm:1.6#proof
PASS lem:4.4#unique-in-hat
PASS lem:4.4#unique-in-M0inf
PASS lem:4.4#visit-cut-vertices
PASS lem:4.4#suffix-property
PASS lem:4.4#coalescence
PASS lem:4.4
PASS eq:4.4#smallest-numbers
PASS def:thetaX
PASS def:4.5#maps
PASS lem:4.5#past-future-independence
PASS lem:4.5#pair-independence
PASS lem:4.5#triple-independence
PASS lem:4.5#four-tuple
FAIL lem:4.5#case-k-ge-0: the conclusion is about M-ring^{R,q}_{x_k} and M-ring^{L,q}_{x_k}, but def:4.5#maps is not a DEP (Fix F23)
FAIL lem:4.5#case-k-le-0: same as case-k-ge-0: def:4.5#maps not a DEP (Fix F24)
PASS lem:4.5
PASS def:sliceG
PASS lem:4.7#slices-defined
PASS lem:4.7#determined-by-sides
PASS lem:4.7#independence
PASS lem:4.7#stationarity
PASS lem:4.7
PASS lem:4.8#common-vertex
PASS lem:4.8#additivity
PASS lem:4.8#difference
PASS lem:4.8
PASS thm:1.7#increment-function-of-slice
PASS thm:1.7.i#proof
PASS thm:1.7.ii#proof
PASS thm:1.7.iii#edge
PASS thm:1.7.iii#proof
PASS thm:1.7.iv#weights-witness
PASS thm:1.7.iv#bead-positive
FAIL thm:1.7.iv#X1-single-edge: (i) "all directed paths from x_0 lie in M-hat" is an edge-level statement (S4-P1(i)); only lem:4.2#edge-level supplies it, not lem:4.2 (the note itself says so); (ii) the value X(1) = -1 is read off the Busemann property (def:IsBusemann) and distances (def:XDPKind.dist), as in thm:1.7.iii#proof; (iii) "D is the single edge so x_0 has only the step to x_1" uses the bead and cut-vertex structure (def:firstBead, def:CutVertex) (Fix F25)
FAIL thm:1.7.iv#X1-bead-values: same three omissions as X1-single-edge; in addition "all sufficiently long paths from x_1 follow the right boundary of d_i for b_i - 1 steps" is the cut-vertex property of the first bead (the note admits it is not restated), with def:IsBead for d_i (Fix F26)
PASS thm:1.7.iv#proof

## 2. Coverage verdicts

PASS inv:heading:L2031
PASS inv:heading:L2082
PASS inv:eq:4.1
PASS inv:cite:L2108:BG25
PASS inv:figure:6
PASS inv:cite:L2152:BG25
PASS inv:cite:L2169:BG25
PASS inv:proposition:4.1
PASS inv:cite:L2179:BG25
PASS inv:figure:7
PASS inv:lemma:4.2
PASS inv:proof:L2191
PASS inv:eq:4.2
PASS inv:lemma:4.3
PASS inv:eq:4.3
PASS inv:proof:L2264
PASS inv:heading:L2298
FAIL inv:proof:L2303: proof-of-Thm-1.6 region must also list the new node thm:1.6#common-sequence (Definition 1.5(1)) (Fix C1)
PASS inv:cite:L2303:BG25
PASS inv:cite:L2307:BG25
PASS inv:cite:L2316:BG25
PASS inv:cite:L2317:BG25
PASS inv:cite:L2318:BG25
PASS inv:cite:L2320:BG25
PASS inv:cite:L2321:BG25
PASS inv:cite:L2323:BG25
PASS inv:heading:L2325
PASS inv:cite:L2326:BG25
PASS inv:cite:L2327:BG25
PASS inv:cite:L2334:BG25
PASS inv:lemma:4.4
PASS inv:cite:L2342:BG25
PASS inv:proof:L2350
PASS inv:cite:L2350:BG25
PASS inv:cite:L2353:BG25
PASS inv:cite:L2355:BG25
PASS inv:cite:L2357:BG25
PASS inv:cite:L2360:BG25
PASS inv:figure:8
PASS inv:lemma:4.5
PASS inv:cite:L2409:BG25
PASS inv:proof:L2441
PASS inv:cite:L2441:BG25
PASS inv:cite:L2445:BG25
PASS inv:cite:L2447:BG25
PASS inv:cite:L2450:BG25
PASS inv:cite:L2454:BG25
PASS inv:cite:L2456:BG25
PASS inv:eq:4.4
PASS inv:figure:9
PASS inv:definition:4.6
PASS inv:cite:L2493:BG25
PASS inv:lemma:4.7
PASS inv:cite:L2495:BG25
PASS inv:proof:L2498
PASS inv:cite:L2498:BG25
PASS inv:lemma:4.8
PASS inv:cite:L2501:BG25
PASS inv:eq:4.5
PASS inv:proof:L2506
PASS inv:cite:L2506:BG25
PASS inv:cite:L2507:BG25
PASS inv:proof:L2509
PASS inv:cite:L2509:BG25
PASS inv:cite:L2512:BG25
FAIL inv:cite:L2514:BG25: change (2) (Thm 1.4 -> Thm 1.6) is also used by thm:1.7.ii#proof (EDGE to thm:1.6 cites L2513-L2516), which is not listed (Fix C3)
FAIL inv:cite:L2515:BG25: same as L2514: thm:1.7.ii#proof omitted (Fix C4)
PASS inv:cite:L2517:BG25
PASS inv:proof:L2520
PASS inv:L2039:coupling-setup
PASS inv:L2073:remark-4.0
FAIL inv:L2084:section-roadmap: disposition EXCLUDED, but lem:4.3#stopping-time cites L2098-L2102 of this span as its STATEMENT_SOURCE and PROOF_SOURCE (the reason text itself says the remark is used there) (Fix C2)
PASS inv:L2096:beta-definition
PASS inv:L2135:beta-in-Mn
PASS inv:L2144:simple-path
PASS inv:L2148:hat-maps-definition
PASS inv:L2154:flags-and-boundaries
PASS inv:L2243:tau-exists
PASS inv:L2254:lemma-4.3-remark
PASS inv:L2336:q-convention
PASS inv:L2346:q-geodesics-in-place
PASS inv:L2370:lemma-4.5-intro
PASS inv:L2414:ring-maps-notation
PASS inv:L2457:theta-definition
PASS inv:L2491:slices-notation

## 3. Fixes

### F1 def:betaV
```
STATEMENT_SOURCE: source/paper.txt#eq-4.1@L2104-L2108
EDGE: def:2.9 | source/paper.txt#eq-4.1@L2104-L2108 | M_{-inf,inf} is the ambient map
```

### F2 def:4.1#simple-boundary
```
SOURCE_CONCLUSION: the directed edges of beta_n^L (reversed) and beta_n form an infinite directed simple path on the sphere, so that left and right of it make sense
```

### F3 def:4.1#flags-and-boundaries
```
SOURCE_CONCLUSION: M-hat_{n,inf} has no missing edges because all missing edges of M_{n,inf} lie on beta_n^L; those remain missing edges in M-hat'_{n,inf}; beta_n^L and beta_n are the left and right boundary of M-hat'_{n,inf} (sharing its left boundary with M_{n,inf}); beta_n and {lambda_n} u beta_n^R are the left and right boundary of M-hat_{n,inf} (sharing its right boundary with M_{n,inf}); the boundary beta_n u {lambda_n} u beta_n^R of M-hat_{n,inf} is not a simple path, because beta_n and beta_n^R are not disjoint almost surely (L2165-L2168)
```

### F4 lem:4.2#left-boundary-segment
```
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2212
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2212
EDGE: lem:2.15.left | source/paper.txt#lem-4.2-proof@L2204-L2205 | uniqueness of leftmost directed path
EDGE: lem:2.13.submap | source/paper.txt#lem-4.2-proof@L2209-L2211 | M_{m,inf} submap of M_{n,inf}, missing edges of M_{n,inf} lie on beta_n^L
```

### F5 lem:4.2#meets-beta
```
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2212-L2222
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2212-L2222
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2212-L2214 | the segment and the choice of k
EDGE: def:4.1#simple-boundary | source/paper.txt#lem-4.2-proof@L2214-L2221 | left/right of the simple path beta_n^L u beta_n (planarity/Jordan)
```

### F6 lem:4.2#concatenate
```
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2222-L2226
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2222-L2226
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2221-L2222 | the intersection point y
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2222-L2225 | beta_n leftmost: the part after y stays weakly to the right
EDGE: def:hatMap | source/paper.txt#lem-4.2-proof@L2225-L2226 | the concatenation lies in M-hat_{n,inf}
EDGE: def:4.1#beta-in-Mn | source/paper.txt#lem-4.2-proof@L2225-L2226 | beta_n lies in M_{n,inf}
```

### F7 lem:4.2
```
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2194-L2212 | first claim: boundary segment
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2212-L2222 | first claim: meeting point y
EDGE: lem:4.2#concatenate | source/paper.txt#lem-4.2-proof@L2222-L2226 | first claim: the directed path
```

### F8 lem:4.2#edge-level
```
DEPS: lem:4.2, def:betaV, def:hatMap, def:hatMap_prime
EDGE: lem:4.2 | source/paper.txt#lem-4.2@L2185-L2188 | vertex-level reachability both ways
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2229-L2236 | beta_n uses leftmost outgoing edges
EDGE: def:hatMap | source/paper.txt#hat-maps@L2148-L2152 | edges of M-hat
EDGE: def:hatMap_prime | source/paper.txt#hat-maps@L2148-L2152 | edges of M-hat' off beta_n have their tails in M-hat' off beta_n or on beta_n
```

### F9 lem:4.3
```
STATEMENT_SOURCE: source/paper.txt#lem-4.3@L2247-L2251
EDGE: def:tauK | source/paper.txt#lem-4.3@L2247-L2251 | tau_k
EDGE: eq:4.2#tau-exists | source/paper.txt#lem-4.3@L2247-L2251 | tau_k exist
EDGE: def:ladderH | source/paper.txt#lem-4.3@L2247-L2251 | T_k
```

### F10 lem:4.3#finite
```
DEPS: eq:3.1#Tk-finite, def:ladderH, eq:1.9, def:Step, eq:2.10
EDGE: eq:2.10 | source/paper.txt#lem-4.3-proof@L2264-L2267 | inf R(n) = -infinity almost surely (oscillation of the encoding walk), so with downward skip-freeness R hits -k for every k >= 0
```

### F11 lem:4.3#left-not-yet
```
DEPS: lem:2.13.boundaries, lem:2.7, def:ladderH, def:xk
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2272-L2273 | x_{-k-1} is a vertex of beta_0^L west of x_{-k} (enumeration of the boundary vertices with an outgoing edge)
```

### F12 lem:4.3#left-case-2b
```
DEPS: lem:2.7, def:2.3#case-2b, def:2.3#case-2a, def:2.3#case-1a, def:2.3#case-1b, def:ladderH, def:xk
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2277-L2278 | the vertex added at T_{k+1} is x_{-k-1}: new lower-left vertices without outgoing edge are skipped by the enumeration (SOURCE_GAP S4-P2)
```

### F13 lem:4.3#right-sink
```
DEPS: lem:2.13.boundaries, lem:2.7, def:xk
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2284-L2285 | x_{k+1} = beta_0^R(k)^+ in the enumeration of the boundary vertices
```

### F14 bg25:lem5.2#paths-k-le-neg1
delete the EDGE line(s) to `def:2.3#case-2b`

```
DEPS: lem:2.13.boundaries, def:betaR, def:tauK, lem:2.7, def:2.11#edge-enumeration, lem:2.13.submap, prop:2.11.limit_properties
EDGE: def:2.11#edge-enumeration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2797-L2800 | every non-missing edge is some lambda_i, so no edge added before tau_k has initial vertex x_k; likewise (L2806-L2807) every non-missing edge of M_{0,inf} outside M_{tau_k,inf} was added before tau_k
```

### F15 bg25:lem5.2#reachable-hat
```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817
```

### F16 bg25:lem5.2
```
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2817
EDGE: bg25:lem5.2#reachable-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817 | directed paths inside M-hat
```

### F17 bg25:lem5.3#cut-in-all-l
```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853
DEPS: def:betaV, def:hatMap, bg25:lem5.3#cut-vertices-on-common-path, def:4.1#simple-boundary, bg25:lem5.3#common-right-boundary, def:CutVertex
EDGE: bg25:lem5.3#common-right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2852-L2853 | v_m lies on the right boundary of every M-hat_{tau_l,inf}, l in [k,k']
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2852-L2853 | cut vertex = on both boundaries: v_m is on the right boundary (common path) and, since beta_{tau_l} cannot cross beta_{tau_k}, on the left boundary beta_{tau_l}
```

### F18 bg25:lem5.3#finite-complement
```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2856 | all paths from x_l lie in M-hat_{tau_l,inf}
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2856-L2858 | cut vertex
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2856-L2858 | finite submap between the source and a cut vertex of the quadrant map
```

### F19 bg25:lem5.3
```
EDGE: bg25:lem5.3#cut-in-all-l | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853 | v_m cut vertices for all l
EDGE: bg25:lem5.3#finite-complement | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861 | finitely many vertices escape v_m
```

### F20 thm:1.6#uniqueness
```
DEPS: def:IsBusemann, thm:1.6#common-sequence
EDGE: def:IsBusemann | source/paper.txt#thm-1.6-changes@L2323-L2323 | change (4): (1.12) in place of (1.2); uniqueness from (1.12) with k = 0
EDGE: thm:1.6#common-sequence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884 | uniqueness is over admissible sequences of Definition 1.5(1); at least one must exist for (1.12) to determine X(k) - X(0)
```

### F21 thm:1.6#all-K
```
DEPS: thm:1.6#property, thm:1.6#uniqueness, thm:1.6#common-sequence, def:BusemannExists, def:BusemannAlong
EDGE: thm:1.6#common-sequence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888 | clause (1) of Definition 1.5 for K = Z
```

### F22 new thm:1.6#common-sequence

```
NODE: thm:1.6#common-sequence
KIND: step
TITLE: Admissible sequence of Definition 1.5(1): distinct vertices w_j, j >= 1, such that every x_k, k in Z, reaches w_j for all sufficiently large j
STATEMENT_SOURCE: source/paper.txt#def-1.5-clause1@L360-L361
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2888
CONTRACT_ID: paper.thm_1_6_common_sequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; {x_k}_{k in Z} the boundary vertices of M_{0,inf}
SOURCE_QUANTIFIERS: exists one sequence {w_j}_{j>=1}; for each k in Z; for all sufficiently large j
SOURCE_CONCLUSION: there is a sequence {w_j}_{j in Z>=1} of distinct vertices of M_{0,inf} such that for each k in Z the vertex x_k can be joined to w_j by a directed path in M_{0,inf} for all sufficiently large j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#choose-z, thm:1.6#finite-distances, prop:2.11.limit_properties, def:BusemannExists
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#choose-z | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2865-L2871 | the vertices z(K) visited by all long paths from x_k, k in [-K,K]
EDGE: thm:1.6#finite-distances | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | z(K) is reachable from every x_k, k in [-K,K]
EDGE: prop:2.11.limit_properties | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2888 | acyclic orientation without sink: infinite directed paths beyond z(K) exist
EDGE: def:BusemannExists | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#def-1.5-clause1@L360-L361 | clause (1) of the definition
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Definition 1.5(1) (L360-L361) asks for one sequence reached from all x_k, k in K = Z. BG25 Theorem 1.4 (1.2) has no such clause and the BG25 proof of Thm 1.4 (L2865-L2888) only treats k in [-K,K]; change (4) of the paper (L2323) replaces (1.2) by (1.12) and says nothing about clause (1). Neither source argues the existence of the sequence (passing from [-K,K] to Z needs a diagonal choice over K); do not supply it here.
```

### F23 lem:4.5#case-k-ge-0
```
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries, def:4.5#maps
EDGE: def:4.5#maps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L2991 | the maps M-ring^R_{x_k,inf} and M-ring^L_{x_k,inf} being identified
```

### F24 lem:4.5#case-k-le-0
```
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries, def:4.5#maps
EDGE: def:4.5#maps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3006 | the maps M-ring^L_{x_k,inf} and M-ring^R_{x_k,inf} being identified
```

### F25 thm:1.7.iv#X1-single-edge
```
DEPS: lem:4.2, lem:4.2#edge-level, thm:1.6, def:IsBusemann, def:XDPKind.dist, def:firstBead, def:CutVertex, thm:1.7.iv#bead-positive
EDGE: lem:4.2#edge-level | source/paper.txt#proof-thm-1.7-iv@L2524-L2526 | paths from x_0 are edge-wise contained in M-hat_{0,inf}
EDGE: def:IsBusemann | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | X(1) = XDP(x_1,w) - XDP(x_0,w) for large w
EDGE: def:XDPKind.dist | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | XDP distance from x_0 and x_1
EDGE: def:firstBead | source/paper.txt#proof-thm-1.7-iv@L2522-L2523 | D = single edge: the first cut vertex is x_1
EDGE: def:CutVertex | source/paper.txt#proof-thm-1.7-iv@L2525-L2526 | every directed path from x_0 passes the first cut vertex x_1 in its first step
```

### F26 thm:1.7.iv#X1-bead-values
```
DEPS: lem:4.2, lem:4.2#edge-level, thm:1.6, def:IsBusemann, def:XDPKind.dist, def:IsBead, def:CutVertex, thm:1.7.iv#bead-positive, thm:1.7.iv#weights-witness
EDGE: lem:4.2#edge-level | source/paper.txt#proof-thm-1.7-iv@L2534-L2537 | paths from x_0 are edge-wise contained in M-hat_{0,inf}
EDGE: def:IsBusemann | source/paper.txt#proof-thm-1.7-iv@L2537-L2539 | X(1) from the Busemann property
EDGE: def:XDPKind.dist | source/paper.txt#proof-thm-1.7-iv@L2537-L2539 | LDP and SDP distances through the bead d_i
EDGE: def:IsBead | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | d_i is a bead with boundary lengths a_i and b_i
EDGE: def:CutVertex | source/paper.txt#proof-thm-1.7-iv@L2535-L2537 | long paths from x_1 pass the sink of d_i (first cut vertex), following the right boundary of d_i for b_i - 1 steps
```

### C1 inv:proof:L2303

```
ITEM: inv:proof:L2303
KIND: proof-region
SOURCE: source/paper.txt#proof-L2303@L2303-L2303
DISPOSITION: NODE bg25:lem5.2, bg25:lem5.2#law-Mtau, bg25:lem5.2#law-hat, bg25:lem5.2#paths-k-ge-1, bg25:lem5.2#paths-k-le-neg1, bg25:lem5.2#reachable-hat, bg25:lem5.2#stopping-time, bg25:lem5.3, bg25:lem5.3#common-right-boundary, bg25:lem5.3#cut-in-all-l, bg25:lem5.3#cut-vertices-on-common-path, bg25:lem5.3#finite-complement, thm:1.6#all-K, thm:1.6#choose-z, thm:1.6#common-sequence, thm:1.6#define-X, thm:1.6#finite-distances, thm:1.6#proof, thm:1.6#property, thm:1.6#uniqueness
REASON: proof of Theorem 1.6: assembly thm:1.6#proof plus the BG25 Lemma 5.2, Lemma 5.3 and Thm 1.4-proof steps with changes (1)-(4); thm:1.6#common-sequence is the SOURCE_GAP for Definition 1.5(1)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
```

### C2 inv:L2084:section-roadmap

```
ITEM: inv:L2084:section-roadmap
KIND: proof-region
SOURCE: source/paper.txt#L2084-section-roadmap@L2084-L2102
DISPOSITION: NODE lem:4.3#stopping-time
REASON: roadmap of Section 4.1 (exposition) except the strong-Markov remark L2098-L2102, which is the source of lem:4.3#stopping-time (the Prop 4.1, Lemma 4.2 and Lemma 4.3 summaries are mapped at their own items)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
```

### C3 inv:cite:L2514:BG25

```
ITEM: inv:cite:L2514:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2514-BG25@L2514-L2514
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof
REASON: change (2): Theorem 1.4 -> Theorem 1.6
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
```

### C4 inv:cite:L2515:BG25

```
ITEM: inv:cite:L2515:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2515-BG25@L2515-L2515
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof
REASON: change (2): Theorem 1.4 -> Theorem 1.6
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
```
