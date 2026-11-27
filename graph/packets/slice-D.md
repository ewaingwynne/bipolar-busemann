# Slice D extraction packet (paper.txt L2031-L2540, BG25 v2 L2739-L3131)

EXTRACTOR: extractor-D/sonnet

## Nodes

NODE: def:betaV
KIND: definition
TITLE: beta_n (4.1): leftmost directed path in M_{-inf,inf} from lambda_n^- to infinity
STATEMENT_SOURCE: source/paper.txt#eq-4.1@L2104-L2108
PROOF_SOURCE: -
CONTRACT_ID: paper.betaV
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (M_{-infinity,infinity}, lambda_0) the infinite Omega-weighted map; Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z; k >= 1
SOURCE_CONCLUSION: beta_n : Z>=1 -> E(M_{-infinity,infinity}) is the leftmost directed path in M_{-infinity,infinity} from lambda_n^- to infinity, beta_n(k) its k-th edge (4.1); (the same notation as [BG25, (5.1)])
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/betaV.lean
FROZEN_DECL: BipolarBusemann.betaV
FROZEN_ANCHOR_ID: def.betaV.v1
FROZEN_ABI_SHA256: f3e36159681714990c0d9031837b9220536d92da77b80fa24ec1a787293da2be
DEPS: def:2.9, lem:2.15.left, prop:2.11.limit_properties
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9 | source/paper.txt#eq-4.1@L2104-L2108 | M_{-inf,inf} is the ambient map
EDGE: lem:2.15.left | source/paper.txt#eq-4.1@L2103-L2108 | existence of the leftmost directed path from a vertex to infinity (leftmost case of Lemma 2.15)
EDGE: prop:2.11.limit_properties | source/paper.txt#eq-4.1@L2103-L2108 | M_{-inf,inf} acyclic with no sink, so a directed path to infinity exists from lambda_n^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Display (4.1) is covered by this node. Same notation as [BG25, (5.1)] (L2108). Existence a.s. for all n simultaneously (S4 statement audit).

NODE: def:4.1#beta-in-Mn
KIND: step
TITLE: beta_n is contained in M_{n,inf}: it is also the leftmost directed path in M_{n,inf} from lambda_n^- to infinity
STATEMENT_SOURCE: source/paper.txt#beta-in-Mn@L2135-L2143
PROOF_SOURCE: source/paper.txt#beta-in-Mn@L2135-L2143
CONTRACT_ID: paper.4_1_beta_in_Mn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; beta_n as in (4.1); Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: beta_n lies in M_{n,infinity}: beta_n(1) is on the left of beta_n^L u {lambda_n} u beta_n^R, beta_n does not meet beta_n^L except at lambda_n^- (acyclicity) and cannot cross beta_n^R from left to right, hence is weakly left of beta_n^L u lambda_n u beta_n^R and lies in M_{n,infinity} by Lemma 2.13; in particular beta_n is the leftmost path in M_{n,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:betaV, lem:2.13.submap, lem:2.13#no-crossing, prop:2.11.limit_properties, def:betaL, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#beta-in-Mn@L2135-L2137 | the path beta_n
EDGE: lem:2.13.submap | source/paper.txt#beta-in-Mn@L2140-L2143 | M_{n,inf} is the submap weakly left of beta_n^L u lambda_n u beta_n^R
EDGE: lem:2.13#no-crossing | source/paper.txt#beta-in-Mn@L2138-L2140 | weak side relative to beta_n^L u lambda_n u beta_n^R
EDGE: prop:2.11.limit_properties | source/paper.txt#beta-in-Mn@L2137-L2139 | acyclic orientation: beta_n does not intersect beta_n^L except at lambda_n^-
EDGE: def:betaL | source/paper.txt#beta-in-Mn@L2137-L2139 | beta_n^L
EDGE: def:betaR | source/paper.txt#beta-in-Mn@L2138-L2140 | beta_n^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unlabeled paragraph; the sentence "beta_n cannot cross beta_n^R from left to right by definition" is asserted (leftmost vs rightmost from one start) but is not expanded in the source; S4 reads it as correct.

NODE: def:4.1#simple-boundary
KIND: step
TITLE: beta_n^L and beta_n meet only at lambda_n^-: beta_n^L u beta_n is an infinite simple path
STATEMENT_SOURCE: source/paper.txt#simple-boundary@L2144-L2147
PROOF_SOURCE: source/paper.txt#simple-boundary@L2144-L2147
CONTRACT_ID: paper.4_1_simple_boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: the directed edges of beta_n^L (reversed) and beta_n form an infinite directed simple path on the sphere, so that left and right of it make sense
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#beta-in-Mn, def:betaL, prop:2.11.limit_properties
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#beta-in-Mn | source/paper.txt#simple-boundary@L2144-L2146 | beta_n in M_{n,inf} stays right of beta_n^L, meeting it only at lambda_n^-
EDGE: def:betaL | source/paper.txt#simple-boundary@L2144-L2146 | beta_n^L
EDGE: prop:2.11.limit_properties | source/paper.txt#simple-boundary@L2144-L2146 | acyclicity gives simplicity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stated "As we have said"; refers back to the preceding paragraph.

NODE: def:4.1#flags-and-boundaries
KIND: step
TITLE: Flags and boundaries of M-hat_{n,inf} and M-hat'_{n,inf}: M-hat has no missing edges; missing edges of M_{n,inf} stay missing in M-hat'; shared boundaries
STATEMENT_SOURCE: source/paper.txt#hat-flags@L2154-L2168
PROOF_SOURCE: source/paper.txt#hat-flags@L2154-L2168
CONTRACT_ID: paper.4_1_hat_flags
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; M-hat_{n,inf}, M-hat'_{n,inf} the submaps of M_{n,inf} to the right (left) of beta_n^L u beta_n including beta_n (beta_n^L u beta_n)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: M-hat_{n,inf} has no missing edges because all missing edges of M_{n,inf} lie on beta_n^L; those remain missing edges in M-hat'_{n,inf}; beta_n^L and beta_n are the left and right boundary of M-hat'_{n,inf} (sharing its left boundary with M_{n,inf}); beta_n and {lambda_n} u beta_n^R are the left and right boundary of M-hat_{n,inf} (sharing its right boundary with M_{n,inf}); the boundary beta_n u {lambda_n} u beta_n^R of M-hat_{n,inf} is not a simple path, because beta_n and beta_n^R are not disjoint almost surely (L2165-L2168)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.submap, def:4.1#simple-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.submap | source/paper.txt#hat-flags@L2154-L2158 | missing edges of M_{n,inf} lie exactly on beta_n^L
EDGE: def:4.1#simple-boundary | source/paper.txt#hat-flags@L2161-L2168 | boundaries are paths on the simple curve beta_n^L u beta_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-Q1 the flags of beta_n in M-hat' and the root of M-hat' are not stated in the source (AUTO-13: rooted at tail of beta_n(1), edges of beta_n flagged missing); the node records exactly the sentences the source gives.

NODE: def:hatMap
KIND: definition
TITLE: M-hat_{n,inf}: the submap of M_{n,inf} to the right of beta_n^L u beta_n including beta_n, rooted at lambda_n
STATEMENT_SOURCE: source/paper.txt#hat-maps@L2148-L2170
PROOF_SOURCE: -
CONTRACT_ID: paper.hatMap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; zeta = shift of the walk Z to start at n (Z|[n,inf)); Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: M-hat_{n,inf} is the submap of M_{n,inf} whose vertex set and edge set are the restrictions of V(M_{n,inf}), E(M_{n,inf}) to the right of beta_n^L u beta_n, including the vertices and edges on beta_n; rooted at lambda_n; no missing edges (not including beta_n in BG25 is the difference for M-hat')
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/hatMap.lean
FROZEN_DECL: BipolarBusemann.hatMap
FROZEN_ANCHOR_ID: def.hatMap.v1
FROZEN_ABI_SHA256: a22c3c8d850345e55e16e7fb9c8424eca288bdb5ce2c0e27392710ec4b2de754
DEPS: def:betaV, def:betaL, def:4.1#simple-boundary, def:4.1#flags-and-boundaries, lem:2.13.submap, def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#hat-maps@L2148-L2152 | beta_n
EDGE: def:betaL | source/paper.txt#hat-maps@L2148-L2152 | left boundary beta_n^L
EDGE: def:4.1#simple-boundary | source/paper.txt#hat-maps@L2148-L2150 | left/right of the simple path beta_n^L u beta_n makes sense
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#hat-maps@L2154-L2158 | M-hat has no missing edges
EDGE: lem:2.13.submap | source/paper.txt#hat-maps@L2148-L2150 | M_{n,inf} as a submap of M_{-inf,inf} with vertex/edge sets
EDGE: def:LocalMap | source/paper.txt#hat-maps@L2148-L2152 | root edge lambda_n; class of rooted maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). The submap is of M_{n,inf} built from Z|[n,inf); BG25 defines M-hat as the submap induced by reachable vertices (Lemma 4.2 shows equivalence).

NODE: def:hatMap_prime
KIND: definition
TITLE: M-hat'_{n,inf}: the submap of M_{n,inf} to the left of beta_n^L u beta_n including beta_n (AUTO-13 flags and root)
STATEMENT_SOURCE: source/paper.txt#hat-maps@L2148-L2170
PROOF_SOURCE: -
CONTRACT_ID: paper.hatMap'
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; zeta = shift of Z to start at n; Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: M-hat'_{n,inf} is the submap of M_{n,inf} whose vertex and edge sets are the restrictions to the left of beta_n^L u beta_n, including beta_n^L and beta_n (included here for technical reasons, unlike BG25); missing edges of M_{n,inf} (on beta_n^L) remain missing; left boundary beta_n^L, right boundary beta_n; (AUTO-13/S4-Q1: rooted at the tail of beta_n(1), edges of beta_n flagged missing)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/hatMap_prime.lean
FROZEN_DECL: BipolarBusemann.hatMap'
FROZEN_ANCHOR_ID: def.hatMap'.v1
FROZEN_ABI_SHA256: 19919188a2adf98901376132b121326bdf36807efb63ca810843ff9f6337dcf1
DEPS: def:betaV, def:betaL, def:4.1#simple-boundary, def:4.1#flags-and-boundaries, lem:2.13.submap, def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#hat-maps@L2148-L2152 | beta_n
EDGE: def:betaL | source/paper.txt#hat-maps@L2148-L2152 | beta_n^L
EDGE: def:4.1#simple-boundary | source/paper.txt#hat-maps@L2148-L2150 | left of the simple path
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#hat-maps@L2154-L2168 | missing edges remain missing; boundaries
EDGE: lem:2.13.submap | source/paper.txt#hat-maps@L2148-L2150 | M_{n,inf} as submap
EDGE: def:LocalMap | source/paper.txt#hat-maps@L2148-L2152 | rooted map class
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Root and flags of beta_n in M-hat' are not in the source: S4-Q1, fixed by AUTO-13.

NODE: prop:4.1
KIND: theorem
TITLE: Proposition 4.1: M-hat_{n,inf} and M-hat'_{n,inf} are independent and M-hat_{n,inf} has the law of the quadrant map
STATEMENT_SOURCE: source/paper.txt#prop-4.1@L2172-L2178
PROOF_SOURCE: source/paper.txt#prop-4.1-proof@L2541-L3143
CONTRACT_ID: paper.prop_4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights W (asm:weights); n in Z; (for the law statement) mu a probability measure on N -> Step with IsQuadrantLaw W 0 mu, i.e. the law P-hat_(0,0) of Z-hat (Def 3.1)
SOURCE_QUANTIFIERS: n in Z (fixed); for the law statement r in N and ball class c
SOURCE_CONCLUSION: for each n in Z the maps (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent (random elements of LocalMap, built from Z|[n,inf)); a.s. both are defined (anchor conjuncts); and (M-hat_{n,inf}, lambda_n) has the same law as the quadrant map (M-hat, lambda-hat_0) of Definition 3.1: for every r and ball class c the probability that the radius-r ball is c is the same
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_4_1.lean
FROZEN_DECL: BipolarBusemann.prop_4_1
FROZEN_ANCHOR_ID: thm.prop_4_1.v1
FROZEN_ABI_SHA256: 6a4e929601691b59d3e324570760d611d7afde3d56b51ddb59d4431e1faea623
DEPS: prop:4.1#proof, def:hatMap, def:hatMap_prime, def:IsQuadrantLaw, def:3.1, eq:3.3-3.4.wd, def:Weights.lawZ, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#proof | source/paper.txt#prop-4.1-proof@L2179-L2179 | proof of Proposition 4.1 postponed to Section 4.5 (slice E)
EDGE: def:hatMap | source/paper.txt#prop-4.1@L2172-L2174 | M-hat_{n,inf}
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1@L2172-L2174 | M-hat'_{n,inf}
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1@L2175-L2177 | law of the quadrant map (Def 3.1)
EDGE: def:3.1 | source/paper.txt#prop-4.1@L2175-L2177 | quadrant map (M-hat, lambda-hat_0)
EDGE: eq:3.3-3.4.wd | source/paper.txt#prop-4.1@L2175-L2177 | the quadrant law exists and is unique
EDGE: def:Weights.lawZ | source/paper.txt#prop-4.1@L2172-L2173 | the bi-infinite walk Z
EDGE: asm:weights | source/paper.txt#prop-4.1@L2172-L2173 | standing assumption
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Statement only here; the proof (prop:4.1#proof) belongs to slice E. Source cites it as the generalization of [BG25, Proposition 5.1] (L2179).

NODE: lem:4.2#vertex-is-tail
KIND: step
TITLE: Every vertex x != lambda_n^- of M-hat_{n,inf} is the tail lambda_m^- of some edge lambda_m, m > n
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2191-L2194
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2191-L2194
CONTRACT_ID: paper.4_2_vertex_is_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; x in V(M-hat_{n,inf}), x != lambda_n^-; E(M_{n,inf}) = {lambda_j}_{j>=n}
SOURCE_QUANTIFIERS: n in Z; x
SOURCE_CONCLUSION: there exists m > n with lambda_m^- = x
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.11#edge-enumeration, prop:2.11#no-sink-no-source, lem:2.13.submap
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.2-proof@L2192-L2193 | E(M_{n,inf}) = {lambda_j}_{j>=n}
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#lem-4.2-proof@L2192-L2194 | every vertex has an outgoing edge
EDGE: lem:2.13.submap | source/paper.txt#lem-4.2-proof@L2192-L2194 | vertices of M-hat other than on beta_n^L have their edges in M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1(ii) the claim that every vertex of M-hat_{n,inf} other than lambda_n^- has an outgoing edge in M_{n,inf} (interior vertices: no sink; vertices on beta_n^R: boundary edge; only beta_n^L vertices may fail and they are not in M-hat) is used silently (Remark 2.12 point).

NODE: lem:4.2#left-boundary-segment
KIND: step
TITLE: Left boundary of M_{m,inf} vs M_{n,inf}: beta_m^L[1,k] = beta_m^L minus beta_n^L consists of non-missing edges of M_{n,inf}
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2212
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2212
CONTRACT_ID: paper.4_2_left_boundary_segment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m > n with lambda_m^- = x; x in V(M-hat_{n,inf}) minus lambda_n^-, so x not in beta_n^L; k the largest index with beta_m^L(k) not on beta_n^L
SOURCE_QUANTIFIERS: n; m; k
SOURCE_CONCLUSION: beta_m^L is the leftmost directed path in M_{-inf,inf} from -inf to x (Lemma 2.13); beta_m^L and beta_n^L differ by finitely many edges (M_{n,inf} = M_{n,m} u M_{m,inf}, M_{n,m} finite); by uniqueness of the leftmost path beta_m^L[1,k] = beta_m^L minus beta_n^L; as M_{m,inf} is a submap of M_{n,inf} whose missing edges lie on beta_n^L, the edges beta_m^L[1,k] are non-missing edges of M_{n,inf}; the choice of k ensures beta_m^L(k)^- lies on beta_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, lem:2.13.submap, def:2.9, lem:2.15.left
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.2-proof@L2194-L2197 | beta_m^L is the leftmost directed path from -inf to x
EDGE: lem:2.13.submap | source/paper.txt#lem-4.2-proof@L2209-L2211 | M_{m,inf} submap of M_{n,inf}, missing edges of M_{n,inf} lie on beta_n^L
EDGE: def:2.9 | source/paper.txt#lem-4.2-proof@L2197-L2200 | M_{n,inf} is the union of M_{n,m} and M_{m,inf}
EDGE: lem:2.15.left | source/paper.txt#lem-4.2-proof@L2204-L2205 | uniqueness of leftmost directed path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Transcript of the sentence "the choice of k ensures beta_m(k)^- in beta_n" is garbled; read from PDF p.36 as the meeting-point statement used in the next step.

NODE: lem:4.2#meets-beta
KIND: step
TITLE: The segment beta_m^L[1,k] intersects beta_n at some point y
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2212-L2222
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2212-L2222
CONTRACT_ID: paper.4_2_meets_beta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as in lem:4.2#left-boundary-segment
SOURCE_QUANTIFIERS: n; m; k
SOURCE_CONCLUSION: either beta_m^L(k) meets beta_n or beta_m^L(k)^+ lies strictly left of beta_n^L u beta_n, in which case beta_m^L[1,k-1] meets beta_n because beta_m^L(1)^+ = x lies on the right of beta_n^L u beta_n; in any case beta_m^L[1,k] intersects beta_n at some y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2#left-boundary-segment, def:4.1#simple-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2212-L2214 | the segment and the choice of k
EDGE: def:4.1#simple-boundary | source/paper.txt#lem-4.2-proof@L2214-L2221 | left/right of the simple path beta_n^L u beta_n (planarity/Jordan)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar topological (Jordan-type) argument; no separate lemma in the source.

NODE: lem:4.2#concatenate
KIND: step
TITLE: Concatenating beta_n from lambda_n^- to y with the part of beta_m^L[1,k] from y to x gives a directed path in M-hat_{n,inf}
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2222-L2226
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2222-L2226
CONTRACT_ID: paper.4_2_concatenate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: y the intersection point; the part of beta_m^L[1,k] from y to x stays weakly right of beta_n by the definition (leftmost) of beta_n
SOURCE_QUANTIFIERS: n; x
SOURCE_CONCLUSION: the concatenation is a directed path from lambda_n^- to x lying in M-hat_{n,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2#meets-beta, def:betaV, def:hatMap, def:4.1#beta-in-Mn
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2221-L2222 | the intersection point y
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2222-L2225 | beta_n leftmost: the part after y stays weakly to the right
EDGE: def:hatMap | source/paper.txt#lem-4.2-proof@L2225-L2226 | the concatenation lies in M-hat_{n,inf}
EDGE: def:4.1#beta-in-Mn | source/paper.txt#lem-4.2-proof@L2225-L2226 | beta_n lies in M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.2#second-claim
KIND: step
TITLE: No directed path in M_{-inf,inf} from lambda_n^- to a vertex of M-hat'_{n,inf} not on beta_n (contradiction via the last intersection with beta_n)
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2229-L2236
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2229-L2236
CONTRACT_ID: paper.4_2_second_claim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in V(M-hat'_{n,inf}) not on beta_n; beta a directed path in M_{-inf,inf} from lambda_n^- in beta_n to x
SOURCE_QUANTIFIERS: n; x
SOURCE_CONCLUSION: impossible: take the last intersection y of beta and beta_n and the next edge e; if e is left of beta_n^L u beta_n it violates leftmostness of beta_n; if right, the part of beta from e^+ to x meets beta_n again since x is left of beta_n^L u beta_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:betaV, def:4.1#simple-boundary, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2231-L2234 | leftmost property of beta_n
EDGE: def:4.1#simple-boundary | source/paper.txt#lem-4.2-proof@L2233-L2236 | sides of the simple path (planar intersection)
EDGE: def:hatMap_prime | source/paper.txt#lem-4.2-proof@L2229-L2231 | x lies in M-hat'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.2
KIND: lemma
TITLE: Lemma 4.2: vertices of M-hat_{n,inf} are reachable from lambda_n^- inside M-hat_{n,inf}; vertices of M-hat' off beta_n are unreachable in M_{-inf,inf}
STATEMENT_SOURCE: source/paper.txt#lem-4.2@L2185-L2188
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2191-L2236
CONTRACT_ID: paper.lemma_4_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely, for all n in Z simultaneously; for any vertex x
SOURCE_CONCLUSION: (1) for every vertex x of M-hat_{n,inf} there is a directed path in M-hat_{n,inf} from lambda_n^- to x; (2) for every vertex x of M-hat'_{n,inf} not on beta_n there is no directed path in M_{-inf,inf} from lambda_n^- to x
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2#vertex-is-tail, lem:4.2#left-boundary-segment, lem:4.2#meets-beta, lem:4.2#concatenate, lem:4.2#second-claim, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#vertex-is-tail | source/paper.txt#lem-4.2-proof@L2191-L2194 | first claim: x is a tail lambda_m^-
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2194-L2212 | first claim: boundary segment
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2212-L2222 | first claim: meeting point y
EDGE: lem:4.2#concatenate | source/paper.txt#lem-4.2-proof@L2222-L2226 | first claim: the directed path
EDGE: lem:4.2#second-claim | source/paper.txt#lem-4.2-proof@L2229-L2236 | second claim
EDGE: def:hatMap | source/paper.txt#lem-4.2@L2185-L2187 | M-hat_{n,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.2@L2185-L2188 | M-hat'_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement is about vertices (S4-P1(i) edge-level content is in lem:4.2#edge-level / lem:4.2#bg25-equivalence). "almost surely for all n" per S4 audit (pathwise on the good event).

NODE: lem:4.2#edge-level
KIND: step
TITLE: Edge-level form of Lemma 4.2: E(M-hat_{n,inf}) = {lambda_j, j >= n : lambda_j^- reachable from lambda_n^-}
STATEMENT_SOURCE: source/paper.txt#lem-4.2@L2185-L2188
PROOF_SOURCE: source/paper.txt#bg25-hat-def@L2169-L2171
CONTRACT_ID: paper.4_2_edge_level
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; the a.s. event of Lemma 4.2
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: an edge of M-hat'_{n,inf} not on beta_n has its tail outside V(M-hat_{n,inf}) (tails on beta_n are excluded since beta_n uses the leftmost outgoing edge of each of its vertices; tails in M-hat' minus beta_n are unreachable by claim 2), so E(M-hat_{n,inf}) = {lambda_j, j >= n : lambda_j^- reachable from lambda_n^-}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, def:betaV, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#lem-4.2@L2185-L2188 | vertex-level reachability both ways
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2229-L2236 | beta_n uses leftmost outgoing edges
EDGE: def:hatMap | source/paper.txt#hat-maps@L2148-L2152 | edges of M-hat
EDGE: def:hatMap_prime | source/paper.txt#hat-maps@L2148-L2152 | edges of M-hat' off beta_n have their tails in M-hat' off beta_n or on beta_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1(i) the source states Lemma 4.2 only for vertices but downstream (Argument 4.9, BG25 5.2 "induced submap") needs the edge-level identification; not written in the paper.

NODE: lem:4.2#bg25-equivalence
KIND: step
TITLE: M-hat_{n,inf} (geometric) equals the BG25 definition: the submap of M_{n,inf} induced by vertices reachable from lambda_n^-
STATEMENT_SOURCE: source/paper.txt#bg25-hat-def@L2169-L2171
PROOF_SOURCE: source/paper.txt#bg25-hat-def@L2169-L2171
CONTRACT_ID: paper.4_2_bg25_equivalence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; [BG25, Section 5.1] defines M-hat_{n,inf} as the submap of M_{n,inf} induced by the vertices reachable from lambda_n^- by a directed path in M_{n,inf}
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: the geometric definition (right of beta_n^L u beta_n, incl. beta_n) coincides with the BG25 reachability definition (Lemma 4.2 shows this equivalence); the only change is that beta_n is included here
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:4.2#edge-level
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#bg25-hat-def@L2169-L2171 | Lemma 4.2 "will show that this definition is equivalent"
EDGE: lem:4.2#edge-level | source/paper.txt#bg25-hat-def@L2169-L2171 | the induced submap includes edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.2 "M-hat is induced by reachable vertices"): change (1) of the proof of Thm 1.6 says only that M-hat_{tau_k,inf} "remains"; the use of Lemma 4.2 as the replacement is not stated at the point of use.

NODE: def:tauK
KIND: definition
TITLE: tau_k = inf{n >= 0 : lambda_n^- = x_k} (4.2)
STATEMENT_SOURCE: source/paper.txt#eq-4.2@L2237-L2243
PROOF_SOURCE: -
CONTRACT_ID: paper.tauK
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; x_k the boundary vertices of M_{0,inf}; Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: tau_k := inf{n >= 0 : lambda_n^- = x_k} for all k in Z (none if x_k never is the initial vertex of some lambda_n)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/tauK.lean
FROZEN_DECL: BipolarBusemann.tauK
FROZEN_ANCHOR_ID: def.tauK.v1
FROZEN_ABI_SHA256: 5ddb6f47574667c63165489bb29d4ed6a4b6c7f613dd25a50230a9021756e7ce
DEPS: def:xk, def:2.11#edge-enumeration
ROUTES: -
ROUTE_FOR: -
EDGE: def:xk | source/paper.txt#eq-4.2@L2237-L2243 | the vertices x_k
EDGE: def:2.11#edge-enumeration | source/paper.txt#eq-4.2@L2237-L2243 | the edges lambda_n and their initial vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Display (4.2) is covered by this node.

NODE: eq:4.2#tau-exists
KIND: step
TITLE: tau_k exists (is finite) for all k in Z, since every x_k has an outgoing edge in M_{0,inf}
STATEMENT_SOURCE: source/paper.txt#eq-4.2-exists@L2241-L2243
PROOF_SOURCE: source/paper.txt#eq-4.2-exists@L2241-L2243
CONTRACT_ID: paper.4_2_tau_exists
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; every x_k has at least one outgoing edge in M_{0,inf} (definition of x_k)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: tau_k < infinity (the set {n >= 0 : lambda_n^- = x_k} is non-empty); tau_0 = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:xk, def:2.11#edge-enumeration, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: def:xk | source/paper.txt#eq-4.2-exists@L2241-L2242 | x_k have outgoing edges by definition
EDGE: def:2.11#edge-enumeration | source/paper.txt#eq-4.2-exists@L2241-L2242 | {lambda_n}_{n>=0} enumerates all edges of M_{0,inf}, so an outgoing edge is some lambda_n
EDGE: def:tauK | source/paper.txt#eq-4.2-exists@L2237-L2240 | tau_k defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-8 (all x_k exist).

NODE: lem:4.3#finite
KIND: step
TITLE: The times T_k and inf{n : R(n) = -k}, k >= 0, are a.s. finite; R is downward skip-free
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2264-L2268
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2264-L2268
CONTRACT_ID: paper.4_3_finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L|[0,inf) (resp. R|[0,inf)) has i.i.d. steps of zero mean and finite variance (1.9); steps of Z in I = {(1,-1)} u {(-x,y)}, so R has steps in Z>=-1
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: a.s. T_k < infinity and eta_k = inf{n >= 0 : R(n) = -k} < infinity for all k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.1#Tk-finite, def:ladderH, eq:1.9, def:Step, eq:2.10
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.1#Tk-finite | source/paper.txt#lem-4.3-proof@L2264-L2266 | T_k a.s. finite for L
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2264-L2266 | ladder epochs T_k
EDGE: eq:1.9 | source/paper.txt#lem-4.3-proof@L2266-L2267 | zero mean and finite variance
EDGE: def:Step | source/paper.txt#lem-4.3-remark@L2254-L2260 | increments in I so R is downward skip-free
EDGE: eq:2.10 | source/paper.txt#lem-4.3-proof@L2264-L2267 | inf R(n) = -infinity almost surely (oscillation of the encoding walk), so with downward skip-freeness R hits -k for every k >= 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The R-hitting statement uses the same recurrence argument for R (1D mean-zero walk oscillates) and skip-freeness (remark L2254-2260) for the hit of exactly -k.

NODE: lem:4.3#left-not-yet
KIND: step
TITLE: Left induction, no new vertex: x_{-k-1} is not a vertex of M_{0,j} for j < T_{k+1}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2269-L2275
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2269-L2275
CONTRACT_ID: paper.4_3_left_not_yet
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: induction hypothesis: tau_{-k} = T_k and T_k is the first time x_{-k} in V(M_{0,tau_{-k}}); T_k < j < T_{k+1}
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: x_{-k-1}, a vertex on beta_0^L west of x_{-k}, is not a vertex of M_{0,T_k}, nor of M_{0,j} for T_k < j < T_{k+1} (the lower-left boundary count is unchanged there)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, lem:2.7, def:ladderH, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.3-proof@L2270-L2272 | beta_0^L is the increasing limit of the lower-left boundaries of M_{0,j}
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2272-L2274 | Lemma 2.7(1): #lower-left boundary of M_{0,j} is constant for T_k < j < T_{k+1}
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2272-L2275 | definition of T_{k+1}
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2272-L2273 | x_{-k-1} is a vertex of beta_0^L west of x_{-k} (enumeration of the boundary vertices with an outgoing edge)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction hypothesis is discharged in lem:4.3#left-induction.

NODE: lem:4.3#left-case-2b
KIND: step
TITLE: Left induction, new vertex: at time T_{k+1} the construction is in Case (2)(b) of Definition 2.3 and adds x_{-k-1} as lambda_{T_{k+1}}^-
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2274-L2278
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2274-L2278
CONTRACT_ID: paper.4_3_left_case_2b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: #lower-left M_{0,T_{k+1}} > #lower-left M_{0,T_{k+1}-1}; steps of Z in I
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: by checking the cases of Definition 2.3 one falls into Case (2)(b) at T_{k+1}, which adds the vertex x_{-k-1} to M_{0,T_{k+1}} for the first time as lambda_{T_{k+1}}^-, so tau_{-k-1} = T_{k+1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:2.3#case-2b, def:2.3#case-2a, def:2.3#case-1a, def:2.3#case-1b, def:ladderH, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2275-L2277 | Lemma 2.7(1) again: the lower-left count strictly increases at T_{k+1}
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.3-proof@L2276-L2278 | Case (2)(b) adds new missing vertices and the edge lambda
EDGE: def:2.3#case-2a | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (2)(a) does not increase the lower-left count
EDGE: def:2.3#case-1a | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (1)(a) does not increase it
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (1)(b) does not increase it
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2275-L2276 | T_{k+1}
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2277-L2278 | the vertex added at T_{k+1} is x_{-k-1}: new lower-left vertices without outgoing edge are skipped by the enumeration (SOURCE_GAP S4-P2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P2 a step (-x,y) with x - s >= 2 creates x-s new lower-left vertices; the interior ones have no outgoing edge and are skipped by the definition of {x_k}; x_{-k-1} is the west end that receives lambda_{T_{k+1}}. The one sentence is missing in the paper.

NODE: lem:4.3#left-induction
KIND: step
TITLE: Induction for tau_{-k} = T_k (stronger: T_k is the first time x_{-k} is a vertex of M_{0,tau_{-k}})
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2269-L2278
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2269-L2278
CONTRACT_ID: paper.4_3_left_induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 0; base case k = 0 clear
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: for all k >= 0, tau_{-k} = T_k and this is the first time x_{-k} belongs to V(M_{0,tau_{-k}})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#left-not-yet, lem:4.3#left-case-2b, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#left-not-yet | source/paper.txt#lem-4.3-proof@L2270-L2275 | inductive step part 1
EDGE: lem:4.3#left-case-2b | source/paper.txt#lem-4.3-proof@L2275-L2278 | inductive step part 2
EDGE: def:tauK | source/paper.txt#lem-4.3-proof@L2269-L2270 | tau_{-k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction packaged as one node; its step nodes use the hypothesis for k as a local premise discharged here.

NODE: lem:4.3#right-sink
KIND: step
TITLE: Right induction, sink: for eta_k <= j < eta_{k+1}, x_{k+1} is the east end of both boundaries of M_{0,j} and is a sink of M_{0,j}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2279-L2290
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2279-L2290
CONTRACT_ID: paper.4_3_right_sink
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: induction hypothesis tau_k = eta_k, lambda_{tau_k} = beta_0^R(k), x_{k+1} = beta_0^R(k)^+ = lambda_{eta_k}^+; beta_0^R(0) := lambda_0
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: the lower-right boundary of M_{0,eta_k} consists exactly of the k+1 edges lambda_0, beta_0^R(1..k) (it contains them and has k+1 edges); it is unchanged for eta_k < j < eta_{k+1}; hence x_{k+1} is the east end of the lower-right and upper-right boundary and a sink in M_{0,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, lem:2.7, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.3-proof@L2280-L2283 | {lambda_0} u beta_0^R is the increasing limit of the lower-right boundaries of M_{0,j}
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2283-L2290 | Lemma 2.7(1): #lower-right = k+1 and constant; Lemma 2.7(4): the upper-right east end is a sink
EDGE: def:xk | source/paper.txt#lem-4.3-proof@L2284-L2285 | x_{k+1} = beta_0^R(k)^+ in the enumeration of the boundary vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.3#right-case-1b
KIND: step
TITLE: Right induction, new edge: at time eta_{k+1} the construction is in Case (1)(b) and adds lambda_{eta_{k+1}} = beta_0^R(k+1) from x_{k+1} to x_{k+2}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2290-L2296
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2290-L2296
CONTRACT_ID: paper.4_3_right_case_1b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: #lower-right M_{0,eta_{k+1}} = k+2 > k+1 = #lower-right M_{0,eta_{k+1}-1}
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: by checking the cases of Definition 2.3 one is in Case (1)(b), adding lambda_{eta_{k+1}} in the lower-right boundary which lies in {lambda_0} u beta_0^R, pointing from x_{k+1} to x_{k+2}, hence equal to beta_0^R(k+1); so tau_{k+1} = eta_{k+1} and lambda_{tau_{k+1}} = beta_0^R(k+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:2.3#case-1b, def:2.3#case-1a, def:2.3#case-2a, def:2.3#case-2b, lem:2.13.boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2291-L2293 | Lemma 2.7(1): the lower-right count increases at eta_{k+1}
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.3-proof@L2293-L2295 | Case (1)(b) adds the edge
EDGE: def:2.3#case-1a | source/paper.txt#lem-4.3-proof@L2291-L2293 | case split
EDGE: def:2.3#case-2a | source/paper.txt#lem-4.3-proof@L2291-L2293 | case split
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.3-proof@L2291-L2293 | case split
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.3-proof@L2293-L2295 | the lower-right boundary of M_{0,j} is contained in {lambda_0} u beta_0^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.3#right-induction
KIND: step
TITLE: Induction for tau_k = eta_k and lambda_{tau_k} = beta_0^R(k), k >= 0
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L2279-L2296
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2279-L2296
CONTRACT_ID: paper.4_3_right_induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 0; base case k = 0 clear
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: for all k >= 0, tau_k = eta_k = inf{n >= 0 : R(n) = -k} and lambda_{tau_k} = beta_0^R(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#right-sink, lem:4.3#right-case-1b, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#right-sink | source/paper.txt#lem-4.3-proof@L2280-L2290 | inductive step part 1
EDGE: lem:4.3#right-case-1b | source/paper.txt#lem-4.3-proof@L2290-L2296 | inductive step part 2
EDGE: def:tauK | source/paper.txt#lem-4.3-proof@L2279-L2281 | tau_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction packaged as one node (hypothesis discharged here).

NODE: lem:4.3
KIND: lemma
TITLE: Lemma 4.3: tau_{-k} = T_k, tau_k = inf{n >= 0 : R(n) = -k}, lambda_{tau_k} = beta_0^R(k), k >= 0
STATEMENT_SOURCE: source/paper.txt#lem-4.3@L2247-L2251
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L2264-L2296
CONTRACT_ID: paper.lemma_4_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); (H,T) the strict descending ladder process of L|[0,inf)
SOURCE_QUANTIFIERS: almost surely; for all k >= 0
SOURCE_CONCLUSION: tau_{-k} = T_k and tau_k = inf{n >= 0 : R(n) = -k} (4.3), and lambda_{tau_k} = beta_0^R(k) for all k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#finite, lem:4.3#left-induction, lem:4.3#right-induction, def:tauK, eq:4.2#tau-exists, def:ladderH, def:2.11#edge-enumeration
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#finite | source/paper.txt#lem-4.3-proof@L2264-L2268 | a.s. finiteness
EDGE: lem:4.3#left-induction | source/paper.txt#lem-4.3-proof@L2269-L2278 | tau_{-k} = T_k
EDGE: lem:4.3#right-induction | source/paper.txt#lem-4.3-proof@L2279-L2296 | tau_k = eta_k and lambda_{tau_k} = beta_0^R(k)
EDGE: def:tauK | source/paper.txt#lem-4.3@L2247-L2251 | tau_k
EDGE: eq:4.2#tau-exists | source/paper.txt#lem-4.3@L2247-L2251 | tau_k exist
EDGE: def:ladderH | source/paper.txt#lem-4.3@L2247-L2251 | T_k
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.3-proof@L2266-L2268 | {lambda_i}_{0<=i<=j} = E(M_{0,j})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (4.3) covered here. S4-P2 SOURCE_GAP lives in lem:4.3#left-case-2b.

NODE: lem:4.3#stopping-time
KIND: step
TITLE: tau_k, k in Z, are stopping times of Z|[0,inf) (T_k, and the hitting times of -k by R)
STATEMENT_SOURCE: source/paper.txt#lem-4.3-use@L2098-L2102
PROOF_SOURCE: source/paper.txt#lem-4.3-use@L2098-L2102
CONTRACT_ID: paper.4_3_stopping_time
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; tau_{-k} = T_k (first-passage ladder epoch of L), tau_k = hitting time of -k by R
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: tau_k is a stopping time with respect to the natural filtration of Z|[0,inf) (so the strong Markov property of Z applies at tau_k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, ext:strong-markov-walk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#lem-4.3-use@L2098-L2102 | stopping-time characterization of tau_k
EDGE: ext:strong-markov-walk | source/paper.txt#lem-4.3-use@L2098-L2102 | to be combined with the strong Markov property
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source says the characterization "combined with the strong Markov property" is used (L2098-2102 roadmap, and BG25 (5.3) replaced by Lemma 4.3, change (2)); the one-line claim that T_k and hitting times are stopping times is implicit.

NODE: bg25:lem5.2#stopping-time
KIND: step
TITLE: tau_k is a stopping time for Z (BG25 (5.3) replaced by Lemma 4.3)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2775
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2775
CONTRACT_ID: paper.bg25_5_2_stopping_time
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; tau_k as in (4.2)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: tau_k is a stopping time for Z|[0,inf); change (2) (L2316-2318): BG25 (5.3) -> Lemma 4.3, BG25 Prop 5.1 -> Prop 4.1, BG25 Lemma 3.8 [v2: Lemma 3.10; E-cand-1] -> Lemma 2.13, BG25 (5.2) -> (4.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#stopping-time, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#stopping-time | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): (5.3) replaced by Lemma 4.3
EDGE: def:tauK | source/paper.txt#thm-1.6-changes@L2307-L2311 | change (1): tau_k per (4.2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (2).

NODE: bg25:lem5.2#law-Mtau
KIND: step
TITLE: Strong Markov at tau_k: M_{tau_k,inf} has the same law as M_{0,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2775-L2777
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2775-L2777
CONTRACT_ID: paper.bg25_5_2_law_Mtau
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; tau_k a.s. finite stopping time; M_{tau_k,inf} determined by (Z(.+tau_k) - Z(tau_k))|[0,inf)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: M_{tau_k,inf} =d M_{0,inf} (and, by the same measurable functional, M-hat_{tau_k,inf} and M-hat'_{tau_k,inf} are the same functionals of the shifted walk as at 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#stopping-time, ext:strong-markov-walk, def:Weights.lawN, def:M0inf, eq:4.2#tau-exists
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#stopping-time | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2775 | tau_k stopping time
EDGE: ext:strong-markov-walk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2775-L2777 | the walk after tau_k is a fresh copy
EDGE: def:Weights.lawN | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2777 | law of Z restricted to [0,inf)
EDGE: def:M0inf | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2777 | M_{0,inf} built from Z restricted to [0,inf)
EDGE: eq:4.2#tau-exists | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2775 | tau_k finite
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: walk shifted at a random time; the shifted-measurable-functional point is S4-P10 (the maps at n are the same functions of (Z(n+.)-Z(n))|[0,inf)), SOURCE_GAP: S4-P10 stated only through "strong Markov".

NODE: bg25:lem5.2#law-hat
KIND: step
TITLE: M-hat_{tau_k,inf} has the law of the quadrant map (BG25 Prop 5.1 replaced by Prop 4.1; UIQBOT replaced by Def 3.1)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2778
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2778
CONTRACT_ID: paper.bg25_5_2_law_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: (M-hat_{tau_k,inf}, lambda_{tau_k}) has the law P-hat_(0,0) of the quadrant map: it is the same measurable functional of the shifted walk as (M-hat_{0,inf}, lambda_0), whose law is the quadrant law by Prop 4.1; change (1) of the proof of Thm 1.6 (L2307-2311): tau_k per (4.2), UIQBOT replaced by the quadrant map (Def 3.1), M-hat_{tau_k,inf} as defined in Section 4.1; change (2) (L2316-2318): BG25 (5.3) -> Lemma 4.3, BG25 Prop 5.1 -> Prop 4.1, BG25 Lemma 3.8 [v2: Lemma 3.10; E-cand-1] -> Lemma 2.13, BG25 (5.2) -> (4.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#law-Mtau, prop:4.1, def:hatMap, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#law-Mtau | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2777 | M_{tau_k,inf} (hence M-hat_{tau_k,inf}) has the law of M_{0,inf} in the walk functional sense
EDGE: prop:4.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2778 | change (2): BG25 Proposition 5.1 replaced by Proposition 4.1 (second statement at n = 0)
EDGE: def:hatMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2778 | M-hat_{tau_k,inf}
EDGE: def:3.1 | source/paper.txt#thm-1.6-changes@L2307-L2311 | change (1): quadrant map in place of UIQBOT
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Prop 4.1 is stated for deterministic n; the transfer to n = tau_k goes through strong Markov (S4-P10); recorded as the dependency on bg25:lem5.2#law-Mtau.

NODE: bg25:lem5.2#paths-k-ge-1
KIND: step
TITLE: k >= 1: every directed path in M_{0,inf} from x_k lies in M_{tau_k,inf} (beta^L_{tau_k} is leftmost to x_k with no incoming edges; it disconnects M_{0,inf} minus M_{tau_k,inf} from infinity)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2789
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2789
CONTRACT_ID: paper.bg25_5_2_paths_ge1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 1; beta^L_{tau_k} the path of missing edges on the boundary of M_{tau_k,inf} west of lambda_{tau_k}^- = x_k; P a directed path in M_{0,inf} from x_k
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: by Lemma 2.13 [replacing BG25 Lemma 3.10] beta^L_{tau_k} is the leftmost directed path in M_{-inf,inf} ending at x_k and its vertices have no incoming edges in M_{tau_k,inf}; so all edges of M_{0,inf} minus M_{tau_k,inf} incident to x_k point toward x_k, the first step of P goes from x_k into M_{tau_k,inf}, P never revisits beta^L_{tau_k}, and since beta^L_{tau_k} separates M_{0,inf} minus M_{tau_k,inf} from infinity, P stays in M_{tau_k,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, lem:2.13.submap, lem:2.7, def:betaL, prop:2.11.limit_properties, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): Lemma 3.8 (v2: 3.10) replaced by Lemma 2.13; beta^L_{tau_k} leftmost directed path to x_k
EDGE: lem:2.13.submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2783-L2786 | M_{tau_k,inf} as the submap of M_{-inf,inf} left of the path
EDGE: lem:2.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2783-L2786 | Lemma 2.7(4): lower-left boundary vertices are sources (no incoming edges)
EDGE: def:betaL | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2783 | beta^L_{tau_k}
EDGE: prop:2.11.limit_properties | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2786-L2789 | acyclic orientation, planarity
EDGE: def:tauK | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2783 | x_k = lambda_{tau_k}^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (2). S4 step table: vertices of beta^L without outgoing edges do not matter (only incoming edges used). The disconnection claim is planar topology (not a separate lemma in the source).

NODE: bg25:lem5.2#paths-k-le-neg1
KIND: step
TITLE: k <= -1: every directed path in M_{0,inf} from x_k lies in M_{tau_k,inf} (no edge of M_{0,tau_k-1} touches x_k; P cannot cross beta^R_{tau_k})
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2808
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2808
CONTRACT_ID: paper.bg25_5_2_paths_le_neg1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k <= -1; beta^R_{tau_k} the edges of the boundary of M_{tau_k,inf} east of lambda_{tau_k}^+; P a directed path in M_{0,inf} from x_k
SOURCE_QUANTIFIERS: k <= -1
SOURCE_CONCLUSION: beta^R_{tau_k} is the rightmost directed path from lambda_{tau_k}^+ (Lemma 2.13) so P cannot cross it; tau_k is the first time x_k is the initial vertex of lambda_n (4.2), x_k lies on the left boundary and has no incoming edges, so no non-missing edge of M_{0,tau_k-1} is incident to x_k; P visits x_k only once (acyclic) and reaching a non-missing edge of M_{0,tau_k-1} would require revisiting x_k or crossing beta^R_{tau_k}; every non-missing edge of M_{0,inf} not in M_{tau_k,inf} was added before tau_k; hence P lies in M_{tau_k,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, def:betaR, def:tauK, lem:2.7, def:2.11#edge-enumeration, lem:2.13.submap, prop:2.11.limit_properties
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): rightmost path beta^R_{tau_k} from lambda_{tau_k}^+
EDGE: def:betaR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2794 | beta^R_{tau_k}
EDGE: def:tauK | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): (5.2) replaced by (4.2)
EDGE: lem:2.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2797-L2803 | x_k lies on the left boundary and has no incoming edges
EDGE: lem:2.13.submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2803-L2808 | M_{tau_k,inf} vs M_{0,inf} edges
EDGE: prop:2.11.limit_properties | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2800-L2803 | acyclic orientation: P visits x_k once
EDGE: def:2.11#edge-enumeration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2797-L2800 | every non-missing edge is some lambda_i, so no edge added before tau_k has initial vertex x_k; likewise (L2806-L2807) every non-missing edge of M_{0,inf} outside M_{tau_k,inf} was added before tau_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper changes (2); (S4 step table: "lambda_{tau_k} is the rightmost out-edge of x_k"; with y >= 1 missing UR edges the cut is lambda_{tau_k} plus y edges; argument holds verbatim). The KMSW boundary identification and planarity step "reaching an edge of M_{0,tau_k-1} requires revisiting x_k or crossing beta^R" is asserted in BG25 without proof.

NODE: bg25:lem5.2#reachable-hat
KIND: step
TITLE: Every directed path from x_k lies in M-hat_{tau_k,inf} (the submap induced by vertices reachable from x_k)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817
CONTRACT_ID: paper.bg25_5_2_reachable_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; paths from x_k lie in M_{tau_k,inf}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: every directed path in M_{0,inf} from x_k lies in M-hat_{tau_k,inf} (BG25: M-hat is the induced submap of reachable vertices; here M-hat_{tau_k,inf} is defined in Section 4.1 and Lemma 4.2 gives the equivalence); the case k = 0 holds by definition
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#paths-k-ge-1, bg25:lem5.2#paths-k-le-neg1, lem:4.2#bg25-equivalence, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#paths-k-ge-1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2789 | case k >= 1
EDGE: bg25:lem5.2#paths-k-le-neg1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2808 | case k <= -1
EDGE: lem:4.2#bg25-equivalence | source/paper.txt#bg25-hat-def@L2169-L2171 | induced-by-reachable-vertices definition equals the Section 4.1 definition
EDGE: def:hatMap | source/paper.txt#thm-1.6-changes@L2307-L2311 | change (1): M-hat_{tau_k,inf} remains, defined in Section 4.1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (1). SOURCE_GAP: S4 step table (5.2 "M-hat induced by reachable vertices"): change (1) only says M-hat "remains"; its replacement by Lemma 4.2 is not stated at this point.

NODE: bg25:lem5.2
KIND: lemma
TITLE: BG25 Lemma 5.2 (adapted): M_{tau_k,inf} =d M_{0,inf}; M-hat_{tau_k,inf} =d quadrant map; every directed path from x_k lies in M-hat_{tau_k,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2@L2740-L2745
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2817
CONTRACT_ID: bg25.lem5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); tau_k as in (4.2); M-hat_{tau_k,inf} as defined three paragraphs above Prop 4.1 (changes (1),(2) of the proof of Thm 1.6)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: (1) M_{tau_k,inf} has the same law as M_{0,inf}; (2) M-hat_{tau_k,inf} has the same law as the quadrant map (Definition 3.1); (3) every directed path in M_{0,inf} started from x_k is contained in M-hat_{tau_k,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#stopping-time, bg25:lem5.2#law-Mtau, bg25:lem5.2#law-hat, bg25:lem5.2#paths-k-ge-1, bg25:lem5.2#paths-k-le-neg1, bg25:lem5.2#reachable-hat
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#stopping-time | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2775 | tau_k stopping time
EDGE: bg25:lem5.2#law-Mtau | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2775-L2777 | first law claim
EDGE: bg25:lem5.2#law-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2776-L2778 | second law claim
EDGE: bg25:lem5.2#paths-k-ge-1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2781-L2789 | directed paths, k >= 1
EDGE: bg25:lem5.2#paths-k-le-neg1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2808 | directed paths, k <= -1
EDGE: bg25:lem5.2#reachable-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2817 | directed paths inside M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec ID bg25:lem5.2: the paper uses it unrestated except for changes (1),(2) (L2307-2318). Statement as in BG25 with the changes applied; STATEMENT_SOURCE is the BG25 text, the adapted reading is in changes (1)/(2).

NODE: bg25:lem5.3#common-right-boundary
KIND: step
TITLE: Right boundaries of M-hat_{tau_l,inf}, l in [k,k'], agree up to finitely many edges: an infinite directed path beta^R_{tau_k,tau_k'} lies on all of them
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2832-L2840
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2832-L2840
CONTRACT_ID: paper.bg25_5_3_common_right
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k < k'; the KMSW procedure explores finitely many edges between tau_k and tau_k'
SOURCE_QUANTIFIERS: k < k' integers
SOURCE_CONCLUSION: the right boundaries of M_{tau_l,inf} (equivalently of M-hat_{tau_l,inf}), l in [k,k']∩Z, coincide except for finitely many edges; there is an infinite directed path beta^R_{tau_k,tau_k'} which is part of the right boundary of M-hat_{tau_l,inf} for every such l
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:tauK, def:2.9, lem:2.13.boundaries, bg25:lem5.2, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:tauK | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2832-L2835 | tau_l (change (3): (5.2) -> (4.2))
EDGE: def:2.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2832-L2835 | M_{tau_l,inf} as union of finite part and M_{tau_k',inf}
EDGE: lem:2.13.boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2835-L2840 | boundaries of M_{tau_l,inf} as limits
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2829-L2832 | M-hat_{tau_l,inf} and M_{tau_l,inf} right boundaries agree (paths inside M-hat)
EDGE: def:4.1#flags-and-boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2836-L2840 | M-hat shares its right boundary with M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (3). Carrier: right boundary of M_{tau_l,inf} vs M-hat; the identification uses def:4.1#flags-and-boundaries (the right boundary of M-hat_{n,inf} is that of M_{n,inf}).

NODE: bg25:lem5.3#cut-vertices-on-common-path
KIND: step
TITLE: Infinitely many cut vertices of M-hat_{tau_k,inf} lie on beta^R_{tau_k,tau_k'}: the ordered sequence {v_m}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2840-L2845
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2840-L2845
CONTRACT_ID: paper.bg25_5_3_cut_vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M-hat_{tau_k,inf} has the law of the quadrant map (bg25:lem5.2); the quadrant map has infinitely many cut vertices a.s. (Prop 3.3)
SOURCE_QUANTIFIERS: k < k'
SOURCE_CONCLUSION: a.s. infinitely many cut vertices of M-hat_{tau_k,inf} lie on the infinite common path beta^R_{tau_k,tau_k'} (the right boundary has infinitely many cut vertices and beta^R is a tail-coincident part of it); let {v_m}_{m in N} be their ordered sequence (witness choice)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.3, bg25:lem5.2, bg25:lem5.3#common-right-boundary, def:CutVertex
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3 | source/paper.txt#thm-1.6-changes@L2320-L2321 | change (3): BG25 Proposition 4.3 replaced by Proposition 3.3
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2829-L2831 | M-hat_{tau_k,inf} has the law of the quadrant map
EDGE: bg25:lem5.3#common-right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2840-L2843 | the common path
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2840-L2845 | cut vertex of M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (3). The step "infinitely many cut vertices lie on the common tail of the right boundary" (right boundary agrees up to finitely many edges) is stated in one sentence.

NODE: bg25:lem5.3#cut-in-all-l
KIND: step
TITLE: Each v_m is a cut vertex of M-hat_{tau_l,inf}, l in [k,k']: beta_{tau_l} cannot cross beta_{tau_k}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853
CONTRACT_ID: paper.bg25_5_3_cut_in_all
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta_{tau_l} per (4.1) (change (3): (5.1) -> (4.1)), the left boundary of M-hat_{tau_l,inf}
SOURCE_QUANTIFIERS: l in [k,k']
SOURCE_CONCLUSION: the leftmost directed paths beta_{tau_l} cannot cross beta_{tau_k}, so every cut vertex v_m of M-hat_{tau_k,inf} on beta^R_{tau_k,tau_k'} is also a cut vertex of M-hat_{tau_l,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:betaV, def:hatMap, bg25:lem5.3#cut-vertices-on-common-path, def:4.1#simple-boundary, bg25:lem5.3#common-right-boundary, def:CutVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#thm-1.6-changes@L2320-L2321 | change (3): (5.1) replaced by (4.1)
EDGE: def:hatMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | beta_{tau_l} is the left boundary of M-hat_{tau_l,inf}
EDGE: bg25:lem5.3#cut-vertices-on-common-path | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | the vertices v_m
EDGE: def:4.1#simple-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | left boundary is a simple curve
EDGE: bg25:lem5.3#common-right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2852-L2853 | v_m lies on the right boundary of every M-hat_{tau_l,inf}, l in [k,k']
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2852-L2853 | cut vertex = on both boundaries: v_m is on the right boundary (common path) and, since beta_{tau_l} cannot cross beta_{tau_k}, on the left boundary beta_{tau_l}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (3). Carrier: a leftmost path in M_{-inf,inf} versus a left boundary of M-hat; in the paper M-hat includes beta_n so beta_n is literally the left boundary.

NODE: bg25:lem5.3#finite-complement
KIND: step
TITLE: For each m only finitely many vertices of M-hat_{tau_l,inf} are not disconnected from x_l when v_m is removed
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861
CONTRACT_ID: paper.bg25_5_3_finite_complement
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_m a cut vertex of M-hat_{tau_l,inf}; every directed path from x_l lies in M-hat_{tau_l,inf} (bg25:lem5.2)
SOURCE_QUANTIFIERS: m; l
SOURCE_CONCLUSION: only finitely many vertices of M-hat_{tau_l,inf} are not separated from x_l by v_m; so only finitely many vertices of M_{0,inf} are reachable from x_l by a directed path avoiding v_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2, def:CutVertex, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2856 | all paths from x_l lie in M-hat_{tau_l,inf}
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2856-L2858 | cut vertex
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2856-L2858 | finite submap between the source and a cut vertex of the quadrant map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.3 "finitely many vertices of M-hat not disconnected from x_l by v_m"): not stated, holds; follows from Lemma 3.8 (finite beads between cut vertices), which neither BG25 (UIQBOT) nor the paper cites here.

NODE: bg25:lem5.3
KIND: lemma
TITLE: BG25 Lemma 5.3 (adapted): common cut vertices v_m that every long path from x_l, l in [k,k'], must visit
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3@L2824-L2828
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2829-L2863
CONTRACT_ID: bg25.lem5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); x_k as in Thm 1.6; changes (3) of the proof of Thm 1.6 (Prop 4.3 -> Prop 3.3, (5.2) -> (4.2), (5.1) -> (4.1))
SOURCE_QUANTIFIERS: k < k' integers; then exists the sequence {v_m}; for l in [k,k']; for any sequence of distinct wj reachable from x_l; for each m, for sufficiently large j
SOURCE_CONCLUSION: for k < k' there is a sequence of distinct vertices {v_m}_{m in N} of M_{0,inf} such that for every l in [k,k'] and every sequence {w_j} of distinct vertices of M_{0,inf} each reachable by a directed path from x_l: for each m, for all sufficiently large j every directed path in M_{0,inf} from x_l to w_j visits v_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.3#common-right-boundary, bg25:lem5.3#cut-vertices-on-common-path, bg25:lem5.3#cut-in-all-l, bg25:lem5.3#finite-complement, bg25:lem5.2
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.3#common-right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2832-L2840 | common boundary path
EDGE: bg25:lem5.3#cut-vertices-on-common-path | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2840-L2845 | choice of v_m
EDGE: bg25:lem5.3#cut-in-all-l | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2853 | v_m cut vertices for all l
EDGE: bg25:lem5.3#finite-complement | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2853-L2861 | finitely many vertices escape v_m
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2829-L2831 | M-hat_{tau_k,inf} quadrant law; paths in M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec ID bg25:lem5.3; paper uses it unrestated except for change (3). The "sufficiently large j" conclusion (w_j not among the finitely many escaping vertices) is the last two sentences L2858-2863.

NODE: thm:1.6#choose-z
KIND: step
TITLE: Choice of the vertex z = z(K) among the v_m (Lemma 5.3 with -K, K in place of k, k')
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2865-L2871
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2865-L2871
CONTRACT_ID: paper.thm_1_6_choose_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; K in N
SOURCE_QUANTIFIERS: K in N
SOURCE_CONCLUSION: there is a vertex z = z(K) of M_{0,inf} such that for every k in [-K,K] and every sequence {w_j} of distinct vertices reachable from x_k, for all sufficiently large j every directed path from x_k to w_j visits z; z is taken to be one of the v_m of Lemma 5.3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.3
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2865-L2871 | Lemma 5.3 with -K and K in place of k and k' (unchanged except change (3))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Witness choice.

NODE: thm:1.6#finite-distances
KIND: step
TITLE: XDP_{M_{0,inf}}(x_k, z) and XDP(z, w) are finite: z is reachable from x_k
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.6@L2303-L2323
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873
CONTRACT_ID: paper.thm_1_6_finite_distances
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; k in [-K,K]; z = z(K)
SOURCE_QUANTIFIERS: k in [-K,K]
SOURCE_CONCLUSION: z is reachable from every x_k, k in [-K,K], by a directed path, so XDP(x_k,z) is finite (in a locally finite acyclic map the longest/shortest directed path lengths between reachable vertices are finite); needed since the Busemann property (1.12) requires both sides finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#choose-z, prop:2.11.limit_properties, def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#choose-z | source/paper.txt#thm-1.6-changes@L2323-L2323 | z is visited by all long paths from x_k, in particular reachable
EDGE: prop:2.11.limit_properties | source/paper.txt#thm-1.6-changes@L2323-L2323 | acyclic locally finite map
EDGE: def:XDPKind.dist | source/paper.txt#thm-1.6-changes@L2323-L2323 | XDP distance
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (Thm 1.4 proof (5.4)): finiteness of XDP(x_k,z) is not stated in BG25 or the paper (AUTO-5 requires finiteness in the Busemann predicate); holds in a locally finite acyclic map. The edge locator is the change (4) line where (1.2) is replaced by (1.12).

NODE: thm:1.6#define-X
KIND: step
TITLE: Definition (5.4): X(k) := XDP(x_k,z) - XDP(x_0,z), k in [-K,K]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873
CONTRACT_ID: paper.thm_1_6_define_X
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; K in N; z = z(K)
SOURCE_QUANTIFIERS: K in N; k in [-K,K]
SOURCE_CONCLUSION: the function X(k) := XDP_{M_{0,inf}}(x_k,z) - XDP_{M_{0,inf}}(x_0,z) is defined on [-K,K] and X(0) = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#choose-z, thm:1.6#finite-distances, def:XDPKind.dist, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#choose-z | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | the vertex z
EDGE: thm:1.6#finite-distances | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | finite values
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | XDP distance
EDGE: def:xk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | x_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.6#property
KIND: step
TITLE: X from (5.4) satisfies the Busemann property (1.12) for all k, k' in [-K,K]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2874-L2883
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2874-L2883
CONTRACT_ID: paper.thm_1_6_property
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; K in N; {w_j} any sequence of distinct vertices reachable from x_k or x_k'
SOURCE_QUANTIFIERS: k,k' in [-K,K]; for all sufficiently large j
SOURCE_CONCLUSION: for each sufficiently large j every XDP geodesic from x_k to w_j visits z, hence XDP(x_k,w_j) = XDP(x_k,z) + XDP(z,w_j), likewise for k'; subtracting gives X(k') - X(k) = XDP(x_k',w_j) - XDP(x_k,w_j), which is (1.12) (change (4): BG25 (1.2) -> (1.12))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#define-X, bg25:lem5.3, def:IsBusemann, def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#define-X | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2871-L2873 | the function X
EDGE: bg25:lem5.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2874-L2880 | every path from x_k to w_j visits z for large j
EDGE: def:IsBusemann | source/paper.txt#thm-1.6-changes@L2323-L2323 | change (4): the defining property is (1.12) of Def 1.5
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2876-L2880 | additivity of XDP through z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (4). Additivity XDP(x,w) = XDP(x,z) + XDP(z,w) when every path from x to w passes through z: BG25 states it in one line.

NODE: thm:1.6#uniqueness
KIND: step
TITLE: At most one function with X(0) = 0 satisfying (1.12) for k, k' in [-K,K]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884
CONTRACT_ID: paper.thm_1_6_uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; K in N
SOURCE_QUANTIFIERS: K in N
SOURCE_CONCLUSION: there is at most one function X on [-K,K] with X(0) = 0 and (1.12) for k, k' in [-K,K]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsBusemann, thm:1.6#common-sequence
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBusemann | source/paper.txt#thm-1.6-changes@L2323-L2323 | change (4): (1.12) in place of (1.2); uniqueness from (1.12) with k = 0
EDGE: thm:1.6#common-sequence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884 | uniqueness is over admissible sequences of Definition 1.5(1); at least one must exist for (1.12) to determine X(k) - X(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "It is clear that"; one line.

NODE: thm:1.6#all-K
KIND: step
TITLE: Passing K -> infinity: the functions on [-K,K] are consistent by uniqueness, giving X : Z -> Z
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888
CONTRACT_ID: paper.thm_1_6_all_K
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; the family of functions X_K, K in N
SOURCE_QUANTIFIERS: K in N
SOURCE_CONCLUSION: since a function with the required property exists on [-K,K] for every K and is unique, the restrictions are compatible and define the Busemann function X on Z, which exists in the sense of Definition 1.5
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#property, thm:1.6#uniqueness, thm:1.6#common-sequence, def:BusemannExists, def:BusemannAlong
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2874-L2883 | existence on each [-K,K]
EDGE: thm:1.6#uniqueness | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884 | compatibility of the X_K
EDGE: def:BusemannExists | source/paper.txt#thm-1.6-changes@L2323-L2323 | the conclusion is Busemann existence
EDGE: def:BusemannAlong | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888 | X along {x_k}, k in Z
EDGE: thm:1.6#common-sequence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888 | clause (1) of Definition 1.5 for K = Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit/union step: a family indexed by K is glued; a.s. event is the intersection over K of the good events (countable).

NODE: thm:1.6#proof
KIND: step
TITLE: Proof of Theorem 1.6: verbatim as [BG25, Thm 1.4 in Section 5.2] with changes (1)-(4)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.6@L2303-L2323
PROOF_SOURCE: source/paper.txt#proof-thm-1.6@L2303-L2323
CONTRACT_ID: paper.thm_1_6_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; {x_k} boundary vertices of M_{0,inf}; Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the Busemann function X : Z -> Z of M_{0,inf} along {x_k}_{k in Z} exists in the sense of Definition 1.5
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2, bg25:lem5.3, thm:1.6#all-K, prop:4.1, prop:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2 | source/paper.txt#proof-thm-1.6@L2307-L2318 | changes (1),(2): BG25 Lemma 5.2 with (4.2), the quadrant map, Lemma 4.3, Prop 4.1, Lemma 2.13
EDGE: bg25:lem5.3 | source/paper.txt#proof-thm-1.6@L2320-L2321 | change (3): BG25 Lemma 5.3 with Prop 3.3, (4.2), (4.1)
EDGE: thm:1.6#all-K | source/paper.txt#proof-thm-1.6@L2323-L2323 | change (4): the BG25 proof of Thm 1.4 with (1.12) in place of (1.2)
EDGE: prop:4.1 | source/paper.txt#proof-thm-1.6@L2295-L2302 | the paragraph before the proof names Propositions 3.3 and 4.1 as the two main ingredients
EDGE: prop:3.3 | source/paper.txt#proof-thm-1.6@L2295-L2302 | the paragraph before the proof names Propositions 3.3 and 4.1 as the two main ingredients
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D). thm:1.6 in slice A has DEPS thm:1.6#proof. Changes (1)-(4) at L2307-2323 are distributed over bg25:lem5.2, bg25:lem5.3 and thm:1.6#property (change (4)). Typo/numbering: "[BG25, Lemma 3.8]" is v1 numbering = v2 Lemma 3.10 (E-cand-1).

NODE: lem:4.4#unique-in-hat
KIND: step
TITLE: Unique q-most XDP geodesic from x_k to infinity in M-hat_{tau_k,inf} (BG25 Lemma 4.6 replaced by the q-most case of Lemma 3.6)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2896-L2900
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2896-L2900
CONTRACT_ID: paper.4_4_unique_in_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; M-hat_{tau_k,inf} has the quadrant law (bg25:lem5.2); changes (1)-(4) of the proof of Lemma 4.4
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: there is a unique q-most XDP geodesic P^q_{x_k} from x_k to infinity in M-hat_{tau_k,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.6, bg25:lem5.2, def:IsQMostGeodesic, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.6 | source/paper.txt#lem-4.4-proof@L2360-L2361 | change (4): BG25 Lemma 4.6 replaced by the q-most case of Lemma 3.6
EDGE: bg25:lem5.2 | source/paper.txt#lem-4.4-proof@L2357-L2359 | change (3): Lemmas 5.2, 5.3 unchanged (Lemma 5.2 adapted as in the proof of Thm 1.6)
EDGE: def:IsQMostGeodesic | source/paper.txt#lem-4.4-proof@L2342-L2345 | q-most geodesic (Def 3.5)
EDGE: def:hatMap | source/paper.txt#lem-4.4-proof@L2353-L2356 | M-hat_{tau_k,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper changes (1),(2),(4): (4.2); quadrant map (Def 3.1); Lemma 3.6 q-most case.

NODE: lem:4.4#unique-in-M0inf
KIND: step
TITLE: The geodesic of M-hat_{tau_k,inf} is the unique q-most XDP geodesic from x_k in M_{0,inf} (all directed paths from x_k lie in M-hat)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2900-L2903
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2900-L2903
CONTRACT_ID: paper.4_4_unique_in_M0inf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: since every directed path from x_k to infinity in M_{0,inf} lies in M-hat_{tau_k,inf} (bg25:lem5.2), P^q_{x_k} is the unique q-most XDP geodesic from x_k to infinity in M_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#unique-in-hat, bg25:lem5.2, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#unique-in-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2896-L2900 | geodesic in M-hat
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2900-L2903 | every directed path from x_k lies in M-hat_{tau_k,inf}
EDGE: def:IsQMostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2900-L2903 | q-most notion relative to the ambient map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.4 "unique leftmost XDP geodesic in M-hat -> in M_{0,inf}"): the comparison "left/right of P inside M-hat equals that in M_{0,inf} since all geodesics lie in M-hat" is tacit.

NODE: lem:4.4#visit-cut-vertices
KIND: step
TITLE: Both P^q_{x_k} and P^q_{x_k'} visit v_m for every m (Lemma 5.3 applied to w_j = path vertices)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2908
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2908
CONTRACT_ID: paper.4_4_visit_cut_vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k, k' in Z; {v_m} the sequence of Lemma 5.3 for x_k, x_k'
SOURCE_QUANTIFIERS: k,k' in Z; m in N
SOURCE_CONCLUSION: each of P^q_{x_k}, P^q_{x_k'} visits v_m for every m; in particular they have a common vertex
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.3, lem:4.4#unique-in-M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2907 | sequence {v_m} for x_k and x_k'; paths to w_j visit v_m
EDGE: lem:4.4#unique-in-M0inf | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2906 | the q-most geodesics P^q_{x_k} from x_k to infinity in M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The step that an infinite geodesic visits each v_m follows from "for large j every directed path to w_j visits v_m" with w_j = P(j) (the initial segments are directed paths); unstated but immediate.

NODE: lem:4.4#suffix-property
KIND: step
TITLE: Suffix property: after the first common vertex the q-most geodesics coincide (a suffix of the q-most geodesic from x is the q-most geodesic from any vertex on it)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2908-L2910
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2908-L2910
CONTRACT_ID: paper.4_4_suffix_property
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k,k' in Z
SOURCE_CONCLUSION: P^q_{x_k} and P^q_{x_k'} coincide after the first time they meet, by uniqueness of q-most XDP geodesics
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#unique-in-M0inf, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#unique-in-M0inf | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2908-L2910 | uniqueness of q-most geodesics from a vertex
EDGE: def:IsQMostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2908-L2910 | q-most geodesic definition; concatenation of geodesics through a common vertex is a geodesic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P9(ii): BG25 concludes coincidence from uniqueness; it needs that a suffix of the q-most geodesic from x is the q-most geodesic from any vertex v on it (otherwise a more extreme geodesic from v concatenated to the prefix gives a more extreme geodesic from x; concatenation through a common vertex is a geodesic for LDP and SDP).

NODE: lem:4.4#coalescence
KIND: step
TITLE: Coalescence: there exist theta_k, theta_k' in Z>=0 with P^q_{x_k}(t+theta_k) = P^q_{x_k'}(t+theta_k') for all t >= 1
STATEMENT_SOURCE: source/paper.txt#lem-4.4@L2342-L2345
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2910
CONTRACT_ID: paper.4_4_coalescence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k,k' in Z; there exist theta_k, theta_k'
SOURCE_CONCLUSION: from a common vertex w = P^q_{x_k}(theta_k) = P^q_{x_k'}(theta_k') onward the geodesics coincide
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#visit-cut-vertices, lem:4.4#suffix-property
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#visit-cut-vertices | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2904-L2908 | a common vertex exists
EDGE: lem:4.4#suffix-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.4-proof@L2908-L2910 | the geodesics then coincide
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-P9(i): the pair (theta_k, theta_k') depends on (k,k') (the statement writes it with k only).

NODE: lem:4.4
KIND: lemma
TITLE: Lemma 4.4 ([BG25, Lemma 5.4]): unique q-most XDP geodesics P^q_{x_k} from x_k to infinity in M_{0,inf}, and they coalesce
STATEMENT_SOURCE: source/paper.txt#lem-4.4@L2342-L2345
PROOF_SOURCE: source/paper.txt#lem-4.4-proof@L2350-L2360
CONTRACT_ID: paper.lemma_4_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (q-most = leftmost or rightmost); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; for each k in Z; for any k,k' in Z there exist theta_k, theta_k'
SOURCE_CONCLUSION: almost surely, for each k in Z there exists a unique q-most XDP geodesic P^q_{x_k} in M_{0,inf} from x_k to infinity, and for any k,k' in Z there exist theta_k, theta_k' in Z>=0 with P^q_{x_k}(t+theta_k) = P^q_{x_k'}(t+theta_k') for every t in Z>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#unique-in-M0inf, lem:4.4#coalescence, lem:3.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#unique-in-M0inf | source/paper.txt#lem-4.4-proof@L2350-L2360 | existence and uniqueness
EDGE: lem:4.4#coalescence | source/paper.txt#lem-4.4-proof@L2350-L2360 | coalescence
EDGE: lem:3.6 | source/paper.txt#lem-4.4-proof@L2360-L2361 | change (4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof verbatim as [BG25, Lemma 5.4] with changes (1)-(4) (L2350-2360); the q-most generalization is explained at L2326-2341. Quantifier: a.s. for all k simultaneously (S4).

NODE: eq:4.4#smallest-numbers
KIND: step
TITLE: The smallest numbers theta_k^-, theta_k >= 0 with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k) exist
STATEMENT_SOURCE: source/paper.txt#eq-4.4@L2457-L2468
PROOF_SOURCE: source/paper.txt#eq-4.4@L2457-L2468
CONTRACT_ID: paper.4_4_smallest_numbers
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in {L,R}; k in Z; Lemma 4.4 for x_{k-1}, x_k
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: there exist smallest theta_k^-, theta_k in Z>=0 with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k) for all t in Z>=1 (4.4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#eq-4.4@L2457-L2468 | "Such numbers exist by Lemma 4.4"
EDGE: def:IsQMostGeodesic | source/paper.txt#eq-4.4@L2457-L2468 | geodesics P^q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P9(iii): valid pairs are {(a_0+s, b_0+s) : s >= 0} (a directed path in an acyclic map has distinct vertices so the shift is unique), so a componentwise minimal pair exists (the number of edges to the first common vertex); Lemma 4.4 gives only existence of some pair.

NODE: def:thetaX
KIND: definition
TITLE: theta_k, theta_k^- (4.4): smallest numbers with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k)
STATEMENT_SOURCE: source/paper.txt#eq-4.4@L2457-L2468
PROOF_SOURCE: -
CONTRACT_ID: paper.thetaX
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: q in {L,R} (left : Bool); XDP in {LDP, SDP}; k in Z; P^q_{x_k}, k in Z, the q-most XDP geodesics of Lemma 4.4
SOURCE_QUANTIFIERS: k in Z; t in Z>=1
SOURCE_CONCLUSION: theta_k^-, theta_k in Z>=0 are the smallest numbers such that P^q_{x_{k-1}}(t + theta_k^-) = P^q_{x_k}(t + theta_k) for all t in Z>=1 (4.4)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/thetaX.lean
FROZEN_DECL: BipolarBusemann.thetaX
FROZEN_ANCHOR_ID: def.thetaX.v2
FROZEN_ABI_SHA256: c1099907620275d3051d19d4292a19e022b6b407b9b2a0f0e36ce7e4ded09f5e
DEPS: lem:4.4, eq:4.4#smallest-numbers, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#eq-4.4@L2457-L2468 | the geodesics P^q_{x_k} and their coalescence
EDGE: eq:4.4#smallest-numbers | source/paper.txt#eq-4.4@L2457-L2468 | existence of the smallest pair
EDGE: def:IsQMostGeodesic | source/paper.txt#eq-4.4@L2457-L2468 | q-most geodesic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Display (4.4) is covered by this node. Frozen as the pair (theta_k^-, theta_k) via coalescence?.

NODE: def:4.5#maps
KIND: definition
TITLE: M-ring^{L,q}_{x_k,inf}, M-ring^{R,q}_{x_k,inf}: submaps of M_{0,inf} left/right of the q-most XDP geodesic P^q_{x_k}, including P^q_{x_k}
STATEMENT_SOURCE: source/paper.txt#lem-4.5@L2409-L2413
PROOF_SOURCE: -
CONTRACT_ID: paper.4_5_maps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k in Z; P^q_{x_k} of Lemma 4.4
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: M-ring^{L,q}_{x_k,inf} (resp. M-ring^{R,q}_{x_k,inf}) is the submap of M_{0,inf} lying to the left (resp. right) of P^q_{x_k} including the vertices and edges lying on P^q_{x_k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, def:M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#lem-4.5@L2409-L2413 | the geodesic P^q_{x_k}
EDGE: def:M0inf | source/paper.txt#lem-4.5@L2409-L2413 | the ambient map M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a frozen anchor (no manifest entry in the D slice); the Lemma 4.5 statement defines it. Replaces [BG25, Lemma 5.5, M-ring^L_{x_k,inf}] (L2414-2416).

NODE: lem:4.5#past-future-independence
KIND: step
TITLE: M_{0,tau_k} and M_{tau_k,inf} are independent (strong Markov at tau_k; BG25 Definition 3.3 replaced by Definition 2.3)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2952-L2956
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2952-L2956
CONTRACT_ID: paper.4_5_past_future
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; tau_k a stopping time (change (2): (5.3) -> Lemma 4.3); M_{0,tau_k} the finite map built from Z|[0,tau_k] by Definition 2.3
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: M_{0,tau_k} (determined by Z|[0,tau_k]) and M_{tau_k,inf} (determined by (Z(.+tau_k) - Z(tau_k))|[0,inf)) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#stopping-time, ext:strong-markov-walk, def:2.3#init
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#stopping-time | source/paper.txt#lem-4.5-proof@L2445-L2448 | change (2): (5.3) replaced by Lemma 4.3 (tau_k stopping time)
EDGE: ext:strong-markov-walk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2953-L2956 | strong Markov at tau_k: past and future independent
EDGE: def:2.3#init | source/paper.txt#lem-4.5-proof@L2445-L2446 | change (1): Definition 3.3 replaced by Definition 2.3 (the finite KMSW map M_{0,tau_k})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper changes (1),(2).

NODE: lem:4.5#pair-independence
KIND: step
TITLE: (M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) are independent with joint law not depending on k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2956-L2963
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2956-L2963
CONTRACT_ID: paper.4_5_pair_independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; M-hat_{tau_k,inf}, M-hat'_{tau_k,inf} as defined in Section 4.1
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: the maps M-hat_{tau_k,inf} and M-hat'_{tau_k,inf} are independent and their joint law does not depend on k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1, bg25:lem5.2#law-Mtau, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1 | source/paper.txt#lem-4.5-proof@L2450-L2455 | change (4): BG25 Proposition 5.1 replaced by Proposition 4.1 (independence of the pair at n = 0)
EDGE: bg25:lem5.2#law-Mtau | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2956-L2960 | transfer from n = 0 to tau_k via the shifted walk
EDGE: def:hatMap | source/paper.txt#lem-4.5-proof@L2448-L2450 | change (3): the maps are defined in Section 4.1
EDGE: def:hatMap_prime | source/paper.txt#lem-4.5-proof@L2448-L2450 | change (3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P10 the transfer of Prop 4.1 from fixed n to the random time tau_k uses that the pair at tau_k is the same measurable functional of the shifted walk; "By Proposition 5.1 and Lemma 5.2" only.

NODE: lem:4.5#triple-independence
KIND: step
TITLE: (M_{0,tau_k}, M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) is independent
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969
CONTRACT_ID: paper.4_5_triple
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; M-hat_{tau_k,inf} and M-hat'_{tau_k,inf} are a.s. determined by M_{tau_k,inf}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: the triple (M_{0,tau_k}, M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) is independent: M_{0,tau_k} is independent of M_{tau_k,inf}, of which the other two are a.s. functions
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#past-future-independence, lem:4.5#pair-independence, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#past-future-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969 | M_{0,tau_k} independent of M_{tau_k,inf}
EDGE: lem:4.5#pair-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969 | the pair is independent
EDGE: def:hatMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969 | M-hat a.s. determined by M_{tau_k,inf}
EDGE: def:hatMap_prime | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2960-L2969 | M-hat' a.s. determined by M_{tau_k,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability/independence claim: functions of a block independent of M_{0,tau_k}.

NODE: lem:4.5#four-tuple
KIND: step
TITLE: Four-tuple (M_{0,tau_k}, M-hat^{L,q}_{tau_k,inf}, M-hat^{R,q}_{tau_k,inf}, M-hat'_{tau_k,inf}) is independent; laws of the last three do not depend on k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2970-L2988
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2970-L2988
CONTRACT_ID: paper.4_5_four_tuple
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k in Z; P^q_{x_k} is the q-most geodesic from x_k in M-hat_{tau_k,inf} (bg25:lem5.2, Lemma 4.4)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: applying the q-most case of Prop 3.7 to M-hat_{tau_k,inf} (quadrant law), the sub-maps M-hat^L and M-hat^R of M-hat_{tau_k,inf} left/right of P^q_{x_k} are independent; combined with the triple independence the 4-tuple is independent; the laws of M-hat^L, M-hat^R and M-hat' do not depend on k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.7, def:qSideMap, lem:4.5#triple-independence, bg25:lem5.2, lem:4.4
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.7 | source/paper.txt#lem-4.5-proof@L2454-L2456 | change (5): BG25 Proposition 4.7 replaced by the q-most case of Proposition 3.7
EDGE: def:qSideMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2970-L2978 | the sides M-hat^L, M-hat^R of the quadrant map
EDGE: lem:4.5#triple-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2978-L2982 | independence of the triple
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2970-L2973 | P_{x_k} is the geodesic in M-hat_{tau_k,inf}; law of M-hat_{tau_k,inf} is the quadrant law
EDGE: lem:4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2970-L2972 | the q-most geodesic from x_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (5), plus the structural note that M-hat^{L,R}_{tau_k} are functions of M-hat_{tau_k,inf} and independent of M_{0,tau_k},M-hat' by the triple independence.

NODE: lem:4.5#case-k-ge-0
KIND: step
TITLE: k >= 0: M-ring^R_{x_k} = M-hat^R_{tau_k}; M-ring^L_{x_k} is obtained by gluing M_{0,tau_k-1}, M-hat^L_{tau_k}, M-hat'_{tau_k} along boundaries
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L3003
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L3003
CONTRACT_ID: paper.4_5_case_ge0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k >= 0
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: M-ring^{R,q}_{x_k,inf} equals M-hat^{R,q}_{tau_k,inf}; M-ring^{L,q}_{x_k,inf} is obtained from M_{0,tau_k-1} (M_{0,tau_k} minus the edge (x_k,x_{k+1})) by identifying M_{0,tau_k-1}, M-hat^L_{tau_k} and M-hat'_{tau_k} along their boundaries (upper boundary of M_{0,tau_k-1} with a segment of the left boundary of M-hat' from x_k; the right boundary of M-hat' with the left boundary of M-hat^L); hence by the 4-tuple independence and k-independence of the law of M-hat^R, M-ring^L and M-ring^R are independent and M-ring^{R}_{x_k} =d M-ring^R_{x_0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries, def:4.5#maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#four-tuple | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L3003 | independence and k-independence of the pieces
EDGE: lem:4.3 | source/paper.txt#lem-4.5-proof@L2447-L2448 | change (2): (5.3) replaced by Lemma 4.3 (lambda_{tau_k} = beta_0^R(k) for k >= 0)
EDGE: def:2.3#init | source/paper.txt#lem-4.5-proof@L2445-L2446 | change (1): Definition 2.3, M_{0,tau_k-1}
EDGE: def:2.9#identification | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2992-L3003 | gluing along boundaries
EDGE: def:4.1#flags-and-boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2996-L3003 | boundaries of M-hat' and M-hat (left/right boundaries)
EDGE: def:4.5#maps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L2991 | the maps M-ring^R_{x_k,inf} and M-ring^L_{x_k,inf} being identified
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-Q1 / step table (5.5 k >= 0): the gluing is a deterministic measurable map; the flag convention (upper-left edges non-missing in the glue, missing in M-hat') is not stated. Carrier changes: map pieces (walk-built, finite) -> infinite glued map.

NODE: lem:4.5#case-k-le-0
KIND: step
TITLE: k <= 0: M-ring^L_{x_k} is the gluing of M-hat'_{tau_k} and M-hat^L_{tau_k}; M-ring^R_{x_k} is obtained from M_{0,tau_k} and M-hat^R_{tau_k}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010
CONTRACT_ID: paper.4_5_case_le0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k <= 0
SOURCE_QUANTIFIERS: k <= 0
SOURCE_CONCLUSION: M-ring^{L,q}_{x_k,inf} is obtained by identifying the right boundary of M-hat'_{tau_k,inf} with the left boundary of M-hat^L_{tau_k,inf}; M-ring^{R,q}_{x_k,inf} is obtained by identifying the upper boundary of M_{0,tau_k} with a segment of the right boundary of M-hat^R_{tau_k,inf} started at x_k; hence independence and M-ring^L_{x_k} =d M-ring^L_{x_0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries, def:4.5#maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#four-tuple | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | independence and k-independence of the pieces
EDGE: lem:4.3 | source/paper.txt#lem-4.5-proof@L2447-L2448 | change (2)
EDGE: def:2.3#init | source/paper.txt#lem-4.5-proof@L2445-L2446 | change (1)
EDGE: def:2.9#identification | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | gluing along boundaries
EDGE: def:4.1#flags-and-boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | boundaries of M-hat', M-hat
EDGE: def:4.5#maps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3006 | the maps M-ring^L_{x_k,inf} and M-ring^R_{x_k,inf} being identified
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.5 k <= 0): the upper boundary of M_{0,tau_k} consists of lambda_{tau_k} plus y missing UR edges, glued to the first 1+y edges of {lambda_{tau_k}} u beta^R_{tau_k}: same argument, not written; flags as for k >= 0 (S4-Q1).

NODE: lem:4.5
KIND: lemma
TITLE: Lemma 4.5 ([BG25, Lemma 5.5]): M-ring^{L,q}_{x_k,inf} and M-ring^{R,q}_{x_k,inf} are independent; M-ring^R_{x_k} =d M-ring^R_{x_0} (k >= 0), M-ring^L_{x_k} =d M-ring^L_{x_0} (k <= 0)
STATEMENT_SOURCE: source/paper.txt#lem-4.5@L2409-L2413
PROOF_SOURCE: source/paper.txt#lem-4.5-proof@L2441-L2456
CONTRACT_ID: paper.lemma_4_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R}; XDP in {LDP, SDP}; the maps defined via P^q_{x_k} of Lemma 4.4
SOURCE_QUANTIFIERS: almost surely; for k in Z; for k >= 0 resp. k <= 0
SOURCE_CONCLUSION: for every k in Z, M-ring^{L,q}_{x_k,inf} and M-ring^{R,q}_{x_k,inf} are independent; if k >= 0 then M-ring^{R,q}_{x_k,inf} =d M-ring^{R,q}_{x_0,inf}, and if k <= 0 then M-ring^{L,q}_{x_k,inf} =d M-ring^{L,q}_{x_0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.5#maps, lem:4.5#case-k-ge-0, lem:4.5#case-k-le-0, lem:4.4
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.5#maps | source/paper.txt#lem-4.5@L2409-L2413 | the maps
EDGE: lem:4.5#case-k-ge-0 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L3003 | k >= 0
EDGE: lem:4.5#case-k-le-0 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | k <= 0
EDGE: lem:4.4 | source/paper.txt#lem-4.5@L2409-L2413 | the geodesic P^q_{x_k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof verbatim as [BG25, Lemma 5.5] with Lemma 4.4 changes plus (1)-(5) (L2441-2456). Quantifier audit (S4): =d only for the two stated combinations.

NODE: def:sliceG
KIND: definition
TITLE: Definition 4.6: q-most XDP geodesic slice G^q_k between P^q_{x_{k-1}}[1,theta_k^-] and P^q_{x_k}[1,theta_k]
STATEMENT_SOURCE: source/paper.txt#def-4.6@L2484-L2490
PROOF_SOURCE: -
CONTRACT_ID: paper.sliceG
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k in Z; P^q_{x_k}, theta_k^-, theta_k as in Lemma 4.4 and (4.4)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: G^q_k is the (directed) submap of M_{0,inf} consisting of the vertices, edges and faces of M_{0,inf} lying between P^q_{x_{k-1}}[1,theta_k^-] and P^q_{x_k}[1,theta_k], including the vertices and edges on these geodesic segments (unrooted class; external face on the left of the first edge of P^q_{x_{k-1}})
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/sliceG.lean
FROZEN_DECL: BipolarBusemann.sliceG
FROZEN_ANCHOR_ID: def.sliceG.v2
FROZEN_ABI_SHA256: 59ebc76a8921833a9a5dbaafa50da2ad5f1ed99122e38e7df0f513df67518361
DEPS: def:thetaX, lem:4.4, def:M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: def:thetaX | source/paper.txt#def-4.6@L2484-L2490 | theta_k^-, theta_k
EDGE: lem:4.4 | source/paper.txt#def-4.6@L2484-L2490 | geodesics P^q
EDGE: def:M0inf | source/paper.txt#def-4.6@L2484-L2490 | ambient map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Replaces [BG25, Lemma 5.6, G_k] (L2491-2493).

NODE: lem:4.7#slices-defined
KIND: step
TITLE: Almost surely all slices G^q_k, k in Z, are defined
STATEMENT_SOURCE: source/paper.txt#lem-4.7@L2495-L2497
PROOF_SOURCE: source/paper.txt#slice-numbers-exist@L2465-L2465
CONTRACT_ID: paper.4_7_slices_defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: a.s. for all k in Z the geodesics P^q_{x_{k-1}}, P^q_{x_k}, their coalescence data and the slice G^q_k exist
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, eq:4.4#smallest-numbers, def:sliceG
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#lem-4.7@L2495-L2497 | existence and coalescence of the geodesics
EDGE: eq:4.4#smallest-numbers | source/paper.txt#lem-4.7@L2495-L2497 | existence of the smallest pair
EDGE: def:sliceG | source/paper.txt#lem-4.7@L2495-L2497 | definition of the slice
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Anchor conjunct "a.s. all slices defined" (AU-M1-anchors F-D); implicit in the source ("Such numbers exist by Lemma 4.4").

NODE: lem:4.7#determined-by-sides
KIND: step
TITLE: {G_j}_{j<=k} is a.s. determined by M-ring^{L,q}_{x_k} and {G_j}_{j>=k+1} by M-ring^{R,q}_{x_k} (q-most geodesics do not cross)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030
CONTRACT_ID: paper.4_7_determined_by_sides
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: since q-most XDP geodesics cannot cross each other, G^q_j for j <= k lies in M-ring^L_{x_k} and G^q_j for j >= k+1 in M-ring^R_{x_k}, and are determined by them (distances and q-most geodesics are computed inside the side)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, def:4.5#maps, def:sliceG, lem:4.4#suffix-property
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030 | q-most geodesics, suffix coincidence
EDGE: def:4.5#maps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030 | the maps M-ring^L, M-ring^R
EDGE: def:sliceG | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030 | slices
EDGE: lem:4.4#suffix-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3030 | non-crossing of geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.6 "{G_j}_{j<=k} functions of M-ring^L, {G_j}_{j>=k+1} of M-ring^R"): non-crossing and the detour argument (distances/geodesics computed inside M-ring^R equal those in M_{0,inf}; P8) are not stated; BG25 says only "cannot cross each other".

NODE: lem:4.7#independence
KIND: step
TITLE: Independence of the whole family {G^q_k}_{k in Z}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3030-L3037
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3030-L3037
CONTRACT_ID: paper.4_7_independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: for every k the sequences {G_j}_{j<=k} and {G_j}_{j>=k+1} are independent (Lemma 4.5); since this holds for every k, the family {G_k}_{k in Z} is independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5, lem:4.7#determined-by-sides
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5 | source/paper.txt#lem-4.7-proof@L2498-L2499 | BG25 Lemma 5.5 replaced by Lemma 4.5: M-ring^L, M-ring^R independent
EDGE: lem:4.7#determined-by-sides | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3025-L3033 | the two sequences are functions of the two sides
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Infinite family independence from cut-wise independence for every k (S4: follows).

NODE: lem:4.7#stationarity
KIND: step
TITLE: Identical laws: G_k, k >= 1, all have the same law and G_k, k <= 0, all have the same law (G_k is determined by M-ring^L_{x_k} and by M-ring^R_{x_{k-1}} through a k-independent functional)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3037-L3052
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3037-L3052
CONTRACT_ID: paper.4_7_stationarity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: G_k is determined by each of M-ring^L_{x_k} and M-ring^R_{x_{k-1}} in a manner not depending on k; the stationarity of G_k follows from the stationarity part of Lemma 4.5 (M-ring^R_{x_k} =d M-ring^R_{x_0}, k >= 0, and M-ring^L_{x_k} =d M-ring^L_{x_0}, k <= 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5, def:sliceG, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5 | source/paper.txt#lem-4.7-proof@L2498-L2499 | BG25 Lemma 5.5 replaced by Lemma 4.5: stationarity part
EDGE: def:sliceG | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3037-L3045 | G_k as a functional of the sides
EDGE: def:xk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.6-proof@L3037-L3045 | the previous boundary vertex x_{k-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 step table (5.6 stationarity): x_{k-1} must be the previous boundary vertex with an outgoing edge (Remark 2.12) and a function of the boundary of M-ring^L_{x_k} (all out-edges of x_{k-1} lie left of P_{x_k}); not stated. Which of M-ring^L_{x_k} (k <= 0) / M-ring^R_{x_{k-1}} (k >= 1... ) supplies each case is also not spelled out.

NODE: lem:4.7
KIND: theorem
TITLE: Lemma 4.7 ([BG25, Lemma 5.6]): the q-most XDP geodesic slices G^q_k are independent; G^q_k, k >= 1 identically distributed; G^q_k, k <= 0 identically distributed
STATEMENT_SOURCE: source/paper.txt#lem-4.7@L2495-L2497
PROOF_SOURCE: source/paper.txt#lem-4.7-proof@L2498-L2499
CONTRACT_ID: paper.lemma_4_7
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: Weights W (asm:weights); XDP in {LDP, SDP}; q in {L,R} (left : Bool); the slices G^q_k of M_{0,inf} (Def 4.6)
SOURCE_QUANTIFIERS: XDP; q; all k in Z (family); k >= 1; k <= 0
SOURCE_CONCLUSION: almost surely all slices G^q_k, k in Z, are defined (anchor conjunct); the maps G^q_k, k in Z, are independent; the maps G^q_k, k >= 1, all have the same law as G^q_1; the maps G^q_k, k <= 0, all have the same law as G^q_0
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_4_7.lean
FROZEN_DECL: BipolarBusemann.lemma_4_7
FROZEN_ANCHOR_ID: thm.lemma_4_7.v2
FROZEN_ABI_SHA256: c3322215b0358fa983b9b516be9168b33a732158236e5aa7444dd7dc4c36e968
DEPS: lem:4.7#slices-defined, lem:4.7#independence, lem:4.7#stationarity, def:sliceG, asm:weights, lem:4.5
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#slices-defined | source/paper.txt#lem-4.7-proof@L2498-L2499 | conjunct 1
EDGE: lem:4.7#independence | source/paper.txt#lem-4.7-proof@L2498-L2499 | independence
EDGE: lem:4.7#stationarity | source/paper.txt#lem-4.7-proof@L2498-L2499 | identical laws
EDGE: def:sliceG | source/paper.txt#lem-4.7@L2495-L2497 | slices
EDGE: asm:weights | source/paper.txt#lem-4.7@L2495-L2497 | standing assumption
EDGE: lem:4.5 | source/paper.txt#lem-4.7-proof@L2498-L2499 | BG25 Lemma 5.5 replaced by Lemma 4.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Proof: verbatim as [BG25, Lemma 5.6] except Lemma 5.5 -> Lemma 4.5 (L2498-2499). KIND of the anchor in the table is theorem.

NODE: lem:4.8#common-vertex
KIND: step
TITLE: Choice of the common vertex w_0 and the common tail {w_j}_{j in N} of P^q_{x_k} and P^q_{x_{k-1}}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3061-L3064
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3061-L3064
CONTRACT_ID: paper.4_8_common_vertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; theta_k^-, theta_k as in (4.4); k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: w_0 is the terminal vertex of P^q_{x_k}(theta_k), equivalently of P^q_{x_{k-1}}(theta_k^-); {w_j}_{j in N} is the ordered sequence of vertices visited by P^q_{x_k} (equivalently P^q_{x_{k-1}}) after w_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:thetaX, lem:4.4
ROUTES: -
ROUTE_FOR: -
EDGE: def:thetaX | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3061-L3064 | theta_k^-, theta_k from (4.4)
EDGE: lem:4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3061-L3064 | the geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice.

NODE: lem:4.8#additivity
KIND: step
TITLE: XDP(x_k,w_j) = XDP(x_k,w_0) + XDP(w_0,w_j), and the same with x_{k-1}, since the paths are XDP geodesics
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3064-L3067
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3064-L3067
CONTRACT_ID: paper.4_8_additivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; j in N
SOURCE_QUANTIFIERS: k in Z; j in N
SOURCE_CONCLUSION: for each j in N, XDP_{M_{0,inf}}(x_k,w_j) = XDP(x_k,w_0) + XDP(w_0,w_j), and likewise with x_{k-1} in place of x_k; XDP(x_k,w_0) = theta_k and XDP(x_{k-1},w_0) = theta_k^- (the initial segments of the geodesics have length theta_k and theta_k^-)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8#common-vertex, def:IsQMostGeodesic, def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8#common-vertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3064-L3067 | w_0 and w_j
EDGE: def:IsQMostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3064-L3067 | XDP geodesics are geodesic on every segment (Def 3.5)
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3064-L3067 | XDP distance additivity along geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 audit: uses that infinite XDP geodesics are geodesic on every segment (Definition 3.5).

NODE: lem:4.8#difference
KIND: step
TITLE: XDP(x_k,w_j) - XDP(x_{k-1},w_j) = XDP(x_k,w_0) - XDP(x_{k-1},w_0) = theta_k - theta_k^-
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3067-L3070
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3067-L3070
CONTRACT_ID: paper.4_8_difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}
SOURCE_QUANTIFIERS: k in Z; j in N
SOURCE_CONCLUSION: for all j in N, XDP(x_k,w_j) - XDP(x_{k-1},w_j) = theta_k - theta_k^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8#additivity
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8#additivity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3066-L3070 | subtracting the two additivity relations
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.8
KIND: lemma
TITLE: Lemma 4.8 ([BG25, Lemma 5.7]): X(k) - X(k-1) = theta_k - theta_k^- for all k in Z (4.5)
STATEMENT_SOURCE: source/paper.txt#lem-4.8@L2501-L2504
PROOF_SOURCE: source/paper.txt#lem-4.8-proof@L2506-L2507
CONTRACT_ID: paper.lemma_4_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R}; XDP in {LDP, SDP}; theta_k, theta_k^- as in (4.4); X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: almost surely; for all k in Z
SOURCE_CONCLUSION: X(k) - X(k-1) = theta_k - theta_k^- for all k in Z (4.5)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8#common-vertex, lem:4.8#difference, thm:1.6, def:IsBusemann, def:thetaX
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8#common-vertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3061-L3064 | w_0 and w_j
EDGE: lem:4.8#difference | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.7-proof@L3067-L3070 | constant difference theta_k - theta_k^-
EDGE: thm:1.6 | source/paper.txt#lem-4.8-proof@L2506-L2507 | X is the Busemann function of Theorem 1.6; the change replaces the BG25 Thm 1.4 definition by Definition 1.5
EDGE: def:IsBusemann | source/paper.txt#lem-4.8-proof@L2506-L2507 | by the definition of X, X(k)-X(k-1) = lim XDP(x_k,w_j)-XDP(x_{k-1},w_j) for any admissible sequence w_j
EDGE: def:thetaX | source/paper.txt#lem-4.8@L2501-L2504 | theta_k, theta_k^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (4.5) covered here. Proof verbatim as [BG25, Lemma 5.7] except Definition 1.5 replaces the BG25 definition of X (L2506-2507). The sequence {w_j} of distinct vertices reached from x_k, x_{k-1} is admissible in Definition 1.5 (each w_j on the geodesics).

NODE: thm:1.7#increment-function-of-slice
KIND: step
TITLE: The increment X(k) - X(k-1) is a (measurable) function of the geodesic slice G^q_k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3073-L3076
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_increment_function
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q = L (only the leftmost case is needed for Thm 1.7); k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: by Lemma 4.8 the increment X(k) - X(k-1) = theta_k - theta_k^- , which is determined by the slice G^L_k (the lengths of the two boundary geodesic segments of G^L_k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8, def:sliceG, def:thetaX
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8 | source/paper.txt#proof-thm-1.7-i-iii@L2510-L2512 | change (1): BG25 Lemma 5.7 replaced by Lemma 4.8
EDGE: def:sliceG | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3073-L3076 | the slice G_k
EDGE: def:thetaX | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3073-L3076 | theta_k, theta_k^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP (new, no S4 ID): the claim "the increment is a function of G_k" requires that theta_k and theta_k^- are measurable functionals of the unrooted slice class G_k (the numbers of edges of its two boundary segments); BG25 and the paper state only the conclusion.

NODE: thm:1.7.i#proof
KIND: step
TITLE: Proof of Thm 1.7(i): independent increments (from Lemma 4.8 and Lemma 4.7, q = L)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_i_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: the increments {X(k) - X(k-1)}_{k in Z} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7#increment-function-of-slice, lem:4.7, thm:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7#increment-function-of-slice | source/paper.txt#proof-thm-1.7-i-iii@L2510-L2512 | each increment is a function of G^L_k
EDGE: lem:4.7 | source/paper.txt#proof-thm-1.7-i-iii@L2517-L2519 | change (3): BG25 Lemma 5.6 replaced by Lemma 4.7 (independence of the slices)
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-i-iii@L2513-L2516 | change (2): Theorem 1.4 replaced by Theorem 1.6 and the definition of X by Definition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D); thm:1.7.i in slice A has DEPS thm:1.7.i#proof. Changes (1)-(3) at L2509-2519.

NODE: thm:1.7.ii#proof
KIND: step
TITLE: Proof of Thm 1.7(ii): stationary increments (identical laws within k >= 1 and within k <= 0)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_ii_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: k >= 1; k <= 0
SOURCE_CONCLUSION: the increments {X(k) - X(k-1)}_{k>=1} all have the same distribution and the increments {X(k) - X(k-1)}_{k<=0} all have the same distribution
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7#increment-function-of-slice, lem:4.7, thm:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7#increment-function-of-slice | source/paper.txt#proof-thm-1.7-i-iii@L2510-L2512 | each increment is the same function of G^L_k
EDGE: lem:4.7 | source/paper.txt#proof-thm-1.7-i-iii@L2517-L2519 | change (3): identical laws of G^L_k for k >= 1 resp. k <= 0
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-i-iii@L2513-L2516 | change (2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D). The increment functional is the same for all k (the function of the slice is k-independent); stated implicitly by "follow from Lemma 5.6".

NODE: thm:1.7.iii#edge
KIND: step
TITLE: For k >= 1 the directed edge (x_{k-1},x_k) belongs to M_{0,inf} (x_0 -> x_1 is lambda_0, x_{k-1} -> x_k is beta_0^R(k-1))
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080
CONTRACT_ID: paper.thm_1_7_iii_edge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; k >= 1
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: for k >= 1 the directed edge from x_{k-1} to x_k is a (non-missing) edge of M_{0,inf}: it is lambda_0 for k = 1 and beta_0^R(k-1) = lambda_{tau_{k-1}} otherwise
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, lem:2.13.submap, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519 | lambda_{tau_k} = beta_0^R(k), k >= 0
EDGE: lem:2.13.submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080 | edges on {lambda_0} u beta_0^R are edges of M_{0,inf}
EDGE: def:xk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080 | x_k enumeration
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 audit: (iii) holds only for k >= 1 because x_{k-1} -> x_k is non-missing only then.

NODE: thm:1.7.iii#proof
KIND: step
TITLE: Proof of Thm 1.7(iii): bounds on the increments for k >= 1 via (5.7) and the edge (x_{k-1},x_k)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_iii_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: LDP: X(k) - X(k-1) <= -1 for all k >= 1; SDP: X(k) - X(k-1) >= -1 for all k >= 1; from X(k) - X(k-1) = XDP(x_k,w) - XDP(x_{k-1},w) for some w (5.7) and the edge (x_{k-1},x_k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6, def:IsBusemann, thm:1.7.iii#edge, def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-i-iii@L2513-L2516 | change (2): Theorem 1.4 replaced by Theorem 1.6 gives w with (5.7)
EDGE: def:IsBusemann | source/paper.txt#proof-thm-1.7-i-iii@L2513-L2516 | the Busemann property with k-1, k
EDGE: thm:1.7.iii#edge | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080 | the edge (x_{k-1},x_k) in M_{0,inf}
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.7-proof@L3076-L3080 | LDP(x_{k-1},w) >= LDP(x_k,w)+1, SDP(x_{k-1},w) <= SDP(x_k,w)+1 via the edge
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D). The inequality LDP(x_{k-1},w) >= 1 + LDP(x_k,w) (resp. SDP <=) from the edge is "immediate" in BG25.

NODE: thm:1.7.iv#weights-witness
KIND: step
TITLE: Witnesses a_1 > b_1 >= 1 and b_2 > a_2 >= 1 with omega_{a_1,b_1}, omega_{a_2,b_2} > 0, hence nu(1-b_i,a_i-1) > 0
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2528-L2532
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2528-L2532
CONTRACT_ID: paper.thm_1_7_iv_weights_witness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3) (non-triviality) and (1.4) (mean zero); nu as in (1.8)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there exist a_1 > b_1 >= 1 and b_2 > a_2 >= 1 such that omega_{a_1,b_1} and omega_{a_2,b_2} are strictly positive; by (1.8) nu(1-b_1,a_1-1) and nu(1-b_2,a_2-1) are strictly positive
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#proof-thm-1.7-iv@L2528-L2529 | non-triviality (1.3) and mean-zero (1.4)
EDGE: def:Weights.nu | source/paper.txt#proof-thm-1.7-iv@L2530-L2532 | (1.8): nu from omega
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: This is the only place in Section 4 that uses (1.3)-(1.5) directly (Remark 4.0). S4: existence follows from sum (a-b) omega = 0 and (1.3).

NODE: thm:1.7.iv#bead-positive
KIND: step
TITLE: Positive probability that the first bead D of the quadrant map equals the single edge lambda_0, d_1, or d_2
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2520-L2527
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2520-L2535
CONTRACT_ID: paper.thm_1_7_iv_bead_positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D the first bead of (M-hat_{0,inf}, lambda_0), which has the law of the quadrant map; d_i the one-face bipolar map with left boundary length a_i and right boundary length b_i
SOURCE_QUANTIFIERS: i in {1,2}
SOURCE_CONCLUSION: P[D = single edge lambda_0 (from x_0 to x_1)] > 0 and P[D = d_i] > 0 for i = 1,2 under the walk law
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1, lem:3.14, def:firstBead, def:IsBead, thm:1.7.iv#weights-witness
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1 | source/paper.txt#proof-thm-1.7-iv@L2520-L2522 | (M-hat_{0,inf}, lambda_0) has the law of the quadrant map
EDGE: lem:3.14 | source/paper.txt#proof-thm-1.7-iv@L2522-L2524 | positive probability of the bead events, formula (3.11)
EDGE: def:firstBead | source/paper.txt#proof-thm-1.7-iv@L2522-L2523 | the first bead D
EDGE: def:IsBead | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | d_i a bead
EDGE: thm:1.7.iv#weights-witness | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | nu(1-b_i,a_i-1) > 0 makes (3.11) positive
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: law of D under the quadrant law P-hat_(0,0) transferred to the walk-built M-hat_{0,inf} via Prop 4.1.

NODE: thm:1.7.iv#X1-single-edge
KIND: step
TITLE: On {D = {lambda_0}}: every directed path from x_0 has first step to x_1, so X(1) = -1
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2523-L2527
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2523-L2527
CONTRACT_ID: paper.thm_1_7_iv_X1_single_edge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; D = single edge lambda_0 from x_0 to x_1
SOURCE_QUANTIFIERS: event of positive probability
SOURCE_CONCLUSION: on {D = {lambda_0}}, because all directed paths in M_{0,inf} starting from x_0 lie in M-hat_{0,inf} (Lemma 4.2), any directed path from x_0 visits x_1 in its first step, and X(1) = -1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:4.2#edge-level, thm:1.6, def:IsBusemann, def:XDPKind.dist, def:firstBead, def:CutVertex, thm:1.7.iv#bead-positive
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#proof-thm-1.7-iv@L2524-L2526 | directed paths from x_0 = lambda_0^- stay in M-hat_{0,inf}
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | X is the Busemann function
EDGE: thm:1.7.iv#bead-positive | source/paper.txt#proof-thm-1.7-iv@L2522-L2524 | the event has positive probability
EDGE: lem:4.2#edge-level | source/paper.txt#proof-thm-1.7-iv@L2524-L2526 | paths from x_0 are edge-wise contained in M-hat_{0,inf}
EDGE: def:IsBusemann | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | X(1) = XDP(x_1,w) - XDP(x_0,w) for large w
EDGE: def:XDPKind.dist | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | XDP distance from x_0 and x_1
EDGE: def:firstBead | source/paper.txt#proof-thm-1.7-iv@L2522-L2523 | D = single edge: the first cut vertex is x_1
EDGE: def:CutVertex | source/paper.txt#proof-thm-1.7-iv@L2525-L2526 | every directed path from x_0 passes the first cut vertex x_1 in its first step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The passage from "every directed path from x_0 starts with the edge to x_1" to X(1) = -1 uses X(1) = XDP(x_1,w) - XDP(x_0,w) = -1 for large w; stated in one clause. Carrier: paths in M_{0,inf} vs M-hat via Lemma 4.2 (edge-level: S4-P1).

NODE: thm:1.7.iv#X1-bead-values
KIND: step
TITLE: On {D = d_i}: all directed paths from x_0 contain exactly one boundary of d_i and long paths from x_1 follow the right boundary of d_i for b_i - 1 steps; X(1) = b_1-1-a_1 < -1 (LDP, i = 1), X(1) = b_2-1-a_2 > -1 (SDP, i = 2)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2528-L2540
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2528-L2540
CONTRACT_ID: paper.thm_1_7_iv_X1_bead_values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D = d_i with i = 1 (LDP) resp. i = 2 (SDP)
SOURCE_QUANTIFIERS: i in {1,2}
SOURCE_CONCLUSION: in the LDP case, under {D = d_1}, X(1) = b_1 - 1 - a_1 < -1; in the SDP case, under {D = d_2}, X(1) = b_2 - 1 - a_2 > -1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:4.2#edge-level, thm:1.6, def:IsBusemann, def:XDPKind.dist, def:IsBead, def:CutVertex, thm:1.7.iv#bead-positive, thm:1.7.iv#weights-witness
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#proof-thm-1.7-iv@L2534-L2537 | all directed paths from x_0 lie in M-hat_{0,inf} (as in the previous paragraph)
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-iv@L2537-L2540 | X(1) computed from the Busemann property
EDGE: thm:1.7.iv#bead-positive | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | D = d_i has positive probability
EDGE: thm:1.7.iv#weights-witness | source/paper.txt#proof-thm-1.7-iv@L2528-L2532 | a_i, b_i
EDGE: lem:4.2#edge-level | source/paper.txt#proof-thm-1.7-iv@L2534-L2537 | paths from x_0 are edge-wise contained in M-hat_{0,inf}
EDGE: def:IsBusemann | source/paper.txt#proof-thm-1.7-iv@L2537-L2539 | X(1) from the Busemann property
EDGE: def:XDPKind.dist | source/paper.txt#proof-thm-1.7-iv@L2537-L2539 | LDP and SDP distances through the bead d_i
EDGE: def:IsBead | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | d_i is a bead with boundary lengths a_i and b_i
EDGE: def:CutVertex | source/paper.txt#proof-thm-1.7-iv@L2535-L2537 | long paths from x_1 pass the sink of d_i (first cut vertex), following the right boundary of d_i for b_i - 1 steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Computation of X(1) from the bead (left boundary length a_i, right boundary length b_i, one face): LDP: x_0 reaches the sink through a_i edges, x_1 through b_i - 1; SDP likewise with the shorter side (S4 audit checked all single-face beads with a,b <= 7). The identification "all sufficiently long paths from x_1 follow the right boundary of d_i in the first b_i - 1 steps" relies on cut-vertex/bead structure (Def 3.13 of the first bead) not restated here.

NODE: thm:1.7.iv#proof
KIND: step
TITLE: Proof of Thm 1.7(iv): X(1) takes the value -1 and a value different from -1 with positive probability
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2520-L2540
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2520-L2540
CONTRACT_ID: paper.thm_1_7_iv_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; X the Busemann function of Theorem 1.6; Omega satisfies (1.3)-(1.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the support of X(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.iv#X1-single-edge, thm:1.7.iv#X1-bead-values, thm:1.6, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.iv#X1-single-edge | source/paper.txt#proof-thm-1.7-iv@L2523-L2527 | X(1) = -1 with positive probability
EDGE: thm:1.7.iv#X1-bead-values | source/paper.txt#proof-thm-1.7-iv@L2534-L2540 | X(1) < -1 (LDP) resp. > -1 (SDP) with positive probability
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-iv@L2520-L2521 | X exists
EDGE: asm:weights | source/paper.txt#proof-thm-1.7-iv@L2528-L2529 | (1.3) and (1.4) used
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D); thm:1.7.iv in slice A has DEPS thm:1.7.iv#proof. Remark 4.0: the only argument in Section 4 depending on (1.3)-(1.5).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Definition 1.5(1) (L360-L361) asks for one sequence reached from all x_k, k in K = Z. BG25 Theorem 1.4 (1.2) has no such clause and the BG25 proof of Thm 1.4 (L2865-L2888) only treats k in [-K,K]; change (4) of the paper (L2323) replaces (1.2) by (1.12) and says nothing about clause (1). Neither source argues the existence of the sequence (passing from [-K,K] to Z needs a diagonal choice over K); do not supply it here.


## Coverage

ITEM: inv:heading:L2031
KIND: heading
SOURCE: source/paper.txt#heading-L2031@L2031-L2031
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2082
KIND: heading
SOURCE: source/paper.txt#heading-L2082@L2082-L2082
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.1
KIND: display
SOURCE: source/paper.txt#eq-4.1@L2105-L2105
DISPOSITION: NODE def:betaV
REASON: display (4.1) is the defining statement of the frozen definition anchor def:betaV
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2108:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2108-BG25@L2108-L2108
DISPOSITION: NODE def:betaV
REASON: notation identification with [BG25, (5.1)]; used at change (3) (bg25:lem5.3#cut-in-all-l)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:6
KIND: heading
SOURCE: source/paper.txt#figure-6@L2126-L2126
DISPOSITION: EXCLUDED
REASON: figure; its content (M-hat, M-hat' relative to beta_n) is in the text of Section 4.1 and mapped to def:hatMap, def:hatMap_prime, def:4.1#*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2152:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2152-BG25@L2152-L2152
DISPOSITION: NODE def:hatMap_prime
REASON: convention difference with BG25: beta_n is included in M-hat' here (AUTO-13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2169:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2169-BG25@L2169-L2169
DISPOSITION: NODE lem:4.2#bg25-equivalence
REASON: BG25 definition of M-hat as the induced submap of reachable vertices; equivalence via Lemma 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:4.1
KIND: proposition
SOURCE: source/paper.txt#proposition-4.1@L2172-L2172
DISPOSITION: NODE prop:4.1
REASON: statement of the frozen root; proof prop:4.1#proof is slice E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2179:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2179-BG25@L2179-L2179
DISPOSITION: NODE prop:4.1
REASON: Prop 4.1 generalizes [BG25, Prop 5.1]; the replacement is recorded at the consumers (bg25:lem5.2#law-hat, lem:4.5#pair-independence)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:7
KIND: heading
SOURCE: source/paper.txt#figure-7@L2183-L2183
DISPOSITION: EXCLUDED
REASON: figure; the stopping-time picture is the content of Lemma 4.3 (lem:4.3 and its steps)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.2
KIND: lemma
SOURCE: source/paper.txt#lemma-4.2@L2185-L2185
DISPOSITION: NODE lem:4.2
REASON: statement of Lemma 4.2; vertex-level claims (edge-level gap is lem:4.2#edge-level)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2191
KIND: proof-region
SOURCE: source/paper.txt#proof-L2191@L2191-L2191
DISPOSITION: NODE lem:4.2, lem:4.2#bg25-equivalence, lem:4.2#concatenate, lem:4.2#edge-level, lem:4.2#left-boundary-segment, lem:4.2#meets-beta, lem:4.2#second-claim, lem:4.2#vertex-is-tail
REASON: proof split into the first claim (steps vertex-is-tail, left-boundary-segment, meets-beta, concatenate) and the second claim; edge-level gap S4-P1(i) and the BG25-equivalence bridge as separate nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.2
KIND: display
SOURCE: source/paper.txt#eq-4.2@L2239-L2239
DISPOSITION: NODE def:tauK
REASON: display (4.2) is the frozen definition anchor def:tauK
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.3
KIND: lemma
SOURCE: source/paper.txt#lemma-4.3@L2247-L2247
DISPOSITION: NODE lem:4.3
REASON: statement of Lemma 4.3 with (4.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.3
KIND: display
SOURCE: source/paper.txt#eq-4.3@L2248-L2248
DISPOSITION: NODE lem:4.3
REASON: display (4.3) is the conclusion of Lemma 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2264
KIND: proof-region
SOURCE: source/paper.txt#proof-L2264@L2264-L2264
DISPOSITION: NODE lem:4.3#finite, lem:4.3#left-case-2b, lem:4.3#left-induction, lem:4.3#left-not-yet, lem:4.3#right-case-1b, lem:4.3#right-induction, lem:4.3#right-sink, lem:4.3#stopping-time
REASON: proof split into finiteness, the left induction (not-yet and case (2)(b), S4-P2 gap) and the right induction (sink and case (1)(b))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2298
KIND: heading
SOURCE: source/paper.txt#heading-L2298@L2298-L2298
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2303
KIND: proof-region
SOURCE: source/paper.txt#proof-L2303@L2303-L2303
DISPOSITION: NODE bg25:lem5.2, bg25:lem5.2#law-Mtau, bg25:lem5.2#law-hat, bg25:lem5.2#paths-k-ge-1, bg25:lem5.2#paths-k-le-neg1, bg25:lem5.2#reachable-hat, bg25:lem5.2#stopping-time, bg25:lem5.3, bg25:lem5.3#common-right-boundary, bg25:lem5.3#cut-in-all-l, bg25:lem5.3#cut-vertices-on-common-path, bg25:lem5.3#finite-complement, thm:1.6#all-K, thm:1.6#choose-z, thm:1.6#common-sequence, thm:1.6#define-X, thm:1.6#finite-distances, thm:1.6#proof, thm:1.6#property, thm:1.6#uniqueness
REASON: proof of Theorem 1.6: assembly thm:1.6#proof plus the BG25 Lemma 5.2, Lemma 5.3 and Thm 1.4-proof steps with changes (1)-(4); thm:1.6#common-sequence is the SOURCE_GAP for Definition 1.5(1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2303:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2303-BG25@L2303-L2303
DISPOSITION: NODE thm:1.6#proof
REASON: the proof is verbatim as BG25 Thm 1.4 in Section 5.2: assembly node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2307:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2307-BG25@L2307-L2307
DISPOSITION: NODE bg25:lem5.2
REASON: change (1): statement of BG25 Lemma 5.2 (tau_k per (4.2), quadrant map)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2316:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2316-BG25@L2316-L2316
DISPOSITION: NODE bg25:lem5.2#stopping-time, bg25:lem5.2#law-hat, bg25:lem5.2#paths-k-ge-1
REASON: change (2): replacements in the proof of BG25 Lemma 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2317:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2317-BG25@L2317-L2317
DISPOSITION: NODE bg25:lem5.2#paths-k-ge-1, bg25:lem5.2#paths-k-le-neg1
REASON: [BG25, Lemma 3.8] is v1 numbering = v2 Lemma 3.10 (E-cand-1); replaced by Lemma 2.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2318:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2318-BG25@L2318-L2318
DISPOSITION: NODE def:tauK
REASON: [BG25, (5.2)] replaced by (4.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2320:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2320-BG25@L2320-L2320
DISPOSITION: NODE bg25:lem5.3#cut-vertices-on-common-path
REASON: change (3): [BG25, Lemma 5.3] with Prop 4.3 replaced by Prop 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2321:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2321-BG25@L2321-L2321
DISPOSITION: NODE bg25:lem5.3#cut-in-all-l, bg25:lem5.3#common-right-boundary
REASON: change (3): (5.2) -> (4.2), (5.1) -> (4.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2323:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2323-BG25@L2323-L2323
DISPOSITION: NODE thm:1.6#property
REASON: change (4): (1.2) -> (1.12) in the BG25 proof of Thm 1.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2325
KIND: heading
SOURCE: source/paper.txt#heading-L2325@L2325-L2325
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2326:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2326-BG25@L2326-L2326
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 5] is recorded at each proof (bg25:* and lem:4.x#* step nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2327:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2327-BG25@L2327-L2327
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 5] is recorded at each proof (bg25:* and lem:4.x#* step nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2334:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2334-BG25@L2334-L2334
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 5] is recorded at each proof (bg25:* and lem:4.x#* step nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.4
KIND: lemma
SOURCE: source/paper.txt#lemma-4.4@L2342-L2342
DISPOSITION: NODE lem:4.4
REASON: statement of Lemma 4.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2342:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2342-BG25@L2342-L2342
DISPOSITION: NODE lem:4.4
REASON: Lemma 4.4 is [BG25, Lemma 5.4] with changes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2350
KIND: proof-region
SOURCE: source/paper.txt#proof-L2350@L2350-L2350
DISPOSITION: NODE lem:4.4, lem:4.4#coalescence, lem:4.4#suffix-property, lem:4.4#unique-in-M0inf, lem:4.4#unique-in-hat, lem:4.4#visit-cut-vertices
REASON: proof of Lemma 4.4 split into unique-in-hat, unique-in-M0inf (tacit region comparison), visit-cut-vertices, suffix-property (S4-P9), coalescence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2350:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2350-BG25@L2350-L2350
DISPOSITION: NODE lem:4.4
REASON: proof verbatim as BG25 Lemma 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2353:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2353-BG25@L2353-L2353
DISPOSITION: NODE lem:4.4#unique-in-hat
REASON: change (1): (5.2) -> (4.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2355:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2355-BG25@L2355-L2355
DISPOSITION: NODE lem:4.4#unique-in-hat
REASON: change (2): UIQBOT -> quadrant map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2357:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2357-BG25@L2357-L2357
DISPOSITION: NODE lem:4.4#unique-in-hat, bg25:lem5.2
REASON: change (3): Lemmas 5.2, 5.3 unchanged except the adaptation of Lemma 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2360:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2360-BG25@L2360-L2360
DISPOSITION: NODE lem:4.4#unique-in-hat
REASON: change (4): Lemma 4.6 -> q-most case of Lemma 3.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:8
KIND: heading
SOURCE: source/paper.txt#figure-8@L2395-L2395
DISPOSITION: EXCLUDED
REASON: figure; its decomposition content is stated in the proof of Lemma 4.5 and mapped to lem:4.5#case-k-ge-0 and lem:4.5#case-k-le-0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.5
KIND: lemma
SOURCE: source/paper.txt#lemma-4.5@L2409-L2409
DISPOSITION: NODE lem:4.5, def:4.5#maps
REASON: statement of Lemma 4.5 and the maps M-ring^{L,q}, M-ring^{R,q}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2409:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2409-BG25@L2409-L2409
DISPOSITION: NODE lem:4.5
REASON: Lemma 4.5 is [BG25, Lemma 5.5]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2441
KIND: proof-region
SOURCE: source/paper.txt#proof-L2441@L2441-L2441
DISPOSITION: NODE lem:4.5#case-k-ge-0, lem:4.5#case-k-le-0, lem:4.5#four-tuple, lem:4.5#pair-independence, lem:4.5#past-future-independence, lem:4.5#triple-independence
REASON: proof of Lemma 4.5: past-future independence, pair, triple, four-tuple, cases k >= 0 and k <= 0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2441:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2441-BG25@L2441-L2441
DISPOSITION: NODE lem:4.5
REASON: proof verbatim as BG25 Lemma 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2445:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2445-BG25@L2445-L2445
DISPOSITION: NODE lem:4.5#past-future-independence
REASON: change (1): Definition 3.3 -> Definition 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2447:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2447-BG25@L2447-L2447
DISPOSITION: NODE lem:4.5#case-k-ge-0, lem:4.5#case-k-le-0
REASON: change (2): (5.3) -> Lemma 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2450:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2450-BG25@L2450-L2450
DISPOSITION: NODE lem:4.5#pair-independence
REASON: change (3): M-hat and M-hat' now defined in Section 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2454:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2454-BG25@L2454-L2454
DISPOSITION: NODE lem:4.5#pair-independence
REASON: change (4): Prop 5.1 -> Prop 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2456:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2456-BG25@L2456-L2456
DISPOSITION: NODE lem:4.5#four-tuple
REASON: change (5): Prop 4.7 -> q-most case of Prop 3.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.4
KIND: display
SOURCE: source/paper.txt#eq-4.4@L2463-L2463
DISPOSITION: NODE def:thetaX, eq:4.4#smallest-numbers
REASON: display (4.4) is the frozen definition def:thetaX; existence of the smallest pair is a SOURCE_GAP step (S4-P9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:9
KIND: heading
SOURCE: source/paper.txt#figure-9@L2479-L2479
DISPOSITION: EXCLUDED
REASON: figure; its content is Definition 4.6 (def:sliceG)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:definition:4.6
KIND: definition
SOURCE: source/paper.txt#definition-4.6@L2484-L2484
DISPOSITION: NODE def:sliceG
REASON: Definition 4.6 is the frozen definition anchor def:sliceG
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2493:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2493-BG25@L2493-L2493
DISPOSITION: NODE def:sliceG
REASON: notation identification with [BG25, Lemma 5.6, G_k]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.7
KIND: lemma
SOURCE: source/paper.txt#lemma-4.7@L2495-L2495
DISPOSITION: NODE lem:4.7
REASON: statement of the frozen root Lemma 4.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2495:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2495-BG25@L2495-L2495
DISPOSITION: NODE lem:4.7
REASON: Lemma 4.7 is [BG25, Lemma 5.6]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2498
KIND: proof-region
SOURCE: source/paper.txt#proof-L2498@L2498-L2498
DISPOSITION: NODE lem:4.7, lem:4.7#determined-by-sides, lem:4.7#independence, lem:4.7#slices-defined, lem:4.7#stationarity
REASON: proof of Lemma 4.7: slices defined (anchor conjunct), determined-by-sides (S4-P8), independence, stationarity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2498:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2498-BG25@L2498-L2498
DISPOSITION: NODE lem:4.7
REASON: proof verbatim as BG25 Lemma 5.6 with Lemma 5.5 -> Lemma 4.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.8
KIND: lemma
SOURCE: source/paper.txt#lemma-4.8@L2501-L2501
DISPOSITION: NODE lem:4.8
REASON: statement of Lemma 4.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2501:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2501-BG25@L2501-L2501
DISPOSITION: NODE lem:4.8
REASON: Lemma 4.8 is [BG25, Lemma 5.7]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.5
KIND: display
SOURCE: source/paper.txt#eq-4.5@L2504-L2504
DISPOSITION: NODE lem:4.8
REASON: display (4.5) is the conclusion of Lemma 4.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2506
KIND: proof-region
SOURCE: source/paper.txt#proof-L2506@L2506-L2506
DISPOSITION: NODE lem:4.8#additivity, lem:4.8#common-vertex, lem:4.8#difference
REASON: proof of Lemma 4.8 (BG25 Lemma 5.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2506:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2506-BG25@L2506-L2506
DISPOSITION: NODE lem:4.8
REASON: proof verbatim as BG25 Lemma 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2507:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2507-BG25@L2507-L2507
DISPOSITION: NODE lem:4.8, thm:1.6
REASON: definition of X in BG25 Thm 1.4 replaced by Definition 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2509
KIND: proof-region
SOURCE: source/paper.txt#proof-L2509@L2509-L2509
DISPOSITION: NODE thm:1.7#increment-function-of-slice, thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#edge, thm:1.7.iii#proof
REASON: proof of Theorem 1.7(i)-(iii): increment-function step, assemblies thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof with edge step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2509:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2509-BG25@L2509-L2509
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof
REASON: proof verbatim as in BG25 after Lemma 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2512:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2512-BG25@L2512-L2512
DISPOSITION: NODE thm:1.7#increment-function-of-slice
REASON: change (1): Lemma 5.7 -> Lemma 4.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2514:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2514-BG25@L2514-L2514
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof
REASON: change (2): Theorem 1.4 -> Theorem 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2515:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2515-BG25@L2515-L2515
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof, thm:1.7.iii#proof
REASON: change (2): Theorem 1.4 -> Theorem 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2517:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L2517-BG25@L2517-L2517
DISPOSITION: NODE thm:1.7.i#proof, thm:1.7.ii#proof
REASON: change (3): Lemma 5.6 -> Lemma 4.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2520
KIND: proof-region
SOURCE: source/paper.txt#proof-L2520@L2520-L2520
DISPOSITION: NODE thm:1.7.iv#X1-bead-values, thm:1.7.iv#X1-single-edge, thm:1.7.iv#bead-positive, thm:1.7.iv#proof, thm:1.7.iv#weights-witness
REASON: proof of Theorem 1.7(iv): weights witnesses, positive-probability bead events, X(1) = -1 on the single-edge bead, bead values for d_1 (LDP) and d_2 (SDP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2039:coupling-setup
KIND: proof-region
SOURCE: source/paper.txt#L2039-coupling-setup@L2037-L2072
DISPOSITION: EXCLUDED
REASON: section-wide setup (coupling through Z, notation recalled from Sections 1-2); recorded in each consuming node's SOURCE_HYPOTHESES (spec section 4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2073:remark-4.0
KIND: proof-region
SOURCE: source/paper.txt#L2073-remark-4.0@L2073-L2081
DISPOSITION: EXCLUDED
REASON: Remark 4.0 (R2 pre-marked exclusion); its content that only Thm 1.7(iv) uses (1.3)-(1.5) is noted in thm:1.7.iv#proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2084:section-roadmap
KIND: proof-region
SOURCE: source/paper.txt#L2084-section-roadmap@L2084-L2102
DISPOSITION: NODE lem:4.3#stopping-time
REASON: roadmap of Section 4.1 (exposition) except the strong-Markov remark L2098-L2102, which is the source of lem:4.3#stopping-time (the Prop 4.1, Lemma 4.2 and Lemma 4.3 summaries are mapped at their own items)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2096:beta-definition
KIND: definition
SOURCE: source/paper.txt#L2096-beta-definition@L2103-L2108
DISPOSITION: NODE def:betaV
REASON: the sentence introducing beta_n (the lead-in of (4.1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2135:beta-in-Mn
KIND: claim
SOURCE: source/paper.txt#L2135-beta-in-Mn@L2135-L2143
DISPOSITION: NODE def:4.1#beta-in-Mn
REASON: unlabeled claim: beta_n is contained in M_{n,inf}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2144:simple-path
KIND: claim
SOURCE: source/paper.txt#L2144-simple-path@L2144-L2147
DISPOSITION: NODE def:4.1#simple-boundary
REASON: unlabeled claim: beta_n^L u beta_n is a simple path
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2148:hat-maps-definition
KIND: definition
SOURCE: source/paper.txt#L2148-hat-maps-definition@L2148-L2154
DISPOSITION: NODE def:hatMap, def:hatMap_prime
REASON: definition of M-hat_{n,inf} and M-hat'_{n,inf} (frozen anchors)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2154:flags-and-boundaries
KIND: claim
SOURCE: source/paper.txt#L2154-flags-and-boundaries@L2154-L2168
DISPOSITION: NODE def:4.1#flags-and-boundaries
REASON: unlabeled claims: no missing edges in M-hat, missing edges remain missing in M-hat', boundaries (S4-Q1 gap)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2243:tau-exists
KIND: claim
SOURCE: source/paper.txt#L2243-tau-exists@L2241-L2243
DISPOSITION: NODE eq:4.2#tau-exists
REASON: unlabeled claim: tau_k exists because every x_k has an outgoing edge
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2254:lemma-4.3-remark
KIND: claim
SOURCE: source/paper.txt#L2254-lemma-4.3-remark@L2254-L2260
DISPOSITION: NODE lem:4.3#finite, lem:4.3#stopping-time
REASON: remark after Lemma 4.3: characterization by ladder processes of L and R, R downward skip-free
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2336:q-convention
KIND: proof-region
SOURCE: source/paper.txt#L2336-q-convention@L2326-L2341
DISPOSITION: EXCLUDED
REASON: discussion of the q-most generalization (exposition); the q-most case is built into lem:4.4 onward and the Lemma 3.6, Prop 3.7 inputs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2346:q-geodesics-in-place
KIND: proof-region
SOURCE: source/paper.txt#L2346-q-geodesics-in-place@L2346-L2349
DISPOSITION: EXCLUDED
REASON: notational remark after Lemma 4.4 (geodesics P^q used in place of BG25 P_{x_k})
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2370:lemma-4.5-intro
KIND: proof-region
SOURCE: source/paper.txt#L2370-lemma-4.5-intro@L2361-L2370
DISPOSITION: EXCLUDED
REASON: roadmap sentence ("main input in the proofs of Thm 1.7(i),(ii)")
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2414:ring-maps-notation
KIND: proof-region
SOURCE: source/paper.txt#L2414-ring-maps-notation@L2414-L2416
DISPOSITION: EXCLUDED
REASON: notational remark after Lemma 4.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2457:theta-definition
KIND: definition
SOURCE: source/paper.txt#L2457-theta-definition@L2457-L2468
DISPOSITION: NODE def:thetaX, eq:4.4#smallest-numbers
REASON: paragraph introducing theta_k^-, theta_k as the smallest numbers (4.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2491:slices-notation
KIND: proof-region
SOURCE: source/paper.txt#L2491-slices-notation@L2491-L2494
DISPOSITION: EXCLUDED
REASON: notational remark after Definition 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

## Report

**Source ranges read.** paper.txt L2031-L2540 in full (plus L2541-L2560 and L80-L415 for statements of Thm 1.6/1.7; PDF pp. 36-37 for Lemmas 4.2/4.3 and Figure 7); BG25 v2 L2739-L3131 in full (Lemmas 5.2-5.7, proofs of Thm 1.4 and Thm 1.7(i)-(iii)); graph/EXTRACTION_SPEC.md, EXTRACTOR_BRIEF.md, INVENTORY.md (slice D rows), anchor-table.md, review/source-audit/S4.md (P1-P10, Q1, step table), ERRATA entries cited; frozen statements of prop_4_1.lean, lemma_4_7.lean, betaV, hatMap, hatMap_prime, tauK, thetaX, sliceG (docstring/statement only); canonical IDs and titles from slice-A/B/C packets.

**Counts.** 81 nodes (8 frozen anchors: roots `prop:4.1`, `lem:4.7`; definitions `def:betaV`, `def:hatMap`, `def:hatMap_prime`, `def:tauK`, `def:thetaX`, `def:sliceG`; 5 assembly nodes `thm:1.6#proof`, `thm:1.7.i#proof`, `thm:1.7.ii#proof`, `thm:1.7.iii#proof`, `thm:1.7.iv#proof`; `bg25:lem5.2`, `bg25:lem5.3` and their step nodes; the remainder are lemmas/steps). 299 EDGE lines (= 299 DEPS entries; no ROUTES). 0 external nodes defined. A DAG: no cycle; every owned node reaches `prop:4.1`, `lem:4.7` or one of the assembly nodes.

**Coverage.** 85 ITEM records: 66 mapped to nodes, 19 EXCLUDED (headings, figures 7/8/9 and 6, BG25-attribution citations, setup/roadmap/notation paragraphs, Remark 4.0). 69 mechanical inventory items plus 16 added `inv:Lnnn:slug` items (coupling setup, Remark 4.0, roadmap, beta lead-in, beta-in-M_{n,inf}, simple path, hat-map definitions, flags/boundaries, tau existence, Lemma 4.3 remark, q-convention discussion, notation remarks, theta paragraph).

**Cross-slice edges (canonical IDs not owned by D).** A: `asm:weights`, `def:xk`, `thm:1.6`, `def:BusemannExists`, `def:BusemannAlong`, `def:IsBusemann`, `def:XDPKind.dist`, `def:Weights.lawZ`, `def:Weights.lawN`, `def:Weights.nu`, `def:M0inf`, `def:Step`, `eq:1.9`, `def:2.3#init`, `def:2.3#case-1a/1b/2a/2b`, `lem:2.7`, `thm:1.6` (consumed by `lem:4.8`, `thm:1.7.iv#...`). B: `def:2.9`, `def:2.9#identification`, `def:betaL`, `def:betaR`, `def:LocalMap`, `lem:2.13.boundaries`, `lem:2.13.submap`, `lem:2.13#no-crossing`, `lem:2.15.left`, `prop:2.11.limit_properties`, `prop:2.11#no-sink-no-source`, `def:2.11#edge-enumeration`. C: `prop:3.3`, `lem:3.6`, `prop:3.7`, `lem:3.8`, `lem:3.14`, `def:3.1`, `def:IsQuadrantLaw`, `eq:3.3-3.4.wd`, `def:CutVertex`, `def:IsQMostGeodesic`, `def:qSideMap`, `def:ladderH`, `eq:3.1#Tk-finite`, `def:firstBead`, `def:IsBead`, `ext:strong-markov-walk`. E: `prop:4.1#proof` (consumed by `prop:4.1`). Slice A's `thm:1.6`, `thm:1.7.i`...`thm:1.7.iv` already carry DEPS on my `#proof` assembly IDs (consistent).

**Alternate routes.** None defined as `route` nodes in D (the law-statement routes of Prop 4.1 are slice E's). `bg25:lem5.2`, `bg25:lem5.3` are the only verbatim-adapted lemmas used unrestated; BG25 Lemmas 5.4-5.7 are modelled as steps of the paper's restated Lemmas 4.4, 4.5, 4.7, 4.8 (IDs `lem:4.x#...`), the paper's changes recorded in each node's NOTE and in the EDGE rationales.

**SOURCE_GAP nodes** (NOTE begins `SOURCE_GAP:`): `def:4.1#flags-and-boundaries` (S4-Q1), `lem:4.2#vertex-is-tail` (S4-P1(ii)), `lem:4.2#edge-level` (S4-P1(i)), `lem:4.2#bg25-equivalence` (use of Lemma 4.2 for BG25's M-hat), `lem:4.3#left-case-2b` (S4-P2), `bg25:lem5.2#reachable-hat`, `bg25:lem5.3#finite-complement` (follows from Lemma 3.8), `thm:1.6#finite-distances`, `lem:4.4#unique-in-M0inf` (tacit region comparison), `lem:4.4#suffix-property` (S4-P9(ii)), `eq:4.4#smallest-numbers` (S4-P9(iii)), `lem:4.5#pair-independence` (S4-P10), `lem:4.5#case-k-ge-0` and `lem:4.5#case-k-le-0` (gluing/flags S4-Q1), `lem:4.7#determined-by-sides` (S4-P8), `lem:4.7#stationarity` (previous vertex with an outgoing edge), `thm:1.7#increment-function-of-slice` (new: theta's are measurable functions of the slice class; no S4 ID). Partial/inline flags: `bg25:lem5.2#law-Mtau` (S4-P10 note).

**New `ext:` IDs.** None (`ext:strong-markov-walk` is owned by slice C and referenced).

**Uncertainty list.**
1. Granularity: inductions in Lemma 4.3 are packaged as one node (`#left-induction`, `#right-induction`) with case-split step nodes; the induction hypothesis is a local premise discharged in the packaging node, so the step nodes' DEPS do not include the packaging node.
2. `lem:4.3#stopping-time` is my own step (the source only says the characterization combined with strong Markov is useful, L2098-2102; change (2) replaces BG25 (5.3)).
3. `bg25:lem5.2#law-hat`: Prop 4.1 is for fixed n; transfer to tau_k routed through `bg25:lem5.2#law-Mtau` (S4-P10); whether to model the shifted-functional claim as its own step is the reviewer's call.
4. `thm:1.7.iv#X1-bead-values` compresses the bead computation (cut-vertex/bead structure of Def 3.13) into one node; the paper's text states only the conclusion.
5. Contract IDs for step nodes use `paper.<section>_<slug>`; the frozen anchors use the anchor-table contract IDs (version 1). Slice A's `thm:1.6`, `thm:1.7.*` nodes contain a stray backtick at the end of CONTRACT_ID (e.g. ``paper.thm_1_6` ``), not mine; orchestrator should normalise when merging.
6. Locator slugs (`#lem-4.2-proof@Lx-Ly`, etc.) are mine; line numbers are from paper.txt and BG25 v2 transcript, ranges approximate to paragraph boundaries.
7. `lem:4.2#left-boundary-segment` rests on a garbled transcript sentence ("the choice of k ensures beta_m(k)^- in beta_n"), read from PDF p.36; Lemma 4.2's first-claim steps keep the paper's argument without adding premises.
8. BG25 Lemma 5.2's "BG25 Lemma 3.10" (v2) vs paper's "[BG25, Lemma 3.8]" (v1): modelled as dependence on `lem:2.13.boundaries` per change (2) (E-cand-1).

**Confirmations.** No Lean evidence was sought (only the frozen anchor files' docstring/statement text for the eight anchors listed above were read; no Internal/Infrastructure/plans/proof bodies/STATUS); no anchor ABI was edited or inferred (FROZEN_* fields copied from graph/anchor-table.md; hashes asserted to be 64 hex characters by the generator); no other file was changed (the only write is graph/packets/slice-D.md; a generator script lives in the session scratchpad); nothing was committed; no subagents were spawned.
