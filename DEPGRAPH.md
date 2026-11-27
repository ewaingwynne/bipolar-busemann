# Proof dependency database: Busemann functions for directed distances in bipolar-oriented planar maps

GRAPH_VERSION: 4
ROOTS: thm:1.6, thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv, prop:1.8.exists_y, prop:1.8.exists_z, prop:1.8.i, prop:1.8.ii, prop:1.8.iii, prop:1.8.iv, prop:1.8.v, prop:1.8.law_z, thm:2.5, cor:2.6, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap, lem:2.14, lem:2.15.right, lem:2.15.left, lem:2.18, lem:2.19.leftmost, lem:2.19.rightmost, eq:3.3-3.4.wd, prop:3.3, lem:3.6, prop:3.7, lem:3.11, lem:3.14, prop:4.1, lem:4.7, lem:4.12
CORPUS: source/paper.txt sha256:fbd4099534a932fe2a9be66c1766799c4baa519cb550ca01bf2256fe7ea526e0; secondary source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt, source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt, source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex (hashes in source/SHA256SUMS); re-route records (PROOF_SOURCE of adopted KIND route nodes only, ERRATA AUTO-10, AUTO-16) review/plans/fluctuation-design.md sha256:dbb70aa63eb04a38ec119d7ef6a0f470a7394c51517109213ea81992d3a0016a
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R4, AUTO-1-AUTO-14, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:weights
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); adopted re-routes are KIND route alternatives beside the source's route; routine facts below the step threshold are not nodes
FROZEN_ANCHORS: thm:1.6, thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv, prop:1.8.exists_y, prop:1.8.exists_z, prop:1.8.i, prop:1.8.ii, prop:1.8.iii, prop:1.8.iv, prop:1.8.v, prop:1.8.law_z, thm:2.5, cor:2.6, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap, lem:2.14, lem:2.15.right, lem:2.15.left, lem:2.18, lem:2.19.leftmost, lem:2.19.rightmost, eq:3.3-3.4.wd, prop:3.3, lem:3.6, prop:3.7, lem:3.11, lem:3.14, prop:4.1, lem:4.7, lem:4.12, def:Step, def:Weights, def:Weights.nu, def:Weights.lawZ, def:Weights.lawN, def:IsBipolar, def:XDPKind.dist, def:Mnlr, def:Weights.lawMn, def:KState.step, def:runSteps, def:KReps, def:ConeWalk, def:coneEvent, def:xk, def:yVtx, def:zVtx, def:IsBusemann, def:BusemannExists, def:BusemannAlong, def:stage, def:HalfPlane, def:Vtx, def:betaL, def:betaR, def:Weights.dual, def:LocalMap, def:LocalMap.mirror, def:Weights.IsPlaneLaw, def:Weights.lawMnRooted, def:IsLeftmostGeodesic, def:IsRightmostGeodesic, def:leftPart_opt, def:rightPart_opt, def:Weights.lawMLR, def:eventR, def:tauR, def:ladderH, def:Weights.U, def:IsQuadrantLaw, def:quadA, def:quadB, def:CutVertex, def:IsQMostGeodesic, def:qSideMap, def:IsBead, def:firstBead, def:conditionedLimitPath, def:diffusiveWalk, def:betaV, def:hatMap, def:hatMap_prime, def:tauK, def:thetaX, def:sliceG, def:sliceH
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:a275b2decb78ddddc946e09f942bd7db7a2b76c4ee3a7509ee3c595940a6812e
WRITER: orchestrator/opus-5.5/session-1b1324ca
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive. `ROUTES` lists alternative `KIND: route`
nodes; one route is sufficient. Lean fields are initialized planning metadata and are not evaluated here. Node schema:
see `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.

NODE: asm:weights
KIND: assumption
TITLE: Standing assumptions (1.3)-(1.5) on the weights
STATEMENT_SOURCE: source/paper.txt#assumptions-1.3-1.5@L208-L229
PROOF_SOURCE: -
CONTRACT_ID: A.asm.weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega = (omega_{a,b})_{a,b>=1} with omega_{a,b} >= 0 (1.1)
SOURCE_QUANTIFIERS: Omega and eta fixed once and for all
SOURCE_CONCLUSION: (1.3) omega_{a,b} != 0 for some a != b; (1.4) sum_{a,b>=1} (a-1) omega_{a,b} = sum_{a,b>=1} (b-1) omega_{a,b} = 1; (1.5) sum_{a,b>=1} (a^{2+eta} + b^{2+eta}) omega_{a,b} < infinity for some fixed eta > 0
CONSTANT_SCOPE: eta = eta(Omega) fixed; every later constant may depend on Omega and eta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The standing assumption node (STANDING_ASSUMPTIONS); it is the frozen structure def:Weights. Consumers record the dependence explicitly.

NODE: def:Weights
KIND: definition
TITLE: Weights Omega with (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#weights-1.1-1.5@L185-L229
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: A weight family Omega = (omega_{a,b}) with omega_{a,b} >= 0 satisfying (1.3), (1.4), (1.5) (hence sum omega < infinity, AUTO-7)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Weights.lean
FROZEN_DECL: BipolarBusemann.Weights
FROZEN_ANCHOR_ID: def.Weights.v1
FROZEN_ABI_SHA256: 039b70ade4c5a75b052187ad8aecf3117704ca29531138404cb640fb5cabc1c4
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen structure. Same source as asm:weights; consumers that only need the carrier depend on this node, consumers that need the properties depend on asm:weights.

NODE: def:Step
KIND: definition
TITLE: Step set I of the encoding walk, (1.6) and (2.1)
STATEMENT_SOURCE: source/paper.txt#step-set-1.6@L233-L234
PROOF_SOURCE: -
CONTRACT_ID: paper.Step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: I = {(1,-1)} union {(-x,y) : x,y in Z>=0} subset Z^2
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Step.lean
FROZEN_DECL: BipolarBusemann.Step
FROZEN_ANCHOR_ID: def.Step.v1
FROZEN_ABI_SHA256: 039b70ade4c5a75b052187ad8aecf3117704ca29531138404cb640fb5cabc1c4
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: (1.6) is printed with misplaced braces in the transcript (PDF is correct); (2.1) L533 repeats it. AUTO-1: inductive Step type, Step.vec injective with range I.

NODE: def:Weights.nu
KIND: definition
TITLE: Step distribution nu (1.7)-(1.8)
STATEMENT_SOURCE: source/paper.txt#nu-1.7-1.8@L248-L251
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights.nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: x,y in Z>=0 or x = y = -1
SOURCE_CONCLUSION: c = (1 + sum_{a,b>=1} omega_{a,b})^{-1} lies in (0,1] (0 < c from sum omega < infinity); nu(-x,y) = c omega_{y+1,x+1} for x,y >= 0 and nu(1,-1) = c is a probability distribution on I
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Weights_nu.lean
FROZEN_DECL: BipolarBusemann.Weights.nu
FROZEN_ANCHOR_ID: def.Weights.nu.v1
FROZEN_ABI_SHA256: 86ed4515b0edb5942a8c4bf2124744e72e8077804db3e342688b76d5d562e5f8
DEPS: def:Weights, def:Step, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights | source/paper.txt#nu-1.7@L237-L243 | omega_{a,b} are the weights of (1.7)
EDGE: def:Step | source/paper.txt#nu-1.8@L244-L251 | nu is a law on the step set I
EDGE: asm:weights | source/paper.txt#nu-1.7@L237-L243 | assumption (1.5) implies sum omega < infinity so that c > 0 and nu is defined
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-7 / S1-P1: "c < infinity" in (1.7) read as 0 < c <= 1 (Sum omega < infinity from (1.5)). Normalization: nu sums to c(1 + sum omega) = 1.

NODE: eq:1.9
KIND: display
TITLE: Mean zero and finite (2+eta)-moment of nu, (1.9)
STATEMENT_SOURCE: source/paper.txt#eq-1.9@L253-L256
PROOF_SOURCE: source/paper.txt#eq-1.9@L253-L256
CONTRACT_ID: A.eq.1.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); (L,R) ~ nu
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[L] = E[R] = 0, E[abs(L)^{2+eta}] < infinity and E[abs(R)^{2+eta}] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.nu, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | source/paper.txt#eq-1.9@L253-L254 | (L,R) is distributed according to nu
EDGE: asm:weights | source/paper.txt#eq-1.9@L253-L254 | (1.4) gives zero means, (1.5) gives the moments (S1: E[L] = c(1 - sum (b-1) omega) = 0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Routine algebra from (1.4)-(1.5) (verified in S1 "Verified without a finding"); kept as a node because later slices (Section 3, App. A, B) cite (1.9). Expected consumers outside slice A (slice C/B); no consumer in slice A.

NODE: eq:1.9#rho
KIND: step
TITLE: Correlation rho of (L,R) lies in (-1,0)
STATEMENT_SOURCE: source/paper.txt#rho-range@L258-L258
PROOF_SOURCE: source/paper.txt#rho-range@L258-L258
CONTRACT_ID: A.eq.1.9.rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); (L,R) ~ nu; rho = correlation of L and R
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho in (-1,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#rho-range@L258-L258 | finite variances are needed for the correlation to exist
EDGE: asm:weights | source/paper.txt#rho-range@L258-L258 | rho > -1 is exactly assumption (1.3); rho < 0 from (1.4) and the (1,-1) step
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P7: Lemma 3.11 needs abs(rho) < 1, i.e. (1.3) and not only (1.9). The definition (1.10) of gamma is EXCLUDED (R2). Expected consumers in slice C (Lemma 3.11, Prop 3.3); none in slice A.

NODE: def:IsBipolar
KIND: definition
TITLE: Directed, acyclic, bipolar orientation (Definition 1.1)
STATEMENT_SOURCE: source/paper.txt#def-1.1@L102-L110
PROOF_SOURCE: -
CONTRACT_ID: paper.IsBipolar
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: A directed planar map is a planar map with an orientation of its edges; the orientation is acyclic if there are no directed cycles; it is bipolar if it is acyclic with at most one source and at most one sink; for a finite bipolar map with one source and one sink both lie on the boundary of the external face
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Maps/IsBipolar.lean
FROZEN_DECL: BipolarBusemann.IsBipolar
FROZEN_ANCHOR_ID: def.IsBipolar.v1
FROZEN_ABI_SHA256: af0483766cb3c04e1540ae002253a27ff4039803462c49006c3922553543a377
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen range in the anchor table is L108-110; the full definition is L102-110 (includes footnote 1: for infinite maps source/sink may be at infinity). S1-P3: planar maps are connected plane multigraphs modulo orientation-preserving homeomorphism; loops excluded by acyclicity.

NODE: def:XDPKind.dist
KIND: definition
TITLE: Longest and shortest directed path lengths LDP, SDP (Definition 1.2)
STATEMENT_SOURCE: source/paper.txt#def-1.2@L112-L117
PROOF_SOURCE: -
CONTRACT_ID: paper.XDPKind.dist
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m directed planar map; x, y vertices of m
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: LDP_m(x,y) (resp. SDP_m(x,y)) is the length of the longest (resp. shortest) directed path from x to y if one exists; otherwise LDP = -infinity, SDP = +infinity
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/XDPKind_dist.lean
FROZEN_DECL: BipolarBusemann.XDPKind.dist
FROZEN_ANCHOR_ID: def.XDPKind.dist.v1
FROZEN_ABI_SHA256: fa58b398c4a9effe55e5560bf44b70e3afdcec64cfc434d33b7d71e1fdd842da
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P5/AUTO-5: in infinite maps LDP may be +infinity; the Busemann predicate requires finite values.

NODE: def:1.2.facetype
KIND: definition
TITLE: Left/right boundary paths and type (a,b) of a face
STATEMENT_SOURCE: source/paper.txt#facetype@L174-L181
PROOF_SOURCE: -
CONTRACT_ID: A.def.1.2.facetype
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f a face of a planar map with a bipolar orientation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the boundary of f has a unique source s_f and sink t_f; it splits into a left and a right boundary path from s_f to t_f; f has type (a,b) if the left path has a edges and the right path b edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsBipolar
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBipolar | source/paper.txt#facetype@L175-L176 | faces of a bipolar-oriented map have a unique source and sink
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:Mnlr
KIND: definition
TITLE: The set M_{n,l,r} of bipolar maps (Definition 1.3)
STATEMENT_SOURCE: source/paper.txt#def-1.3-set@L183-L185
PROOF_SOURCE: -
CONTRACT_ID: paper.Mnlr
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M_{n,l,r} is the set of bipolar-oriented planar maps with n total edges, l left boundary edges and r right boundary edges; assumed non-empty
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Maps/Mnlr.lean
FROZEN_DECL: BipolarBusemann.Mnlr
FROZEN_ANCHOR_ID: def.Mnlr.v1
FROZEN_ABI_SHA256: c5d12165a8f482c6e69d6d1cbd5d5d96600c83a17d9e0aafea3fdca090c2bd32
DEPS: def:IsBipolar, def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBipolar | source/paper.txt#def-1.3-set@L183-L184 | M_{n,l,r} consists of bipolar-oriented planar maps
EDGE: def:2.2 | source/paper.txt#def-2.2@L588-L589 | left and right boundary of a bipolar map without missing edges are the upper-left and lower-right boundaries of Definition 2.2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 3 (L216-217: conditions for non-emptiness via KMSW19 Thm 6 and Lemma A.1) is a citation and EXCLUDED.

NODE: def:Weights.lawMn
KIND: definition
TITLE: Random Omega-weighted map M_n and its law (1.2)
STATEMENT_SOURCE: source/paper.txt#def-1.3-law@L183-L203
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights.lawMn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega = (omega_{a,b}) weights; n, l, r in Z>=1; M_{n,l,r} non-empty; prod_{a,b} omega_{a,b}^{f_{a,b}(m)} > 0 for at least one m in M_{n,l,r} (footnote 4)
SOURCE_QUANTIFIERS: n, l, r; then m in M_{n,l,r}
SOURCE_CONCLUSION: P[M_n = m] = C_{n,l,r}^{-1} prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)} for m in M_{n,l,r} and 0 otherwise, where f_{a,b}(m) is the number of non-external faces of type (a,b) and C_{n,l,r} > 0 is the normalizing constant
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Maps/Weights_lawMn.lean
FROZEN_DECL: BipolarBusemann.Weights.lawMn
FROZEN_ANCHOR_ID: def.Weights.lawMn.v1
FROZEN_ABI_SHA256: 1a7d10ace7b06806d1a178b391d898dde1c885c2aee713b5b5e3450a99f3a724
DEPS: def:Mnlr, def:Weights, def:1.2.facetype
ROUTES: -
ROUTE_FOR: -
EDGE: def:Mnlr | source/paper.txt#eq-1.2@L190-L203 | support of the law
EDGE: def:Weights | source/paper.txt#eq-1.1@L186-L189 | weights omega_{a,b} of (1.1)
EDGE: def:1.2.facetype | source/paper.txt#eq-1.2@L190-L192 | f_{a,b}(m) counts faces of type (a,b)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P2: product is infinite with omega_{a,b} = 0 allowed; read with 0^0 = 1 (finite support of f). Footnote 4 (L218-220) positivity premise is part of this definition.

NODE: def:1.2.lrpaths#cyclic-order
KIND: step
TITLE: Cyclic order at a vertex: incoming group then outgoing group
STATEMENT_SOURCE: source/paper.txt#cyclic-order@L316-L319
PROOF_SOURCE: source/paper.txt#cyclic-order@L316-L319
CONTRACT_ID: A.def.1.2.lrpaths.cyclic-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v a vertex of the infinite bipolar-oriented map M_{-infinity,infinity}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the edges incident to v in cyclic order consist of one group of incoming edges followed by one group of outgoing edges; so v has a unique leftmost outgoing edge (the edge immediately to its left is directed toward v)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:kmsw19-cyclic-order
ROUTES: -
ROUTE_FOR: -
EDGE: ext:kmsw19-cyclic-order | source/paper.txt#cyclic-order@L316-L318 | cited from [KMSW19, Section 1.2]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P11: [KMSW19] proves this at interior vertices of finite bipolar maps; the paper applies it to M_{-infinity,infinity} (a local limit; a ball property) and, implicitly, to boundary vertices of M_{0,infinity} (missing boundary edges are extreme outgoing/incoming edges) without argument.

NODE: def:1.2.lrpaths
KIND: definition
TITLE: Leftmost/rightmost directed paths; beta_0^L and beta_0^R
STATEMENT_SOURCE: source/paper.txt#lr-paths@L316-L340
PROOF_SOURCE: -
CONTRACT_ID: A.def.1.2.lrpaths
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{-infinity,infinity} the infinite Omega-weighted bipolar-oriented map with root edge lambda_0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the leftmost directed path from v to infinity follows the leftmost outgoing edge at each vertex; the rightmost path likewise; applying this to the reversed orientation and reversing gives leftmost/rightmost paths from -infinity to v; beta_0^L is the leftmost directed path from -infinity to lambda_0^- and beta_0^R the rightmost directed path from lambda_0^+ to infinity; beta_0^L, lambda_0, beta_0^R form an infinite directed simple path
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Vtx, def:1.2.lrpaths#cyclic-order
ROUTES: -
ROUTE_FOR: -
EDGE: def:Vtx | source/paper.txt#minf@L277-L282 | M_{-infinity,infinity} is the infinite map constructed in Definition 2.9 (slice B)
EDGE: def:1.2.lrpaths#cyclic-order | source/paper.txt#lr-paths@L316-L322 | existence of a unique leftmost outgoing edge at every vertex
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The acyclicity claim that beta_0^L, lambda_0, beta_0^R form a simple path (L338-340) is one sentence from acyclicity of M_{-infinity,infinity}; no separate node.

NODE: def:M0inf
KIND: definition
TITLE: The half-plane map (M_{0,infinity}, lambda_0) (Definition 1.4, walk-built)
STATEMENT_SOURCE: source/paper.txt#def-1.4@L342-L353
PROOF_SOURCE: -
CONTRACT_ID: A.def.M0inf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z|[0,infinity) the random walk with i.i.d. steps of law nu started at (0,0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_{0,infinity}, lambda_0) is the infinite directed planar map with missing boundary edges built by the infinite KMSW procedure from Z restricted to [0,infinity); (AUTO-3) its geometric description in Definition 1.4 is the second part of Lemma 2.13
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:HalfPlane, def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: def:HalfPlane | source/paper.txt#def-1.4@L351-L353 | M_{0,infinity} is exactly the submap explored by the infinite KMSW procedure after time 0
EDGE: def:Weights.lawN | source/paper.txt#def-1.4@L351-L353 | the walk driving the procedure is the one-sided i.i.d. walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3: the frozen M_{0,infinity} is the walk-built map (def:HalfPlane at a = 0); the geometric Definition 1.4 is node def:1.4#geometric, identified with it by lem:2.13.submap (slice B).

NODE: def:1.4#geometric
KIND: definition
TITLE: Geometric description of M_{0,infinity} inside M_{-infinity,infinity}
STATEMENT_SOURCE: source/paper.txt#def-1.4-geometric@L342-L350
PROOF_SOURCE: -
CONTRACT_ID: A.def.1.4.geometric
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{-infinity,infinity}, lambda_0) with beta_0^L, beta_0^R
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_{0,infinity}, lambda_0) is the rooted submap of M_{-infinity,infinity} consisting of vertices, edges and faces lying to the left of beta_0^R union {lambda_0} union beta_0^L; all vertices on beta_0^R union {lambda_0} union beta_0^L, the edge lambda_0 and the edges on beta_0^R belong to it, the edges on beta_0^L do not (missing edges)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Vtx, def:1.2.lrpaths
ROUTES: -
ROUTE_FOR: -
EDGE: def:Vtx | source/paper.txt#def-1.4-geometric@L342-L344 | ambient map M_{-infinity,infinity}
EDGE: def:1.2.lrpaths | source/paper.txt#def-1.4-geometric@L342-L345 | boundary beta_0^R union lambda_0 union beta_0^L
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Expected consumer: lem:2.13.submap (slice B) (AUTO-3); no consumer in slice A.

NODE: def:IsBusemann
KIND: definition
TITLE: Busemann function predicate for U : K -> Z (Definition 1.5(2), (1.11)-(1.12))
STATEMENT_SOURCE: source/paper.txt#def-1.5@L356-L371
PROOF_SOURCE: -
CONTRACT_ID: paper.IsBusemann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M infinite planar map with acyclic orientation; {u_k}_{k in K} vertices with K a sub-interval of Z containing 0; U : K -> Z
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}; for all admissible sequences (w_j) and all k, k' in K, for all sufficiently large j
SOURCE_CONCLUSION: U(0) = 0 and U(k') - U(k) = XDP_M(u_{k'}, w_j) - XDP_M(u_k, w_j) for all large j, both values finite (AUTO-5)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Busemann/IsBusemann.lean
FROZEN_DECL: BipolarBusemann.IsBusemann
FROZEN_ANCHOR_ID: def.IsBusemann.v1
FROZEN_ABI_SHA256: 6a2b41b6d12af582f6ee4a6bbf2692829e67f95db2f9067853fea1ce59a78d4d
DEPS: def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#eq-1.12@L366-L369 | XDP_M appears in (1.12)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-5/S1-P5: finiteness required; the predicate is deterministic.

NODE: def:BusemannExists
KIND: definition
TITLE: The Busemann function exists (Definition 1.5)
STATEMENT_SOURCE: source/paper.txt#def-1.5@L356-L371
PROOF_SOURCE: -
CONTRACT_ID: paper.BusemannExists
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as def:IsBusemann
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: there is an admissible sequence {w_j} (distinct vertices, each u_k joined to w_j by a directed path for all large j) and a unique U : K -> Z with the Busemann property (1.12)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Busemann/BusemannExists.lean
FROZEN_DECL: BipolarBusemann.BusemannExists
FROZEN_ANCHOR_ID: def.BusemannExists.v1
FROZEN_ABI_SHA256: a227f4787435c29b021452c985c306a8d1deefc51bfe1d958489ac04ed417f4f
DEPS: def:IsBusemann
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBusemann | source/paper.txt#def-1.5@L362-L369 | U is the unique Busemann function (2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Almost surely" of Definition 1.5 is not part of the frozen predicate (AUTO-5); it is stated in the theorems.

NODE: def:BusemannAlong
KIND: definition
TITLE: Busemann function of M_{0,infinity} along a vertex sequence
STATEMENT_SOURCE: source/paper.txt#def-1.5@L356-L371
PROOF_SOURCE: -
CONTRACT_ID: paper.BusemannAlong
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta = encoding walk steps of M_{0,infinity}; K sub-interval containing 0; v : Z -> option vertex; U : K -> Z
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: all vertices v(k), k in K, exist in M_{0,infinity} (AUTO-8) and U has the Busemann property along them in the quiver of present edges
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Busemann/BusemannAlong.lean
FROZEN_DECL: BipolarBusemann.BusemannAlong
FROZEN_ANCHOR_ID: def.BusemannAlong.v1
FROZEN_ABI_SHA256: 2b15dd699adbcb19093d59d1cacb54ab0580f96259c47130bc62ba6524fbf294
DEPS: def:IsBusemann, def:HalfPlane, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBusemann | source/paper.txt#def-1.5@L362-L369 | U has the Busemann property
EDGE: def:HalfPlane | source/paper.txt#def-1.5@L356-L358 | M_{0,infinity} is the ambient infinite map (slice B)
EDGE: def:Step | source/paper.txt#def-1.5@L356-L358 | walk steps zeta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-8: existence of all x_k presupposed (L372).

NODE: def:xk
KIND: definition
TITLE: Boundary vertices x_k, k in Z, of M_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#xk@L372-L381
PROOF_SOURCE: -
CONTRACT_ID: paper.xk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{0,infinity}, lambda_0) with boundary beta_0^R union {lambda_0} union beta_0^L
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: x_k, k in Z, enumerate (west to east) the vertices on beta_0^R union {lambda_0} union beta_0^L having an outgoing (non-missing) edge in M_{0,infinity}, with lambda_0 pointing from x_0 to x_1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/xk.lean
FROZEN_DECL: BipolarBusemann.xk
FROZEN_ANCHOR_ID: def.xk.v1
FROZEN_ABI_SHA256: bcbf60c47a6b8e8a4f4f430945a5ca27aee706e8ae0ef451d8718b2c058a4243
DEPS: def:M0inf, def:1.2.lrpaths
ROUTES: -
ROUTE_FOR: -
EDGE: def:M0inf | source/paper.txt#xk@L372-L374 | the boundary vertices of M_{0,infinity}
EDGE: def:1.2.lrpaths | source/paper.txt#xk@L372-L374 | boundary beta_0^R, lambda_0, beta_0^L
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3: x_k read off the boundary lists of the walk-built map, skipping chain vertices without edges (S1-P8). The remark L375-378 and Remark 2.4 are EXCLUDED.

NODE: claim:1.3.right-boundary
KIND: step
TITLE: Right boundary {lambda_0} union beta_0^R is an infinite directed path in M_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#right-boundary@L374-L376
PROOF_SOURCE: source/paper.txt#right-boundary@L374-L376
CONTRACT_ID: A.claim.1.3.right-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as Definition 1.4
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: almost surely all vertices along beta_0^R have an outgoing edge along beta_0^R; thus {lambda_0} union beta_0^R is an infinite directed path in M_{0,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:M0inf, def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:M0inf | source/paper.txt#right-boundary@L375-L376 | statement about M_{0,infinity}
EDGE: def:2.2 | source/paper.txt#def-2.2@L576-L579 | right (lower-right) boundary edges are non-missing and form a directed path
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor-level: the sentence (L374-376) and its use at L430-431 are asserted without proof; it follows from the KMSW construction (lower-right boundary edges are non-missing) and the infinite union of Definition 2.9 (slice B), not argued in the paper. Not listed in S1.

NODE: def:beta0V
KIND: definition
TITLE: Leftmost directed paths beta_0^V, beta_{-1}^V and their vertices y_k, z_k
STATEMENT_SOURCE: source/paper.txt#beta-V@L437-L444
PROOF_SOURCE: -
CONTRACT_ID: A.def.beta0V
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{0,infinity}, lambda_0), x_0 and x_{-1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: beta_0^V (resp. beta_{-1}^V) is the leftmost directed path in M_{0,infinity} from x_0 (resp. x_{-1}) to infinity; its vertices in directed order are y_k, k >= 0, with y_0 = x_0 (resp. z_k with z_0 = x_{-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:M0inf, def:xk, def:1.2.lrpaths
ROUTES: -
ROUTE_FOR: -
EDGE: def:M0inf | source/paper.txt#beta-V@L437-L439 | the path lives in M_{0,infinity}
EDGE: def:xk | source/paper.txt#beta-V@L437-L444 | starting vertices x_0 and x_{-1}
EDGE: def:1.2.lrpaths | source/paper.txt#beta-V@L437-L439 | leftmost outgoing edge convention
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-Q2: "leftmost directed path in M_{0,infinity}" read as leftmost over non-missing outgoing edges.

NODE: def:yVtx
KIND: definition
TITLE: Vertices y_k, k >= 0, of beta_0^V
STATEMENT_SOURCE: source/paper.txt#yk@L437-L441
PROOF_SOURCE: -
CONTRACT_ID: paper.yVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: y_k is the k-th vertex of the leftmost directed path beta_0^V from x_0 in M_{0,infinity}, y_0 = x_0
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/yVtx.lean
FROZEN_DECL: BipolarBusemann.yVtx
FROZEN_ANCHOR_ID: def.yVtx.v1
FROZEN_ABI_SHA256: 9f6f31080aa4a0d3ebe4efdc07c429bb80a16fdd406a1eea32da9a5848b01939
DEPS: def:beta0V, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:beta0V | source/paper.txt#yk@L437-L441 | y_k are the vertices of beta_0^V
EDGE: def:xk | source/paper.txt#yk@L437-L439 | y_0 = x_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:zVtx
KIND: definition
TITLE: Vertices z_k, k >= 0, of beta_{-1}^V
STATEMENT_SOURCE: source/paper.txt#zk@L441-L444
PROOF_SOURCE: -
CONTRACT_ID: paper.zVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: z_k is the k-th vertex of the leftmost directed path beta_{-1}^V from x_{-1} in M_{0,infinity}, z_0 = x_{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/zVtx.lean
FROZEN_DECL: BipolarBusemann.zVtx
FROZEN_ANCHOR_ID: def.zVtx.v1
FROZEN_ABI_SHA256: 37ae94f63cd81e292624043488801ecd89e17451ebc0b8a8d4d29b2a2728bdd8
DEPS: def:beta0V, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:beta0V | source/paper.txt#zk@L441-L444 | z_k are the vertices of beta_{-1}^V
EDGE: def:xk | source/paper.txt#zk@L441-L444 | z_0 = x_{-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.6
KIND: theorem
TITLE: Existence of the Busemann function X along {x_k}
STATEMENT_SOURCE: source/paper.txt#thm-1.6@L379-L382
PROOF_SOURCE: source/paper.txt#proof-thm-1.6@L2303-L2323
CONTRACT_ID: paper.thm_1_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); x_k boundary vertices of M_{0,infinity}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}; almost surely
SOURCE_CONCLUSION: almost surely the Busemann function X : Z -> Z of M_{0,infinity} along {x_k}_{k in Z} exists in the sense of Definition 1.5 (every x_k exists, AUTO-8; stated for every measurable version, S-a)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_1_6.lean
FROZEN_DECL: BipolarBusemann.thm_1_6
FROZEN_ANCHOR_ID: thm.thm_1_6.v1
FROZEN_ABI_SHA256: dee93ec6e4b02e030f366d50d23ee9d1e222fa23f52a1b0cc5094e8a7d141afa
DEPS: thm:1.6#proof, asm:weights, def:BusemannExists, def:xk, def:BusemannAlong
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#proof | source/paper.txt#thm-1.6-outline@L382-L390 | the proof (Section 4.2, slice D) goes through cut vertices (Prop 3.3) and coalescence (Lemma 4.4)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:BusemannExists | source/paper.txt#thm-1.6@L380-L381 | conclusion is existence in the sense of Definition 1.5
EDGE: def:xk | source/paper.txt#thm-1.6@L379-L380 | x_k boundary vertices
EDGE: def:BusemannAlong | source/paper.txt#thm-1.6@L380-L381 | Busemann function of M_{0,infinity} along {x_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice D (thm:1.6#proof). PROOF_SOURCE locator approximate (L2303 onwards); slice D refines. Anchor note: S-a measurable version, AUTO-8.

NODE: thm:1.7.i
KIND: theorem
TITLE: Independent increments of X
STATEMENT_SOURCE: source/paper.txt#thm-1.7.i@L399-L415
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the increments {X(k) - X(k-1)}_{k in Z} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_1_7_i.lean
FROZEN_DECL: BipolarBusemann.thm_1_7_i
FROZEN_ANCHOR_ID: thm.thm_1_7_i.v1
FROZEN_ABI_SHA256: 822bac13baf4cd419e8cd6314a4f1393d1034ac1885e818c3e1fa5aa9e65cd5a
DEPS: thm:1.7.i#proof, asm:weights, thm:1.6, def:BusemannAlong, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.i#proof | source/paper.txt#thm-1.7-ideas@L416-L419 | proof of Theorem 1.7 (slice D)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: thm:1.6 | source/paper.txt#thm-1.7@L399-L400 | X is the Busemann function of Theorem 1.6
EDGE: def:BusemannAlong | source/paper.txt#thm-1.7@L399-L400 | X Busemann function along {x_k}
EDGE: def:xk | source/paper.txt#thm-1.7@L399-L400 | x_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice D (thm:1.7.i#proof).

NODE: thm:1.7.ii
KIND: theorem
TITLE: Stationary increments of X
STATEMENT_SOURCE: source/paper.txt#thm-1.7.ii@L399-L415
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: {X(k) - X(k-1)}_{k>=1} all have the same distribution and {X(k) - X(k-1)}_{k<=0} all have the same distribution
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_1_7_ii.lean
FROZEN_DECL: BipolarBusemann.thm_1_7_ii
FROZEN_ANCHOR_ID: thm.thm_1_7_ii.v1
FROZEN_ABI_SHA256: c959167ddb679bb616128734931cd80f240f59129f8481d564ad59857d0d60df
DEPS: thm:1.7.ii#proof, asm:weights, thm:1.6, def:BusemannAlong, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.ii#proof | source/paper.txt#thm-1.7-ideas@L416-L419 | proof of Theorem 1.7 (slice D)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: thm:1.6 | source/paper.txt#thm-1.7@L399-L400 | X is the Busemann function of Theorem 1.6
EDGE: def:BusemannAlong | source/paper.txt#thm-1.7@L399-L400 | X Busemann function along {x_k}
EDGE: def:xk | source/paper.txt#thm-1.7@L399-L400 | x_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice D (thm:1.7.ii#proof).

NODE: thm:1.7.iii
KIND: theorem
TITLE: Bounds on the increments of X for k >= 1
STATEMENT_SOURCE: source/paper.txt#thm-1.7.iii@L399-L415
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-i-iii@L2509-L2519
CONTRACT_ID: paper.thm_1_7_iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: in the LDP case X(k) - X(k-1) <= -1 for all k >= 1; in the SDP case X(k) - X(k-1) >= -1 for all k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_1_7_iii.lean
FROZEN_DECL: BipolarBusemann.thm_1_7_iii
FROZEN_ANCHOR_ID: thm.thm_1_7_iii.v1
FROZEN_ABI_SHA256: f27a4eed09ce6655b92a88b61585b8c8eb9b31ede1d5cae92d364d98a7af866e
DEPS: thm:1.7.iii#proof, asm:weights, thm:1.6, def:BusemannAlong, def:xk, claim:1.3.right-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.iii#proof | source/paper.txt#thm-1.7-ideas@L416-L419 | proof of Theorem 1.7 (slice D)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: thm:1.6 | source/paper.txt#thm-1.7@L399-L400 | X is the Busemann function of Theorem 1.6
EDGE: def:BusemannAlong | source/paper.txt#thm-1.7@L399-L400 | X Busemann function along {x_k}
EDGE: def:xk | source/paper.txt#thm-1.7@L399-L400 | x_k
EDGE: claim:1.3.right-boundary | source/paper.txt#thm-1.7-ideas@L430-L431 | idea (3): the bounds are immediate since {lambda_0} union beta_0^R is an infinite directed path in M_{0,infinity}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice D (thm:1.7.iii#proof). The dependence on claim:1.3.right-boundary is from the proof sketch L430-431 (inside slice A).

NODE: thm:1.7.iv
KIND: theorem
TITLE: Non-trivial support of X(1)
STATEMENT_SOURCE: source/paper.txt#thm-1.7.iv@L399-L415
PROOF_SOURCE: source/paper.txt#proof-thm-1.7-iv@L2520-L2535
CONTRACT_ID: paper.thm_1_7_iv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); X the Busemann function of Theorem 1.6
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the support of X(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_1_7_iv.lean
FROZEN_DECL: BipolarBusemann.thm_1_7_iv
FROZEN_ANCHOR_ID: thm.thm_1_7_iv.v1
FROZEN_ABI_SHA256: 6063575f476b007fb4fcef38be6db97b4c0153057e160b485687055ed940a518
DEPS: thm:1.7.iv#proof, asm:weights, thm:1.6, def:BusemannAlong, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.iv#proof | source/paper.txt#thm-1.7-ideas@L416-L419 | proof of Theorem 1.7 (slice D)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: thm:1.6 | source/paper.txt#thm-1.7@L399-L400 | X is the Busemann function of Theorem 1.6
EDGE: def:BusemannAlong | source/paper.txt#thm-1.7@L399-L400 | X Busemann function along {x_k}
EDGE: def:xk | source/paper.txt#thm-1.7@L399-L400 | x_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice D (thm:1.7.iv#proof).

NODE: prop:1.8.exists_y
KIND: theorem
TITLE: Existence of the Busemann function Y along {y_k}
STATEMENT_SOURCE: source/paper.txt#prop-1.8.exists_y@L445-L452
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_exists_y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); y_k vertices of beta_0^V
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: almost surely the Busemann function Y : Z>=0 -> Z of M_{0,infinity} along {y_k}_{k>=0} exists in the sense of Definition 1.5 (every y_k exists, S-a)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_exists_y.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_exists_y
FROZEN_ANCHOR_ID: thm.prop_1_8_exists_y.v1
FROZEN_ABI_SHA256: be68cd8c4d1ae5a95a54af8e56ce8445b1421a48c70deb2bccae217d94ccf57e
DEPS: prop:1.8.exists_y#proof, asm:weights, def:yVtx, def:BusemannAlong, def:BusemannExists
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.exists_y#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: def:BusemannExists | source/paper.txt#prop-1.8@L445-L447 | existence in the sense of Definition 1.5
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.exists_y#proof); locator approximate.

NODE: prop:1.8.exists_z
KIND: theorem
TITLE: Existence of the Busemann function Y_{-1} along {z_k}
STATEMENT_SOURCE: source/paper.txt#prop-1.8.exists_z@L484-L486
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_exists_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); z_k vertices of beta_{-1}^V
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: almost surely the Busemann function Y_{-1} : Z>=0 -> Z of M_{0,infinity} along {z_k}_{k>=0} exists in the sense of Definition 1.5
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_exists_z.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_exists_z
FROZEN_ANCHOR_ID: thm.prop_1_8_exists_z.v1
FROZEN_ABI_SHA256: 95b16fa554a4e9521cf8f45b32988ed1ceb79fe5a485c1646fb8ae8e45bbeef2
DEPS: prop:1.8.exists_z#proof, asm:weights, def:zVtx, def:BusemannAlong, def:BusemannExists
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.exists_z#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:zVtx | source/paper.txt#prop-1.8@L484-L486 | vertices z_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L484-L486 | Busemann function Y_{-1} along {z_k}
EDGE: def:BusemannExists | source/paper.txt#prop-1.8@L484-L486 | existence in the sense of Definition 1.5
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.exists_z#proof); locator approximate.

NODE: prop:1.8.i
KIND: theorem
TITLE: Independent increments of Y
STATEMENT_SOURCE: source/paper.txt#prop-1.8.i@L445-L452
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the increments {Y(k) - Y(k-1)}_{k>=1} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_i.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_i
FROZEN_ANCHOR_ID: thm.prop_1_8_i.v1
FROZEN_ABI_SHA256: a13c11ee5813377e9d444cb98a8359de1d18bc5aa9a88a1b5fd31e3f7f37b9c4
DEPS: prop:1.8.i#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.i#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.i#proof); locator approximate.

NODE: prop:1.8.ii
KIND: theorem
TITLE: Stationary increments of Y
STATEMENT_SOURCE: source/paper.txt#prop-1.8.ii@L452-L452
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the increments {Y(k) - Y(k-1)}_{k>=1} are stationary (S1-P7: equivalent to identically distributed given (i))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_ii.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_ii
FROZEN_ANCHOR_ID: thm.prop_1_8_ii.v1
FROZEN_ABI_SHA256: 47bfffc721fedbf55fc25e3a49c5727e7465bb39a0191c5626761b5baf6830d8
DEPS: prop:1.8.ii#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.ii#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.ii#proof); locator approximate.

NODE: prop:1.8.iii
KIND: theorem
TITLE: Bounds on the increments of Y
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iii@L452-L452
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: in the LDP case Y(k) - Y(k-1) <= -1 for all k >= 1; in the SDP case Y(k) - Y(k-1) >= -1 for all k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_iii.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_iii
FROZEN_ANCHOR_ID: thm.prop_1_8_iii.v1
FROZEN_ABI_SHA256: ba87d45798f8beccf021e7f993347a3e2472b49b343d785ef43c557dd80320d0
DEPS: prop:1.8.iii#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.iii#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.iii#proof); locator approximate.

NODE: prop:1.8.iv
KIND: theorem
TITLE: Non-trivial support of Y(1)
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iv@L474-L474
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_iv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the support of Y(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_iv.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_iv
FROZEN_ANCHOR_ID: thm.prop_1_8_iv.v1
FROZEN_ABI_SHA256: 0062880979d7a71210f0808d9baa3637ba6563211c4a9c16551e4db70b89eac7
DEPS: prop:1.8.iv#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.iv#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.iv#proof); locator approximate.

NODE: prop:1.8.v
KIND: theorem
TITLE: Independence of Y and X restricted to [0,infinity)
STATEMENT_SOURCE: source/paper.txt#prop-1.8.v@L476-L476
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_v
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y and X Busemann functions along {y_k} and {x_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the Busemann function Y is independent of the Busemann function X restricted to [0,infinity) of Theorem 1.6
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_v.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_v
FROZEN_ANCHOR_ID: thm.prop_1_8_v.v1
FROZEN_ABI_SHA256: 163bce3d92df4dcd0547caf56eb00e320488bbc9a9f22511b0455337c986d5ee
DEPS: prop:1.8.v#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y, thm:1.6, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.v#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | Y exists
EDGE: thm:1.6 | source/paper.txt#prop-1.8-v@L482-L482 | X from Theorem 1.6
EDGE: def:xk | source/paper.txt#prop-1.8-v@L482-L482 | X is along {x_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.v#proof); locator approximate.

NODE: prop:1.8.law_z
KIND: theorem
TITLE: Y_{-1} has the law of Y
STATEMENT_SOURCE: source/paper.txt#prop-1.8.law_z@L484-L486
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_law_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y and Y_{-1} Busemann functions along {y_k}, {z_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: Y_{-1} has the same distribution as Y
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_law_z.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_law_z
FROZEN_ANCHOR_ID: thm.prop_1_8_law_z.v1
FROZEN_ABI_SHA256: 54ca531748bc67b9f84384ec5da21edadeb7bd392b6d1de2c4d176f714714029
DEPS: prop:1.8.law_z#proof, asm:weights, def:yVtx, def:BusemannAlong, def:zVtx, prop:1.8.exists_y, prop:1.8.exists_z
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.law_z#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: def:zVtx | source/paper.txt#prop-1.8@L484-L486 | vertices z_k
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L484-L486 | Y exists
EDGE: prop:1.8.exists_z | source/paper.txt#prop-1.8@L484-L486 | Y_{-1} exists
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.law_z#proof); locator approximate.

NODE: def:2.1
KIND: definition
TITLE: Planar map with missing edges (Definition 2.1)
STATEMENT_SOURCE: source/paper.txt#def-2.1@L547-L557
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a planar map with missing edges is a planar map whose edges are missing or non-missing, the missing edges lying on the boundary of the external face and not belonging to E(m); size s(m) = number of non-missing edges; directed with missing edges: an acyclic orientation of E(m) (missing edges unoriented); a source (sink) means no incoming (outgoing) non-missing edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P4: the reference orientation (west to east) of missing edges needed for face types is implicit; frozen KState carries it (AUTO-2).

NODE: def:2.2
KIND: definition
TITLE: Four boundaries of a finite map with missing edges (Definition 2.2)
STATEMENT_SOURCE: source/paper.txt#def-2.2@L573-L589
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a finite oriented planar map with missing edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: upper-left boundary and lower-right boundary: edges of E(m) on the external face boundary oriented with the external face immediately to the left (resp. right); upper-right (resp. lower-left) boundary: consecutive missing edges between the terminal (resp. initial) vertices of the upper-left and lower-right boundaries; with no missing edges and bipolar orientation they are called left and right boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.1 | source/paper.txt#def-2.2@L573-L574 | maps with missing edges
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:2.2#boundary-structure
KIND: step
TITLE: Boundary structure of KMSW maps
STATEMENT_SOURCE: source/paper.txt#four-segments@L568-L571
PROOF_SOURCE: source/paper.txt#four-segments@L568-L571
CONTRACT_ID: A.def.2.2.boundary-structure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a finite planar map with missing edges produced by the KMSW procedure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the external-face boundary of m is divided into four possibly empty segments of consecutive all-missing or all-non-missing edges, alternating when all are non-empty; the upper-left and lower-right boundaries are non-degenerate directed simple paths, the upper-right and lower-left boundaries are possibly degenerate simple paths
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2, def:runSteps
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.2@L576-L586 | the boundaries being described
EDGE: def:runSteps | source/paper.txt#four-segments@L568-L569 | the maps considered are those built by the KMSW procedure
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted for "all the maps we consider" (L568-571, L578-580, L584-586) without proof; an invariant of the construction (S1 Lean-relevant convention 3).

NODE: def:2.3#init
KIND: definition
TITLE: Initial state of the KMSW procedure
STATEMENT_SOURCE: source/paper.txt#def-2.3-init@L609-L611
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.3.init
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (m_0, lambda_0) is the map consisting of a single directed active edge lambda_0 drawn west to east; the only non-empty boundaries are the upper-left and lower-right boundaries, both equal to {lambda_0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.3-init@L609-L611 | boundaries of m_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:2.3#case-1a
KIND: definition
TITLE: KMSW step (1)(a): step (1,-1) with non-empty upper-right boundary
STATEMENT_SOURCE: source/paper.txt#def-2.3-1a@L652-L655
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.3.case-1a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(j) - Z(j-1) = (1,-1); upper-right boundary of m_{j-1} non-empty
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: take the missing edge of the upper-right boundary immediately east of lambda_{j-1}, add it to the edges, orient west to east and set lambda_j equal to it
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.3-1a@L652-L653 | upper-right boundary of m_{j-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P4: the first (next to lambda_{j-1}^+) upper-right edge is forced.

NODE: def:2.3#case-1b
KIND: definition
TITLE: KMSW step (1)(b): step (1,-1) with empty upper-right boundary
STATEMENT_SOURCE: source/paper.txt#def-2.3-1b@L656-L659
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.3.case-1b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(j) - Z(j-1) = (1,-1); upper-right boundary of m_{j-1} empty
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: add a new active edge lambda_j oriented west to east whose initial vertex is the terminal vertex of lambda_{j-1}; lambda_j lies on no non-external face
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.3-1b@L656-L657 | emptiness of the upper-right boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-Q1: the example "m_11 from m_10" in the text is case (1)(a), not (1)(b); only m_0 to m_1 is (1)(b). Figure/caption issue, no effect on statements.

NODE: def:2.3#case-2a
KIND: definition
TITLE: KMSW step (2)(a): step (-x,y) with at least x upper-left edges
STATEMENT_SOURCE: source/paper.txt#def-2.3-2a@L661-L669
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.3.case-2a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(j) - Z(j-1) = (-x,y), x,y in Z>=0; upper-left boundary of m_{j-1} excluding lambda_{j-1} contains at least x edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: add a face f_j of type (y+1,x+1): lambda_{j-1} with the x edges immediately west of it form its right boundary; its left boundary is a new path of y+1 edges, the first being lambda_j and the other y new missing edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.3-2a@L664-L665 | upper-left boundary of m_{j-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P4: placement of the y new missing edges (prepended to the upper-right boundary, closest-to-source convention) and their reference orientation are implicit in the text; forced reading adopted (AUTO-2).

NODE: def:2.3#case-2b
KIND: definition
TITLE: KMSW step (2)(b): step (-x,y) with s < x upper-left edges
STATEMENT_SOURCE: source/paper.txt#def-2.3-2b@L670-L675
PROOF_SOURCE: -
CONTRACT_ID: A.def.2.3.case-2b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(j) - Z(j-1) = (-x,y); upper-left boundary of m_{j-1} excluding lambda_{j-1} contains s < x edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: add a face f_j of type (y+1,x+1): lambda_{j-1} with the s edges immediately west of it and x-s new missing edges form its right boundary; left boundary as in case (2)(a)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#def-2.3-2b@L670-L671 | upper-left boundary of m_{j-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P4: the x-s new missing edges are prepended to the lower-left boundary (at the source end of the right boundary of f_j); implicit in the text; forced reading (AUTO-2). The chain of Remark 2.4 is excluded.

NODE: def:KState.step
KIND: definition
TITLE: One step of the KMSW procedure (Definition 2.3)
STATEMENT_SOURCE: source/paper.txt#def-KState.step@L604-L679
PROOF_SOURCE: -
CONTRACT_ID: paper.KState.step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m_{j-1}, lambda_{j-1}) a finite directed planar map with missing edges and active edge on the upper-left boundary; Z(j) - Z(j-1) in I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: given a state (m_{j-1}, lambda_{j-1}) and a step in I, the state (m_j, lambda_j) is obtained by the first applicable case (1)(a), (1)(b), (2)(a), (2)(b) of Definition 2.3 (missing edges carry the west-to-east reference orientation)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/KState_step.lean
FROZEN_DECL: BipolarBusemann.KState.step
FROZEN_ANCHOR_ID: def.KState.step.v1
FROZEN_ABI_SHA256: 88e4926d17b37eff9c3ffe3abcef67e30236a814849716c968caf8b8023af322
DEPS: def:Step, def:2.1, def:2.2, def:2.3#case-1a, def:2.3#case-1b, def:2.3#case-2a, def:2.3#case-2b
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#def-2.3@L604-L607 | increments in I (2.2)
EDGE: def:2.1 | source/paper.txt#def-2.3@L607-L608 | states are maps with missing edges
EDGE: def:2.2 | source/paper.txt#def-2.3@L612-L616 | cases refer to the four boundaries
EDGE: def:2.3#case-1a | source/paper.txt#def-2.3-1a@L652-L655 | case (1)(a)
EDGE: def:2.3#case-1b | source/paper.txt#def-2.3-1b@L656-L659 | case (1)(b)
EDGE: def:2.3#case-2a | source/paper.txt#def-2.3-2a@L661-L669 | case (2)(a)
EDGE: def:2.3#case-2b | source/paper.txt#def-2.3-2b@L670-L675 | case (2)(b)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-2: placement and reference orientation of new missing edges as in S1-P4. Also carries the convention paragraph L522-526 (maps drawn from south-west to north-east) and footnote 8 (L558-563) is recorded at thm:2.5#dictionary.

NODE: def:runSteps
KIND: definition
TITLE: The KMSW procedure applied to a step sequence (Definition 2.3, m = m_n)
STATEMENT_SOURCE: source/paper.txt#def-runSteps@L697-L698
PROOF_SOURCE: -
CONTRACT_ID: paper.runSteps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; Z : Z cap [0,n] -> Z^2 with increments in I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for n >= 0 and Z : Z cap [0,n] -> Z^2 with increments in I, m = m_n is obtained from m_0 by applying the one-step map for j = 1,...,n; it has size n+1 and depends only on the increments of Z (unchanged under Z -> Z + z)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/runSteps.lean
FROZEN_DECL: BipolarBusemann.runSteps
FROZEN_ANCHOR_ID: def.runSteps.v1
FROZEN_ABI_SHA256: 482712ced77935c144c050a7f245bb86ebae915af31470219152bacba354bafb
DEPS: def:KState.step, def:2.3#init
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#def-2.3@L612-L616 | inductive step
EDGE: def:2.3#init | source/paper.txt#def-2.3-init@L609-L611 | start from m_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Table range L697-698 is the shift-invariance remark; the procedure itself is L604-679 (see def:KState.step).

NODE: def:KReps
KIND: definition
TITLE: KMSW state represents a map class
STATEMENT_SOURCE: source/paper.txt#def-KReps@L702-L708
PROOF_SOURCE: -
CONTRACT_ID: paper.KReps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a KMSW state represents the isomorphism class c in M_{n,l,r} if some representative of c is isomorphic to the state map
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/KReps.lean
FROZEN_DECL: BipolarBusemann.KReps
FROZEN_ANCHOR_ID: def.KReps.v1
FROZEN_ABI_SHA256: cacc6aec8786e855b1c2220f80bb6f9f86fafca82f329e2d62ebc883c096b7f6
DEPS: def:runSteps, def:Mnlr
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#thm-2.5@L702-L705 | the map produced from a cone walk
EDGE: def:Mnlr | source/paper.txt#thm-2.5@L707-L708 | target class M_{n,l,r}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier for the statement of Theorem 2.5 (no separate source sentence).

NODE: def:ConeWalk
KIND: definition
TITLE: Cone walks of Theorem 2.5
STATEMENT_SOURCE: source/paper.txt#def-ConeWalk@L702-L706
PROOF_SOURCE: -
CONTRACT_ID: paper.ConeWalk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: walks with increments in I starting at (0,0), ending at (l-1, -r+1), with n-1 steps, always staying in [0,infinity) x [-r+1, infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/ConeWalk.lean
FROZEN_DECL: BipolarBusemann.ConeWalk
FROZEN_ANCHOR_ID: def.ConeWalk.v1
FROZEN_ABI_SHA256: 5de20d839fdd7359436e69828b8ee52bff4cb4a094ce4a607151f018fc898b88
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#thm-2.5@L705-L706 | increments in I
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:coneEvent
KIND: definition
TITLE: The cone event E(n,l,r), (2.3)
STATEMENT_SOURCE: source/paper.txt#def-coneEvent@L713-L715
PROOF_SOURCE: -
CONTRACT_ID: paper.coneEvent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E(n,l,r) = {Z(n-1) = (l-1, -r+1) and (Z(j)) for 0 <= j <= n-1 lies in [0,infinity) x [-r+1, infinity)} for the walk Z with i.i.d. nu increments and Z(0) = (0,0)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/coneEvent.lean
FROZEN_DECL: BipolarBusemann.coneEvent
FROZEN_ANCHOR_ID: def.coneEvent.v1
FROZEN_ABI_SHA256: 75b776c3d061b97223e1a737d360371f8823530311a77b19fffead5395e27251
DEPS: def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawZ | source/paper.txt#eq-2.3@L711-L715 | Z is the i.i.d. nu-walk with Z(0) = (0,0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:Weights.lawZ
KIND: definition
TITLE: Law of the bi-infinite i.i.d. walk Z
STATEMENT_SOURCE: source/paper.txt#def-Weights.lawZ@L697-L698
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights.lawZ
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Z : Z -> Z^2 random walk with i.i.d. increments of law nu and Z(0) = (0,0)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Weights_lawZ.lean
FROZEN_DECL: BipolarBusemann.Weights.lawZ
FROZEN_ANCHOR_ID: def.Weights.lawZ.v1
FROZEN_ABI_SHA256: 12965e1af8606c644f998ef122cbe6c3ea7a864c90a0cab685d109719b4b71d0
DEPS: def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | source/paper.txt#lawZ@L711-L712 | increment law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Table range L697-698; the defining sentence is L711-712 (Z : Z -> Z^2, i.i.d. nu, Z(0) = (0,0)).

NODE: def:Weights.lawN
KIND: definition
TITLE: Law of the one-sided i.i.d. walk
STATEMENT_SOURCE: source/paper.txt#def-Weights.lawN@L711-L712
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights.lawN
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Z restricted to [0,infinity) random walk starting at (0,0) with i.i.d. increments of law nu
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Weights_lawN.lean
FROZEN_DECL: BipolarBusemann.Weights.lawN
FROZEN_ANCHOR_ID: def.Weights.lawN.v1
FROZEN_ABI_SHA256: a5a9aab6c566a95b0f4c0837c886f2af02b825780bc68df37c616e45269b7d75
DEPS: def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | source/paper.txt#lawN@L689-L691 | increment law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The one-sided walk is the restriction of the walk of L711-712 to [0,infinity) (L689-691).

NODE: ext:kmsw19-bijection
KIND: external
TITLE: KMSW bijection [KMSW19, Theorem 2]
STATEMENT_SOURCE: external:KMSW19#thm2
PROOF_SOURCE: external:KMSW19#proof
CONTRACT_ID: A.ext.kmsw19-bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1 (in the conventions of KMSW19)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: bijection between length-(l-1) lattice paths in the nonnegative quadrant from (0,m) to (n,0) with increments (1,-1) and (-i,j), and bipolar-oriented planar maps with l total edges and m+1, n+1 edges on the west and east boundaries; a step (-i,j) is a face of degree i+j+2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ext: ID from the spec. Proof is in KMSW19 Section 2.2 (modelled by route thm:2.5#route-kmsw).

NODE: ext:kmsw19-cyclic-order
KIND: external
TITLE: [KMSW19, Section 1.2] cyclic order of edges at a vertex of a finite bipolar map
STATEMENT_SOURCE: external:KMSW19#sec1.2-cyclic-order
PROOF_SOURCE: external:KMSW19#sec1.2-cyclic-order
CONTRACT_ID: A.ext.kmsw19-cyclic-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: finite bipolar-oriented planar map with two boundary vertices
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: at each interior vertex the incident edges in cyclic order consist of one group of north-going edges followed by one group of south-going edges; each vertex other than the north pole has a unique west-most north-going edge
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: NEW ext: ID (not in the spec table); statement at kmsw19-v2.txt L100-125 (transcript lines near the NW-tree discussion).

NODE: thm:2.5#dictionary
KIND: step
TITLE: Dictionary between Definition 2.3 and the KMSW19 sewing construction (carrier change)
STATEMENT_SOURCE: source/paper.txt#footnote-8@L558-L563
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L285-L334
CONTRACT_ID: A.thm.2.5.dictionary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the maps with missing edges and active edge built by Definition 2.3 correspond to KMSW19 marked bipolar maps: reflection of footnote 8 (west/east and left/right swapped, edges drawn west to east), step (-x,y) of the paper is the move m_{x,y} of KMSW19 (face with y+1 left and x+1 right edges), start vertex is the initial vertex of the lower-left end, active vertex is lambda^+, missing edges correspond; paper coordinates (L,R) = (X, Y-(r-1)), paper l = KMSW east boundary, paper r = KMSW west boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, def:Mnlr
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#kmsw-remark@L697-L701 | the paper-side construction
EDGE: def:Mnlr | source/paper.txt#thm-2.5@L702-L708 | target maps and boundary lengths
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-Q4: the paper cites [KMSW19, Theorem 2] and only mentions the reflection in footnote 8; the dictionary was verified against a reference model, not derived. The inverse bijection remark L697-701 (general cone-free bijection) is EXCLUDED (S1-Q3).

NODE: thm:2.5#marked-inj
KIND: step
TITLE: Injectivity of the sewing map on arbitrary move sequences
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L335-L336
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345
CONTRACT_ID: A.thm.2.5.marked-inj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sequences of moves from {m_e} union {m_{i,j} : i,j >= 0}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the number of edges of the marked bipolar map determines the length of the sequence; the easternmost downward edge from the active vertex is the last edge adjoined, and it is the southernmost eastern edge of a face iff the last move was an m_{i,j}; so the last move and the preceding structure are recovered (injective)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#dictionary
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | argument is in the KMSW19 convention
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: KMSW19 Thm 1 (injective half). Easternmost downward edge = (in the paper convention) the rightmost incoming edge at the active vertex.

NODE: thm:2.5#marked-surj
KIND: step
TITLE: Surjectivity of the sewing map onto marked bipolar maps
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L335-L336
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L349
CONTRACT_ID: A.thm.2.5.marked-surj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a marked bipolar map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: repeatedly removing the last edge (and its face, if any) defines a sequence of moves whose image is the original marked bipolar map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#dictionary, thm:2.5#marked-inj
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L349 | argument is in the KMSW19 convention
EDGE: thm:2.5#marked-inj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L347 | identification of the last move from the easternmost downward edge
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: KMSW19 L346-349 does not argue that the structure left after removing the last edge/face is again a marked bipolar map (needed to continue the induction).

NODE: thm:2.5#coord-formulas
KIND: step
TITLE: Coordinates of the walk equal boundary counts
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363
CONTRACT_ID: A.thm.2.5.coord-formulas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: walk started at (0,m), not necessarily confined to the quadrant, with the corresponding moves
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by induction on t: X_t - X_0 = -1 + (number of non-missing edges on the eastern boundary) - (number of missing edges on the western boundary); Y_t - Y_0 = 1 + (number of missing edges on the eastern boundary) - (number of non-missing edges on the western boundary); in the paper convention these are (2.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, thm:2.5#dictionary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lemma-2.7@L790-L796 | paper-convention form (2.7) of the induction formulas
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363 | translation of coordinates and boundaries
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the paper (Lemma 2.7(1)) the formula is proved directly from Definition 2.3; the node records the KMSW19 inductive proof with that identification.

NODE: thm:2.5#reversal-symmetry
KIND: step
TITLE: Time reversal with face-parameter swap rotates the structure by 180 degrees
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376
CONTRACT_ID: A.thm.2.5.reversal-symmetry
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a sequence of moves m_e^{k_0+1} f_{i_1,j_1} m_e^{k_1+1} ... m_e^{k_q+1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the sequence reversed with each m_{i,j} replaced by m_{j,i} produces the same structure rotated by 180 degrees with the roles of start and active vertices exchanged (initial edge viewed as a vertex followed by an m_e move)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#dictionary, thm:2.5#marked-inj
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376 | argument in the KMSW19 convention
EDGE: thm:2.5#marked-inj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376 | sewing map on arbitrary sequences (face move f followed by m_e)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: KMSW19 L373-376 asserts "We then see that" without argument. In the paper convention: orientation reversal corresponds to the walk reversed in time with (-x,y) -> (-y,x) (S1 convention 11).

NODE: thm:2.5#forward-first
KIND: step
TITLE: First-coordinate half of the forward direction: start vertex stays at the pole
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367
CONTRACT_ID: A.thm.2.5.forward-first
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: walk started at (0,m)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the start vertex remains at the south pole iff the first coordinate always stays nonnegative; then there are no missing edges on the western boundary and the final number of non-missing edges on the eastern boundary is n+1 (paper: no lower-left missing edges iff L >= 0 throughout, and then the right/left boundary count is l)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#coord-formulas, lem:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#coord-formulas | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | the counts are read off the coordinate formula
EDGE: lem:2.7 | source/paper.txt#lemma-2.7-2@L799-L801 | lower-left boundary is increasing, so a missing edge stays missing and the equivalence holds
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The "precisely when" equivalence is used in both directions (forward and surjective parts). Monotonicity of missing edges (Lemma 2.7(2)) is not cited by KMSW19; recorded as the bridge.

NODE: thm:2.5#forward-second
KIND: step
TITLE: Second-coordinate half of the forward direction: active vertex at the pole
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380
CONTRACT_ID: A.thm.2.5.forward-second
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: walk started at (0,m)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by the reversal symmetry, the active vertex is at the north pole iff the second coordinate attains its minimum at the last step (it may also attain it earlier), and then the number of non-missing edges on the western boundary is m+1 (paper: no upper-right missing edges iff R(n-1) = min R, and then the number of boundary edges is r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#reversal-symmetry, thm:2.5#forward-first, thm:2.5#coord-formulas
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#reversal-symmetry | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L378 | reduces the second coordinate to the first by reversal
EDGE: thm:2.5#forward-first | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380 | same statement applied to the reversed walk
EDGE: thm:2.5#coord-formulas | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380 | boundary counts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:2.5#forward
KIND: step
TITLE: Forward part: the image of a cone walk is a map of M_{n,l,r}
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2@L352-L356
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L380
CONTRACT_ID: A.thm.2.5.forward
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1; a walk with increments in I from (0,0) to (l-1,-r+1) with n-1 steps in the cone
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the KMSW map of the walk has no missing edges, source and sink at the poles, n edges, left boundary length l and right boundary length r (bipolar-oriented planar map of M_{n,l,r}); a step (-x,y) creates a face of degree x+y+2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#forward-first, thm:2.5#forward-second, def:Mnlr
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#forward-first | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | no missing edges on the lower-left boundary; boundary count
EDGE: thm:2.5#forward-second | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380 | no missing edges on the upper-right boundary; boundary count
EDGE: def:Mnlr | source/paper.txt#thm-2.5@L707-L708 | membership in M_{n,l,r}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conversion to unmarked bipolar map when no edges are missing: KMSW19 L332-334.

NODE: thm:2.5#injective
KIND: step
TITLE: Injectivity of the restricted KMSW map on cone walks
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L335-L345
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345
CONTRACT_ID: A.thm.2.5.injective
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: two distinct cone walks give non-isomorphic maps (the restriction of the injective sewing map)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#marked-inj, thm:2.5#dictionary
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#marked-inj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | restriction of an injection
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | translation to the paper convention
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:2.5#surjective
KIND: step
TITLE: Surjectivity of the restricted KMSW map onto M_{n,l,r}
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2@L350-L356
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L349
CONTRACT_ID: A.thm.2.5.surjective
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: every bipolar-oriented planar map of size n with left boundary length l and right boundary length r (no missing edges) is the image of a unique-by-injectivity walk in the cone from (0,0) to (l-1,-r+1) with n-1 steps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#marked-surj, thm:2.5#forward-first, thm:2.5#forward-second, thm:2.5#dictionary
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#marked-surj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L349 | a move sequence exists for every marked bipolar map
EDGE: thm:2.5#forward-first | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | no missing edges forces the first coordinate to stay nonnegative
EDGE: thm:2.5#forward-second | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L377-L380 | no missing edges forces the second coordinate to end at its minimum, giving the endpoint (l-1,-r+1)
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2@L350-L356 | translation to the paper convention
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: KMSW19 states Theorem 2 as the restriction of the bijection; the only-if directions of the "precisely when" equivalences and the endpoint computation are not written out separately.

NODE: thm:2.5#route-cite
KIND: route
TITLE: Route: Theorem 2.5 as cited from [KMSW19, Theorem 2]
STATEMENT_SOURCE: source/paper.txt#thm-2.5-cite@L699-L708
PROOF_SOURCE: external:KMSW19#proof
CONTRACT_ID: A.thm.2.5.route-cite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the paper takes Theorem 2.5 as the (reflected) statement of [KMSW19, Theorem 2]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:kmsw19-bijection
ROUTES: -
ROUTE_FOR: thm:2.5
EDGE: ext:kmsw19-bijection | source/paper.txt#thm-2.5-cite@L702-L702 | cited statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper's own route (proof not given). Footnote 8 reflection is the only change.

NODE: thm:2.5#route-kmsw
KIND: route
TITLE: Route: Theorem 2.5 via the KMSW19 Section 2 proof
STATEMENT_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L282-L380
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L282-L380
CONTRACT_ID: A.thm.2.5.route-kmsw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: forward, injective and surjective parts of the KMSW19 proof, translated to the paper convention
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5#dictionary, thm:2.5#forward, thm:2.5#injective, thm:2.5#surjective
ROUTES: -
ROUTE_FOR: thm:2.5
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L285-L334 | convention transport
EDGE: thm:2.5#forward | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L380 | image of a cone walk lies in M_{n,l,r}
EDGE: thm:2.5#injective | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | injectivity
EDGE: thm:2.5#surjective | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L346-L349 | surjectivity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof expanded from KMSW19 Section 2.2 (Theorems 1 and 2), as recommended in S1-Q4.

NODE: thm:2.5
KIND: theorem
TITLE: KMSW bijection
STATEMENT_SOURCE: source/paper.txt#thm-2.5@L702-L708
PROOF_SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L282-L380
CONTRACT_ID: paper.thm_2_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1
SOURCE_QUANTIFIERS: n, l, r in Z>=1; then walks
SOURCE_CONCLUSION: the KMSW procedure of Definition 2.3 mapping Z : Z cap [0,n-1] -> Z^2 to m = m_{n-1} restricts to a bijection between walks with increments in I starting at (0,0), ending at (l-1,-r+1), with n-1 steps and staying in [0,infinity) x [-r+1, infinity), and bipolar-oriented planar maps (without missing edges) of size n with left boundary length l and right boundary length r
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/thm_2_5.lean
FROZEN_DECL: BipolarBusemann.thm_2_5
FROZEN_ANCHOR_ID: thm.thm_2_5.v1
FROZEN_ABI_SHA256: de13cf7887cc1d41c9ba113c511ac44b76cd796ae09aefd0301d7294bcf1637f
DEPS: def:runSteps, def:ConeWalk, def:Mnlr, def:KReps
ROUTES: thm:2.5#route-cite, thm:2.5#route-kmsw
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#thm-2.5@L702-L704 | the procedure restricted
EDGE: def:ConeWalk | source/paper.txt#thm-2.5@L705-L706 | source set of the bijection
EDGE: def:Mnlr | source/paper.txt#thm-2.5@L707-L708 | target set of the bijection
EDGE: def:KReps | source/paper.txt#thm-2.5@L702-L708 | map-class representation of the image
EDGE: thm:2.5#route-cite | source/paper.txt#thm-2.5-cite@L699-L701 | the paper cites [KMSW19, Theorem 2] and omits the proof
EDGE: thm:2.5#route-kmsw | source/paper.txt#thm-2.5-cite@L699-L701 | alternative: the proof of KMSW19 Section 2.2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two routes: the paper cites [KMSW19, Theorem 2]; route-kmsw expands the KMSW19 Section 2 proof. Footnote 9 (L727): the maps have no missing edges.

NODE: cor:2.6#image-in-M
KIND: step
TITLE: The conditioned image lies in M_{n,l,r} and M_{n,l,r} is non-empty
STATEMENT_SOURCE: source/paper.txt#cor-2.6-proof@L738-L741
PROOF_SOURCE: source/paper.txt#cor-2.6-proof@L738-L741
CONTRACT_ID: A.cor.2.6.image-in-M
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1; P[E(n,l,r)] > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: under E(n,l,r) the image M_n of Z restricted to [0,n-1] almost surely belongs to M_{n,l,r}; in particular M_{n,l,r} is non-empty
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5, def:coneEvent
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5 | source/paper.txt#cor-2.6-proof@L739-L740 | forward part of the bijection
EDGE: def:coneEvent | source/paper.txt#cor-2.6-proof@L739-L740 | event E(n,l,r) characterises cone walks
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:2.4
KIND: display
TITLE: Conditional probability of a map equals product of step probabilities, (2.4)
STATEMENT_SOURCE: source/paper.txt#eq-2.4@L742-L753
PROOF_SOURCE: source/paper.txt#eq-2.4@L742-L753
CONTRACT_ID: A.eq.2.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1; P[E(n,l,r)] > 0; m in M_{n,l,r}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[M_n = m given E(n,l,r)] = P[Z restricted to [0,n-1] equals the unique walk of m given E(n,l,r)] = P[E(n,l,r)]^{-1} prod_{j=1}^{n-1} nu(Z(j) - Z(j-1))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5, def:coneEvent, def:Weights.lawZ, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5 | source/paper.txt#eq-2.4@L742-L745 | the unique cone walk (bijection) associated with m
EDGE: def:coneEvent | source/paper.txt#eq-2.4@L745-L748 | conditioning event
EDGE: def:Weights.lawZ | source/paper.txt#eq-2.4@L746-L753 | i.i.d. increments give the product form
EDGE: def:Weights.nu | source/paper.txt#eq-2.4@L750-L751 | step probabilities
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses injectivity (uniqueness of the walk) and that the walk lies in E(n,l,r), so the conditional probability equals the unconditional probability divided by P[E].

NODE: eq:2.5
KIND: display
TITLE: Product of step probabilities in terms of face counts, (2.5)
STATEMENT_SOURCE: source/paper.txt#eq-2.5@L756-L767
PROOF_SOURCE: source/paper.txt#eq-2.5@L756-L767
CONTRACT_ID: A.eq.2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1; walk Z with n-1 steps in I; #(-x,y) the number of steps (-x,y), x,y in Z>=0 or x = y = -1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the sum of #(-x,y) over x,y in Z>=0 and x = y = -1 is n-1, and prod_j nu(Z(j)-Z(j-1)) = c^{#(1,-1)} prod_{x,y>=0} (c omega_{y+1,x+1})^{#(-x,y)} = c^{n-1} prod_{x,y>=0} (omega_{y+1,x+1})^{#(-x,y)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.4, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.4 | source/paper.txt#eq-2.5@L756-L760 | product being rewritten
EDGE: def:Weights.nu | source/paper.txt#eq-2.5@L757-L760 | (1.7)-(1.8): nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-T1: the printed exponent c^{#(-1,1)} should read c^{#(1,-1)}; the total exponent n-1 and (2.6) are unaffected.

NODE: cor:2.6#face-count
KIND: step
TITLE: Steps (-x,y) correspond bijectively to faces of type (y+1,x+1)
STATEMENT_SOURCE: source/paper.txt#face-count@L770-L774
PROOF_SOURCE: source/paper.txt#face-count@L770-L774
CONTRACT_ID: A.cor.2.6.face-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_{n,l,r} the image of a cone walk
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: each step (-x,y) of the walk corresponds to a unique face of type (y+1,x+1) in m, and #(-x,y) equals f_{y+1,x+1}(m) (number of non-external faces of that type)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:KState.step, thm:2.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#face-count@L770-L773 | cases (2)(a),(2)(b) add exactly one face f_j of type (y+1,x+1) per step (-x,y); cases (1) add none
EDGE: thm:2.5 | source/paper.txt#face-count@L770-L772 | the map m is the image of its walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor-level: "it follows from the KMSW procedure"; the converse that every non-external face of m arises from a step (no other faces are created) is not spelled out (verified by S1 reference model: face types equal the multiset of (y+1,x+1)).

NODE: eq:2.6
KIND: display
TITLE: Conditional law in terms of face counts, (2.6)
STATEMENT_SOURCE: source/paper.txt#eq-2.6@L774-L778
PROOF_SOURCE: source/paper.txt#eq-2.6@L774-L778
CONTRACT_ID: A.eq.2.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z>=1; P[E(n,l,r)] > 0; m in M_{n,l,r}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[M_n = m given E(n,l,r)] = (c^{n-1} / P[E(n,l,r)]) prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.5, cor:2.6#face-count
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.5 | source/paper.txt#eq-2.6@L774-L775 | combined with (2.4)
EDGE: cor:2.6#face-count | source/paper.txt#eq-2.6@L774-L775 | replace #(-x,y) by f_{y+1,x+1}(m)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: cor:2.6#compare-1.2
KIND: step
TITLE: Comparison of (2.6) with (1.2): law and normalizing constant
STATEMENT_SOURCE: source/paper.txt#cor-2.6-conclusion@L781-L781
PROOF_SOURCE: source/paper.txt#cor-2.6-conclusion@L781-L781
CONTRACT_ID: A.cor.2.6.compare-1.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as Corollary 2.6
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the law of M_n given E(n,l,r) equals the law (1.2) of the random Omega-weighted map of size n with boundary lengths l, r, and C_{n,l,r} = P[E(n,l,r)] / c^{n-1} > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.6, def:Weights.lawMn, cor:2.6#image-in-M
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.6 | source/paper.txt#cor-2.6-conclusion@L781-L781 | the explicit conditional probabilities
EDGE: def:Weights.lawMn | source/paper.txt#cor-2.6-conclusion@L781-L781 | comparison with (1.2)
EDGE: cor:2.6#image-in-M | source/paper.txt#cor-2.6-proof@L739-L741 | support is M_{n,l,r}, so both are probability laws on the same set
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P12: the hypothesis P[E] > 0 is equivalent to positivity of the weight sum in footnote 4 by (2.4)-(2.6); not stated in the text. S1-P1: "c < infinity" read as 0 < c <= 1.

NODE: cor:2.6
KIND: corollary
TITLE: KMSW encoding of the Omega-weighted map of fixed size
STATEMENT_SOURCE: source/paper.txt#cor-2.6@L719-L735
PROOF_SOURCE: source/paper.txt#cor-2.6-proof@L738-L781
CONTRACT_ID: paper.cor_2_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); n, l, r in Z>=1; nu the step law (1.8); P[E(n,l,r)] > 0
SOURCE_QUANTIFIERS: n, l, r in Z>=1; then Omega
SOURCE_CONCLUSION: conditioned on E(n,l,r), the image M_n of Z restricted to [0,n-1] under the KMSW procedure has the distribution of the random Omega-weighted bipolar-oriented planar map of size n with l left and r right boundary edges (Definition 1.3); moreover C_{n,l,r} = P[E(n,l,r)] / c^{n-1} with c = (1 + sum omega_{a,b})^{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/cor_2_6.lean
FROZEN_DECL: BipolarBusemann.cor_2_6
FROZEN_ANCHOR_ID: thm.cor_2_6.v1
FROZEN_ABI_SHA256: ba77f1a841eeb0bfd9013409e4b36233747ef0968cd2fe7f976fd1c7e25dcacf
DEPS: cor:2.6#image-in-M, cor:2.6#compare-1.2, def:coneEvent, def:Weights.lawMn, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: cor:2.6#image-in-M | source/paper.txt#cor-2.6-proof@L738-L741 | support of the image
EDGE: cor:2.6#compare-1.2 | source/paper.txt#cor-2.6-conclusion@L781-L781 | final comparison with (1.2)
EDGE: def:coneEvent | source/paper.txt#cor-2.6@L719-L724 | conditioning event
EDGE: def:Weights.lawMn | source/paper.txt#cor-2.6@L724-L726 | target law
EDGE: asm:weights | source/paper.txt#cor-2.6@L719-L721 | weights satisfying (1.3)-(1.5)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The parenthetical "(which, as a consequence, satisfies (1.9))" is a remark; eq:1.9 is not a dependency here.

NODE: lem:2.7#induction-b
KIND: step
TITLE: Properties (1), (2), (4) by induction on b
STATEMENT_SOURCE: source/paper.txt#lemma-2.7-proof@L810-L811
PROOF_SOURCE: source/paper.txt#lemma-2.7-proof@L810-L811
CONTRACT_ID: A.lem.2.7.induction-b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; walk Z = (L,R) with increments in I; a fixed
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: properties (1) (boundary lengths (2.7)), (2) (lower-left/lower-right boundaries increasing in b), (4) (vertices of the lower-left boundary are sources, of the upper-right boundary are sinks) hold, by induction on b increasing from a
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, def:KState.step, def:2.2, def:2.2#boundary-structure
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#lemma-2.7-proof@L810-L811 | m_{a,b} built from Z restricted to [a,b]
EDGE: def:KState.step | source/paper.txt#lemma-2.7-proof@L810-L811 | case analysis of the inductive step
EDGE: def:2.2 | source/paper.txt#lemma-2.7-proof@L810-L811 | boundary counts
EDGE: def:2.2#boundary-structure | source/paper.txt#lemma-2.7-proof@L810-L811 | boundaries are the described segments
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P9: "increasing in b" compares maps defined up to isomorphism; the identification of edges across (a,b) (labels along the construction) is implicit.

NODE: lem:2.7#induction-a
KIND: step
TITLE: Property (3) by induction on a
STATEMENT_SOURCE: source/paper.txt#lemma-2.7-proof@L811-L812
PROOF_SOURCE: source/paper.txt#lemma-2.7-proof@L811-L812
CONTRACT_ID: A.lem.2.7.induction-a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; walk Z with increments in I; b fixed
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the upper-left (resp. upper-right) boundary of m_{a,b} is decreasing in a in [0,b], by induction on a decreasing from b
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, def:KState.step, def:2.2#boundary-structure
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#lemma-2.7-proof@L811-L812 | m_{a,b} built from Z restricted to [a,b]
EDGE: def:KState.step | source/paper.txt#lemma-2.7-proof@L811-L812 | case analysis of the inductive step in decreasing a
EDGE: def:2.2#boundary-structure | source/paper.txt#lemma-2.7-proof@L811-L812 | boundaries are the described segments
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P9: m_{a+1,b} is not a submap of m_{a,b} as a map with missing edges (an edge missing in m_{a+1,b} may be non-missing in m_{a,b}; a step (1,-1) may be case (1)(b) in m_{a+1,b} and (1)(a) in m_{a,b}); the statement holds as: labels of the upper-left boundary of m_{a+1,b} form a suffix, those of the upper-right boundary a prefix.

NODE: lem:2.7
KIND: lemma
TITLE: Properties of the KMSW procedure (boundary sizes and monotonicity)
STATEMENT_SOURCE: source/paper.txt#lemma-2.7@L786-L808
PROOF_SOURCE: source/paper.txt#lemma-2.7-proof@L810-L812
CONTRACT_ID: A.lem.2.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; Z = (L,R) : Z cap [0,n] -> Z^2 with increments in I; m_{a,b} the map with missing edges built from Z restricted to [a,b], 0 <= a <= b <= n
SOURCE_QUANTIFIERS: n; Z; then a <= b
SOURCE_CONCLUSION: (1) #lower-left m_{a,b} = L(a) - min_{a<=j<=b} L(j), #lower-right m_{a,b} = R(a) - min R(j) + 1, #upper-left m_{a,b} = L(b) - min L(j) + 1, #upper-right m_{a,b} = R(b) - min R(j) (2.7); (2) lower-left (resp. lower-right) boundary increasing in b; (3) upper-left (resp. upper-right) boundary decreasing in a; (4) every vertex on the lower-left (resp. upper-right) boundary is a source (resp. sink) in m_{a,b}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7#induction-b, lem:2.7#induction-a
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7#induction-b | source/paper.txt#lemma-2.7-proof@L810-L811 | properties (1), (2), (4)
EDGE: lem:2.7#induction-a | source/paper.txt#lemma-2.7-proof@L811-L812 | property (3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Edge identification across (a,b) (S1-P9) is a SOURCE_GAP recorded on the induction steps.

NODE: lem:2.8#reduction
KIND: step
TITLE: Reduction to s = 0, t = n by restricting the walk to [s,t]
STATEMENT_SOURCE: source/paper.txt#lemma-2.8-proof@L832-L834
PROOF_SOURCE: source/paper.txt#lemma-2.8-proof@L832-L834
CONTRACT_ID: A.lem.2.8.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; walk Z; s <= t in [0,n]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the endpoint coincidences lambda_s^- = lambda_t^- (resp. lambda_s^+ = lambda_t^+) in m_{0,t} are those of the first and last active edges of the map built from Z restricted to [s,t]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#lemma-2.8-proof@L832-L833 | procedure applied to Z restricted to [s,t]
EDGE: def:KState.step | source/paper.txt#lemma-2.8-proof@L832-L833 | vertices are never merged by later steps (each step glues a face along a simple path)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P10: the reduction implicitly claims that lambda_s^- = lambda_t^- in m_{0,t} iff the same holds in m_{s,t} (via the shift-invariance of the procedure and vertices never being merged); not argued.

NODE: lem:2.8#criterion
KIND: step
TITLE: Endpoint criterion (2.9)
STATEMENT_SOURCE: source/paper.txt#eq-2.9@L834-L838
PROOF_SOURCE: source/paper.txt#eq-2.9@L834-L838
CONTRACT_ID: A.lem.2.8.criterion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: map m_n built from Z restricted to [0,n]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lambda_0^- = lambda_n^- (resp. lambda_0^+ = lambda_n^+) iff #lower-left m_n = 0 and #upper-left m_n = 1 (resp. #lower-right m_n = 1 and #upper-right m_n = 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.2, def:2.2#boundary-structure
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#eq-2.9@L834-L838 | the four boundaries
EDGE: def:2.2#boundary-structure | source/paper.txt#eq-2.9@L834-L838 | boundaries as directed simple paths: upper-left path from lambda_0^- cannot return (acyclicity)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P10: the reverse direction of the iff uses acyclicity (an upper-left path of length >= 2 from lambda_0^- cannot return to it); not written in the source.

NODE: lem:2.8
KIND: lemma
TITLE: Coincidence of endpoints of active edges
STATEMENT_SOURCE: source/paper.txt#lemma-2.8@L816-L828
PROOF_SOURCE: source/paper.txt#lemma-2.8-proof@L832-L840
CONTRACT_ID: A.lem.2.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0; Z = (L,R) : Z cap [0,n] -> Z^2 with increments in I; {(m_j, lambda_j)}_{0<=j<=n} the KMSW sequence; s <= t in Z cap [0,n]
SOURCE_QUANTIFIERS: n; Z; s <= t
SOURCE_CONCLUSION: lambda_s^- = lambda_t^- (resp. lambda_s^+ = lambda_t^+) iff L(s) = L(t) = min_{s<=j<=t} L(j) (resp. R(s) = R(t) = min_{s<=j<=t} R(j)) (2.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8#reduction, lem:2.8#criterion, lem:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8#reduction | source/paper.txt#lemma-2.8-proof@L832-L834 | reduce to s = 0, t = n
EDGE: lem:2.8#criterion | source/paper.txt#eq-2.9@L834-L840 | translate coincidence into boundary sizes
EDGE: lem:2.7 | source/paper.txt#lemma-2.8-proof@L838-L840 | conclusion follows from Lemma 2.7(1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Expected consumers outside slice A (slice B); none in slice A.

NODE: def:2.9#forward-union
KIND: step
TITLE: Increasing union m_{n,infinity} (and m_{-infinity,n}) of finite stages; missing edges become non-missing
STATEMENT_SOURCE: source/paper.txt#def-2.9-forward@L854-L867
PROOF_SOURCE: source/paper.txt#def-2.9-forward@L854-L867
CONTRACT_ID: B.def-2.9-forward-union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z : Z>=n -> Z^2 (resp. Z<=n) with increments in I; stages (m_{n,j}, lambda_j) built from Z restricted to [n,j] by the finite KMSW procedure
SOURCE_QUANTIFIERS: n in Z; j >= n (resp. j <= n)
SOURCE_CONCLUSION: (m_{n,infinity}, lambda_n) is the increasing union of the stages (m_{n,j}, lambda_j)_{j>=n}, rooted at lambda_n; a missing edge of m_{n,j} identified with a non-missing edge of m_{n,j'} (j <= j') becomes non-missing in m_{n,infinity}; the same for m_{-infinity,n} = increasing union of (m_{j,n}, lambda_n), j <= n, with Z restricted to [j,n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:stage, def:2.2, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:stage | source/paper.txt#def-2.9-forward@L855-L858 | the stages m_{n,j} are the finite KMSW maps of Z on [n,j]
EDGE: def:2.2 | source/paper.txt#def-2.9-forward@L861-L862 | missing-edge status and boundaries of the stages
EDGE: def:KState.step | source/paper.txt#def-2.9-forward@L855-L858 | finite KMSW step of Definition 2.3 builds each stage
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (limit/union step). SOURCE_GAP: S2-P2(a),(c): for the forward union the stages are nested under the same labels (only upper-right edges change status) and the union is a union of rotation systems with open corners; the paper states neither. The backward union needs the identification def:2.9#identification.

NODE: def:2.9#identification
KIND: step
TITLE: Identification of edges of m_{n,T} with edges of m_{n',T} for n' < n (backward union)
STATEMENT_SOURCE: source/paper.txt#def-2.9-ident@L868-L876
PROOF_SOURCE: source/paper.txt#def-2.9-ident@L868-L876
CONTRACT_ID: B.def-2.9-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z : Z -> Z^2 with increments in I; n' <= n <= T
SOURCE_QUANTIFIERS: n' <= n <= T
SOURCE_CONCLUSION: there is an injective embedding of E(m_{n,T}) into E(m_{n',T}) (lambda_t to lambda_t, and i-th edge of the right/left boundary path of the face created at step t to the i-th edge of the same path in the bigger map), compatible with the KMSW cases; under it lower-left missing edges of the small map go to missing lower-left edges of the big map or to non-missing lambda_s with s < n; this is the rule behind "if a missing edge is identified with a non-missing edge it becomes non-missing" in the backward union
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:stage, def:KState.step, lem:2.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:stage | source/paper.txt#def-2.9-ident@L868-L872 | the maps being compared are stages
EDGE: def:KState.step | source/paper.txt#def-2.9-ident@L868-L872 | the face created at step t and its boundary paths come from Definition 2.3
EDGE: lem:2.8 | source/paper.txt#def-2.9-ident@L868-L872 | endpoints of active edges are glued exactly when running minima coincide
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2(b): the paper says "if a missing edge is identified with a non-missing edge" but never states the identification across different starting times; the consistent rule is positional (S2 P2). Used by the backward union, the whole-plane union and Lemma 2.13.

NODE: def:2.9#biinfinite-union
KIND: step
TITLE: Whole-plane map m_{-infinity,infinity} as increasing union of the m_{n,infinity}, n <= 0
STATEMENT_SOURCE: source/paper.txt#def-2.9-biinf@L868-L876
PROOF_SOURCE: source/paper.txt#def-2.9-biinf@L868-L876
CONTRACT_ID: B.def-2.9-biinfinite-union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z : Z -> Z^2 bi-infinite with increments in I
SOURCE_QUANTIFIERS: n <= 0
SOURCE_CONCLUSION: (m_{-infinity,infinity}, lambda_0) is the increasing union over n <= 0 of the maps (m_{n,infinity}, lambda_n) (each built from Z restricted to [n,infinity)), rooted at lambda_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9#forward-union, def:2.9#identification
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9#forward-union | source/paper.txt#def-2.9-biinf@L868-L872 | each m_{n,infinity} is the forward infinite union
EDGE: def:2.9#identification | source/paper.txt#def-2.9-biinf@L873-L876 | the union in the starting time n needs the edge identification
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (infinite union; carrier change half-plane to whole-plane).

NODE: def:2.9
KIND: definition
TITLE: Infinite KMSW procedure (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def-2.9@L854-L876
PROOF_SOURCE: source/paper.txt#def-2.9@L854-L876
CONTRACT_ID: B.def-2.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: Z : Z>=n -> Z^2, Z : Z<=n -> Z^2 or Z : Z -> Z^2 with increments in I
SOURCE_CONCLUSION: for every n in Z the KMSW procedure is defined for the one-sided walks (maps m_{n,infinity} resp. m_{-infinity,n}) and for bi-infinite walks (map m_{-infinity,infinity}, rooted at lambda_0), as increasing unions of finite stages
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:stage, def:2.9#forward-union, def:2.9#identification, def:2.9#biinfinite-union, def:HalfPlane, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: def:stage | source/paper.txt#def-2.9@L854-L858 | the finite stages (m_{n,j}, lambda_j)
EDGE: def:2.9#forward-union | source/paper.txt#def-2.9@L854-L867 | first two paragraphs
EDGE: def:2.9#identification | source/paper.txt#def-2.9@L868-L876 | edge identification across starting times
EDGE: def:2.9#biinfinite-union | source/paper.txt#def-2.9@L868-L876 | third paragraph
EDGE: def:HalfPlane | source/paper.txt#def-2.9@L847-L876 | vertex set of the half-plane maps
EDGE: def:Vtx | source/paper.txt#def-2.9@L868-L876 | vertex set of the whole-plane map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node; frozen definition anchors def:stage, def:HalfPlane, def:Vtx carry the Lean carriers. The three paragraphs of the definition are the step nodes.

NODE: def:stage
KIND: definition
TITLE: The stage m_{a,a+k} of the KMSW procedure for a two-sided step sequence (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def-2.9@L847-L856
PROOF_SOURCE: source/paper.txt#def-2.9@L847-L856
CONTRACT_ID: paper.stage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a in Z; k in Z>=0; a step sequence with increments in I
SOURCE_QUANTIFIERS: a in Z; k in N
SOURCE_CONCLUSION: m_{a,a+k} is the finite map with an active edge built from the first k steps after time a by the finite KMSW procedure applied to the initial edge lambda_a
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/stage.lean
FROZEN_DECL: BipolarBusemann.stage
FROZEN_ANCHOR_ID: def.stage.v1
FROZEN_ABI_SHA256: 3e15bb2f0593cf62c4a532b063470b7527fa132204445bcab1f06b355ea2d680
DEPS: def:runSteps, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#def-2.9@L855-L858 | finite KMSW procedure applied to Z restricted to an interval
EDGE: def:KState.step | source/paper.txt#def-2.9@L855-L858 | the one-step map of Definition 2.3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:HalfPlane
KIND: definition
TITLE: Vertex set of the half-plane map M_{a,infinity} (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def-2.9@L847-L876
PROOF_SOURCE: source/paper.txt#def-2.9@L847-L876
CONTRACT_ID: paper.HalfPlane
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a step sequence zeta with increments in I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the vertex set of the half-plane map M_{a,infinity} built from the step sequence by the infinite KMSW procedure
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/HalfPlane.lean
FROZEN_DECL: BipolarBusemann.HalfPlane
FROZEN_ANCHOR_ID: def.HalfPlane.v1
FROZEN_ABI_SHA256: 50f598b9c15ee13675850ef1bcde9ac387727cb3927964ce51c2ed1e8fff8c44
DEPS: def:2.9#forward-union
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9#forward-union | source/paper.txt#def-2.9@L855-L862 | the vertices are those of the increasing union of the stages
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor. Slice A has an inbound edge from def:M0inf and def:BusemannAlong to this node.

NODE: def:Vtx
KIND: definition
TITLE: Vertex set of the whole-plane map M_{-infinity,infinity} (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def-2.9@L868-L876
PROOF_SOURCE: source/paper.txt#def-2.9@L868-L876
CONTRACT_ID: paper.Vtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a bi-infinite step sequence xi with increments in I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the vertex set of M_{-infinity,infinity}: endpoints of the edges lambda_j, j in Z, modulo the identification of endpoints of Lemma 2.8
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/Vtx.lean
FROZEN_DECL: BipolarBusemann.Vtx
FROZEN_ANCHOR_ID: def.Vtx.v1
FROZEN_ABI_SHA256: f24cbef5dda3c3fff92bc02b507e65d49fea47684cbe300d0ae147d97b9a8ddf
DEPS: def:2.9#biinfinite-union, lem:2.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9#biinfinite-union | source/paper.txt#def-2.9@L868-L876 | vertices of the increasing union
EDGE: lem:2.8 | source/paper.txt#def-2.9@L868-L876 | two endpoints are identified iff the running-minimum condition (2.8) holds
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor. Slice A nodes def:1.2.lrpaths and def:1.4#geometric depend on this node (inbound edges from slice A; not added here).

NODE: eq:2.10
KIND: display
TITLE: Oscillation of the encoding walk, (2.10)
STATEMENT_SOURCE: source/paper.txt#eq-2.10@L881-L887
PROOF_SOURCE: source/paper.txt#eq-2.10@L881-L887
CONTRACT_ID: B.eq-2.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z : Z -> Z^2 bi-infinite random walk with i.i.d. increments of law nu in (1.8); Omega satisfies (1.3)-(1.5)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: inf_{n->infinity} L(n) = inf L(-n) = inf R(n) = inf R(-n) = -infinity and sup_{n->infinity} L(n) = sup L(-n) = sup R(n) = sup R(-n) = +infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.9, def:Weights.lawZ, ext:rw-oscillation
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-2.10@L881-L887 | non-degeneracy (1.3) and mean zero (1.4) of nu make each coordinate a non-degenerate mean-zero walk
EDGE: eq:1.9 | source/paper.txt#eq-2.10@L881-L887 | mean zero of the coordinates L and R
EDGE: def:Weights.lawZ | source/paper.txt#eq-2.10@L881-L887 | the walk Z is the bi-infinite i.i.d. walk
EDGE: ext:rw-oscillation | source/paper.txt#eq-2.10@L881-L887 | standard fact that a non-degenerate mean-zero real random walk has liminf -infinity and limsup +infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3(i), paper asserts (2.10) as "the key feature" without proof (cited fact is standard; the four -infinity statements are exactly the a.s. event used in Remark 2.10 and Lemma 2.13, the +infinity line is used nowhere in 2.10/2.13 per S2). The negative-time coordinates are the time reversal of a mean-zero walk.

NODE: rem:2.10#lower-boundaries
KIND: step
TITLE: Lower-left and lower-right boundaries of m_{n,j} increase to infinite sets
STATEMENT_SOURCE: source/paper.txt#rem-2.10-lower@L890-L894
PROOF_SOURCE: source/paper.txt#rem-2.10-lower@L890-L894
CONTRACT_ID: B.rem-2.10-lower-boundaries
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: the lower-left boundaries and lower-right boundaries of m_{n,j}, j >= n, are increasing sequences of sets that increase to infinite sets, the infinite lower-left boundary and lower-right boundary of m_{n,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, eq:2.10, def:2.9#forward-union
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#rem-2.10-lower@L890-L893 | parts (1) (sizes, with inf L = -infinity) and (2) (monotonicity)
EDGE: eq:2.10 | source/paper.txt#rem-2.10-lower@L891-L893 | running minima of L and R diverge so the sizes tend to infinity
EDGE: def:2.9#forward-union | source/paper.txt#rem-2.10-lower@L893-L894 | limits are boundaries of the union m_{n,infinity}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.10 claim (R2: substantive content of Remark 2.10 is formalized).

NODE: rem:2.10#upper-boundaries-vanish
KIND: step
TITLE: Upper boundaries return to {lambda_j} resp. the empty set infinitely often, so no edge stays on them forever
STATEMENT_SOURCE: source/paper.txt#rem-2.10-upper@L894-L898
PROOF_SOURCE: source/paper.txt#rem-2.10-upper@L894-L898
CONTRACT_ID: B.rem-2.10-upper-boundaries-vanish
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: there are infinitely many j >= n with upper-left boundary of m_{n,j} equal to {lambda_j} and infinitely many j >= n with upper-right boundary of m_{n,j} empty; hence no edge or missing edge stays on the upper-left or upper-right boundary of m_{n,j} for infinitely many j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, eq:2.10, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#rem-2.10-upper@L894-L896 | part (1): boundary sizes in terms of running minima
EDGE: eq:2.10 | source/paper.txt#rem-2.10-upper@L894-L896 | infinitely many new running minima of L and R
EDGE: def:KState.step | source/paper.txt#rem-2.10-upper@L896-L898 | Definition 2.3: edges leave the upper boundaries and never return
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.10 claim.

NODE: rem:2.10#finite-degree
KIND: step
TITLE: m_{n,infinity} has no vertex of infinite degree and no missing edges beyond the union of the lower-left boundaries
STATEMENT_SOURCE: source/paper.txt#rem-2.10-degree@L896-L900
PROOF_SOURCE: source/paper.txt#rem-2.10-degree@L896-L900
CONTRACT_ID: B.rem-2.10-finite-degree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: m_{n,infinity} has no vertex with infinite degree and has no missing edges other than those in the union over j >= n of the lower-left boundaries of m_{n,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:2.10#upper-boundaries-vanish, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#upper-boundaries-vanish | source/paper.txt#rem-2.10-degree@L896-L898 | no edge remains on the upper boundaries
EDGE: def:KState.step | source/paper.txt#rem-2.10-degree@L896-L900 | edges are attached to a vertex only while it is on the upper boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3(iv): the paper argues from "no edge stays on the upper boundaries forever"; the missing piece is that edges attach to a vertex only while it is on the upper boundary, except for the initial vertex of the upper-left boundary, which keeps receiving edges until the next new running minimum of L.

NODE: rem:2.10#half-plane
KIND: step
TITLE: m_{n,infinity} and m_{-infinity,n} are half-plane infinite maps with missing boundary edges
STATEMENT_SOURCE: source/paper.txt#rem-2.10-half@L899-L904
PROOF_SOURCE: source/paper.txt#rem-2.10-half@L899-L904
CONTRACT_ID: B.rem-2.10-half-plane
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: m_{n,infinity} is a half-plane infinite planar map with missing edges on its infinite lower-left boundary, with boundary the union of the lower-left and lower-right boundaries; symmetrically m_{-infinity,n} is a half-plane infinite planar map with missing edges on its infinite upper-right boundary, with boundary the union of the upper-right and upper-left boundaries
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:2.10#lower-boundaries, rem:2.10#finite-degree, def:2.9#identification
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#lower-boundaries | source/paper.txt#rem-2.10-half@L899-L901 | the boundary of m_{n,infinity} consists of the infinite lower-left and lower-right boundaries
EDGE: rem:2.10#finite-degree | source/paper.txt#rem-2.10-half@L899-L901 | local finiteness and location of missing edges
EDGE: def:2.9#identification | source/paper.txt#rem-2.10-half@L902-L904 | the backward case uses the union in the starting time
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.10 claim; the backward half is symmetric (upper-right, upper-left boundaries) and is not separated.

NODE: rem:2.10#whole-plane
KIND: step
TITLE: m_{-infinity,infinity} is a whole-plane map with no missing edges, obtained by gluing m_{0,infinity} and m_{-infinity,0}
STATEMENT_SOURCE: source/paper.txt#rem-2.10-whole@L905-L908
PROOF_SOURCE: source/paper.txt#rem-2.10-whole@L905-L908
CONTRACT_ID: B.rem-2.10-whole-plane
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-infinite walk with (2.10)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m_{-infinity,infinity} is a whole-plane infinite planar map without missing edges; it is obtained by gluing m_{0,infinity} and m_{-infinity,0} edge by edge along their boundaries identifying the common root edge lambda_0, with lower-right boundary of m_{0,infinity} equal to {lambda_0} union upper-right boundary of m_{-infinity,0} and lower-left boundary of m_{0,infinity} union {lambda_0} equal to upper-left boundary of m_{-infinity,0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:2.10#half-plane, def:2.9#biinfinite-union, def:2.9#identification
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#half-plane | source/paper.txt#rem-2.10-whole@L905-L908 | the two half-plane maps being glued
EDGE: def:2.9#biinfinite-union | source/paper.txt#rem-2.10-whole@L905-L906 | whole-plane map as the union
EDGE: def:2.9#identification | source/paper.txt#rem-2.10-whole@L906-L908 | the gluing is the identification along the boundaries
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.10 claim; the boundary-path consequences L908-912 (n=0 case) are covered by lem:2.13.boundaries and lem:2.13.submap.

NODE: prop:2.11#acyclic
KIND: step
TITLE: M_{-infinity,infinity} has an acyclic orientation
STATEMENT_SOURCE: source/paper.txt#prop-2.11-acyclic@L927-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-acyclic@L967-L969
CONTRACT_ID: B.prop-2.11-acyclic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-infinite walk with (2.10)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the orientation of the walk-built M_{-infinity,infinity} has no directed cycle (every finite stage is acyclic and a directed cycle lies in a finite stage)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, rem:2.10#whole-plane
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#prop-2.11-acyclic@L967-L969 | finite KMSW maps have an acyclic orientation (Definition 2.3)
EDGE: rem:2.10#whole-plane | source/paper.txt#prop-2.11-acyclic@L967-L969 | M_{-infinity,infinity} is the union of its finite stages
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit in L967 ("Because M is equipped with an acyclic orientation") and in the statement "infinite bipolar-oriented map"; not argued. SOURCE_GAP (extractor-level): the exhaustion of a finite cycle by a finite window.

NODE: prop:2.11#finite-degree
KIND: step
TITLE: Every vertex of M_{-infinity,infinity} has finite degree
STATEMENT_SOURCE: source/paper.txt#prop-2.11-degree@L927-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-degree@L3336-L3345
CONTRACT_ID: B.prop-2.11-finite-degree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-infinite walk with (2.10)
SOURCE_QUANTIFIERS: almost surely, for every vertex
SOURCE_CONCLUSION: every vertex of M_{-infinity,infinity} has finitely many incident edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, eq:2.10, rem:2.10#finite-degree
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#prop-2.11-degree@L3336-L3340 | edges with a given head (resp. tail) correspond to times of weak running minima, an equivalence class by (2.8)
EDGE: eq:2.10 | source/paper.txt#prop-2.11-degree@L3336-L3340 | the classes are finite because the running minima diverge
EDGE: rem:2.10#finite-degree | source/paper.txt#prop-2.11-degree@L3336-L3340 | half-plane maps have no vertex of infinite degree
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6(i). The paper obtains this only through [GHS20, Lemma 3.13] "verbatim"; the argument via Lemma 2.8 and (2.10) is the audit repair. Needed for M_{-infinity,infinity} to be a locally finite rooted map (LocalMap).

NODE: prop:2.11#locally-planar-infinite
KIND: step
TITLE: M_{-infinity,infinity} is an infinite locally finite planar rooted map
STATEMENT_SOURCE: source/paper.txt#prop-2.11-locplanar@L927-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-locplanar@L905-L908
CONTRACT_ID: B.prop-2.11-locally-planar-infinite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-infinite walk with (2.10)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the rooted map (M_{-infinity,infinity}, lambda_0) is a point of the space of rooted locally finite locally planar maps and is infinite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:2.10#whole-plane, prop:2.11#finite-degree, def:LocalMap, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#whole-plane | source/paper.txt#prop-2.11-locplanar@L905-L908 | whole-plane infinite planar map
EDGE: prop:2.11#finite-degree | source/paper.txt#prop-2.11-locplanar@L3336-L3345 | local finiteness
EDGE: def:LocalMap | source/paper.txt#prop-2.11-locplanar@L927-L929 | carrier of the limit
EDGE: def:Vtx | source/paper.txt#prop-2.11-locplanar@L868-L876 | vertex set of the map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (map to point of LocalMap); AUTO-6 (LocalMap contains non-planar points, planarity stated separately).

NODE: prop:2.11#no-sink-no-source
KIND: step
TITLE: M_{-infinity,infinity} has no sink and no source
STATEMENT_SOURCE: source/paper.txt#prop-2.11-bipolar@L929-L930
PROOF_SOURCE: source/paper.txt#prop-2.11-bipolar@L929-L930
CONTRACT_ID: B.prop-2.11-no-sink-no-source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bi-infinite walk with (2.10)
SOURCE_QUANTIFIERS: almost surely, for every vertex
SOURCE_CONCLUSION: every vertex of M_{-infinity,infinity} has an incoming and an outgoing edge
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.10, lem:2.8, lem:2.7, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.10 | source/paper.txt#prop-2.11-bipolar@L929-L930 | running minima of L and R diverge in both time directions
EDGE: lem:2.8 | source/paper.txt#prop-2.11-bipolar@L929-L930 | vertices are classes of endpoints of the lambda_t; a vertex is a head (resp. tail) of lambda_t
EDGE: lem:2.7 | source/paper.txt#prop-2.11-bipolar@L929-L930 | sinks and sources only on the lower/upper boundaries of the stages (part (4))
EDGE: def:Vtx | source/paper.txt#prop-2.11-bipolar@L929-L930 | vertices of the whole-plane map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-Q1: "no sink and no source" (L929) is never proved; it is true a.s. from (2.10).

NODE: def:2.11#conventions
KIND: definition
TITLE: Convention: the fixed bi-infinite walk Z and the maps M_{a,b}, lambda_n (L947-956)
STATEMENT_SOURCE: source/paper.txt#conv-L947@L947-L956
PROOF_SOURCE: source/paper.txt#conv-L947@L947-L956
CONTRACT_ID: B.def-2.11-conventions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: a <= b in Z cup {-infinity, infinity}
SOURCE_CONCLUSION: fix the bi-infinite walk Z with i.i.d. increments in I of law nu; for -infinity <= a <= b <= infinity, M_{a,b} is the planar map with missing edges and an acyclic orientation built from Z restricted to [a,b] by the KMSW procedure (starting edge lambda_a for finite a; M_{-infinity,-infinity} and M_{infinity,infinity} empty); lambda_n is the edge of M_{-infinity,infinity} corresponding to the step Z(n)-Z(n-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.lawZ, def:2.9
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawZ | source/paper.txt#conv-L947@L947-L949 | the bi-infinite walk Z
EDGE: def:2.9 | source/paper.txt#conv-L947@L949-L953 | the KMSW procedure for one- and two-sided infinite walks
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The exact value of Z(0) is irrelevant. (Paragraph L955-956: the separate definition of (M_{0,infinity}, lambda_0) in Definition 1.4 agrees with this one: that is the second part of Lemma 2.13, AUTO-3.)

NODE: def:2.11#edge-enumeration
KIND: step
TITLE: {lambda_n}_{a<=n<=b} enumerates all non-missing edges of M_{a,b}
STATEMENT_SOURCE: source/paper.txt#conv-L947@L953-L954
PROOF_SOURCE: source/paper.txt#conv-L947@L953-L954
CONTRACT_ID: B.def-2.11-edge-enumeration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: definition 2.11#conventions
SOURCE_QUANTIFIERS: -infinity <= a <= b <= infinity
SOURCE_CONCLUSION: {lambda_n : a <= n <= b} is an enumeration (without repetition) of all the non-missing edges of M_{a,b}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.11#conventions, def:2.9#identification, def:runSteps
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.11#conventions | source/paper.txt#conv-L947@L949-L954 | definition of lambda_n and M_{a,b}
EDGE: def:2.9#identification | source/paper.txt#conv-L947@L953-L954 | edges of stages are matched across starting times
EDGE: def:runSteps | source/paper.txt#conv-L947@L953-L954 | a finite stage built from n-1 steps has n edges, one per time
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P2(d): "all edges" must be read as non-missing edges. The bijectivity is asserted, not argued.

NODE: lem:2.13#simple-path
KIND: claim
TITLE: beta_n^L, lambda_n, beta_n^R form an infinite directed simple path of M_{-infinity,infinity}
STATEMENT_SOURCE: source/paper.txt#conv-L957@L964-L969
PROOF_SOURCE: source/paper.txt#conv-L957@L967-L969
CONTRACT_ID: B.lem-2.13-simple-path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{-infinity,infinity} acyclic; beta_n^L, beta_n^R the leftmost / rightmost directed paths
SOURCE_QUANTIFIERS: almost surely, n in Z
SOURCE_CONCLUSION: the directed edges of beta_n^L, {lambda_n}, beta_n^R form an infinite directed simple path in the plane, so left and right parts of it make sense
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#acyclic, def:betaL, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#acyclic | source/paper.txt#conv-L957@L967-L968 | acyclicity of M_{-infinity,infinity} excludes repeated vertices on a directed path
EDGE: def:betaL | source/paper.txt#conv-L957@L957-L963 | the left half-path
EDGE: def:betaR | source/paper.txt#conv-L957@L957-L963 | the right half-path
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Claim at L967-969 (beta_n version of the n=0 statement of Definition 1.2); the tree/mating remark at L963-966 is exposition and excluded.

NODE: def:betaL
KIND: definition
TITLE: beta_n^L(k): k-th edge, in reverse direction, of the leftmost directed path from -infinity to lambda_n^-
STATEMENT_SOURCE: source/paper.txt#betas@L957-L963
PROOF_SOURCE: source/paper.txt#betas@L957-L963
CONTRACT_ID: paper.betaL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; M_{-infinity,infinity}
SOURCE_QUANTIFIERS: n in Z, k >= 1
SOURCE_CONCLUSION: beta_n^L : Z>=1 -> E(M_{-infinity,infinity}) is the leftmost directed path in M_{-infinity,infinity} from -infinity to lambda_n^-, with beta_n^L(k) enumerating its edges in reverse direction
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/betaL.lean
FROZEN_DECL: BipolarBusemann.betaL
FROZEN_ANCHOR_ID: def.betaL.v1
FROZEN_ABI_SHA256: a552b083909cdad0b89f9915b52daf74da3631d9ddf92edb705611a6942a81b7
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L959 | leftmost directed path from -infinity (slice A: beta_0^L)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L960 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L959 | vertices of the plane map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:betaR
KIND: definition
TITLE: beta_n^R(k): k-th edge, following the orientation, of the rightmost directed path from lambda_n^+ to infinity
STATEMENT_SOURCE: source/paper.txt#betas@L957-L963
PROOF_SOURCE: source/paper.txt#betas@L957-L963
CONTRACT_ID: paper.betaR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; M_{-infinity,infinity}
SOURCE_QUANTIFIERS: n in Z, k >= 1
SOURCE_CONCLUSION: beta_n^R : Z>=1 -> E(M_{-infinity,infinity}) is the rightmost directed path in M_{-infinity,infinity} from lambda_n^+ to infinity, with beta_n^R(k) enumerating its edges following the orientation
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/betaR.lean
FROZEN_DECL: BipolarBusemann.betaR
FROZEN_ANCHOR_ID: def.betaR.v1
FROZEN_ABI_SHA256: 7a092a502ad56bfc5474ca5e0b992988c3fcfefe3f44248a34d7604e8388f785
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L962 | rightmost directed path to infinity (slice A: beta_0^R)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L962 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L962 | vertices of the plane map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: lem:2.13#monotone-sequences
KIND: step
TITLE: The four boundary sequences are increasing and (non-)contain lambda_n
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L970-L975
PROOF_SOURCE: source/paper.txt#lem-2.13@L1028-L1031
CONTRACT_ID: B.lem-2.13-monotone-sequences
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: the sequences of lower-left boundaries of M_{n,j}, lower-right boundaries of M_{n,j}, upper-left boundaries of M_{-j,n}, upper-right boundaries of M_{-j,n} are increasing; lambda_n is the common starting edge of M_{n,j} and the common active edge of M_{j,n}, so lambda_n lies in no set of the first and fourth sequences and in every non-empty set of the second and third
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-2.13@L1028-L1031 | parts (2) and (3) give monotonicity
EDGE: def:KState.step | source/paper.txt#lem-2.13@L1029-L1031 | Definition 2.3: lambda_n is the starting/active edge
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P3(ii): the sets are never empty (LR(m_{n,j}) and UL(m_{-j,n}) contain lambda_n); index ranges loosely stated.

NODE: lem:2.13#right-contradiction
KIND: step
TITLE: Corner argument: e is the rightmost outgoing edge of beta_n^R(k)^+
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L1004-L1007
PROOF_SOURCE: source/paper.txt#lem-2.13@L1004-L1007
CONTRACT_ID: B.lem-2.13-right-contradiction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta_n^R(k)^+ a sink in all M_{-j,n}, j >= J(n,k); e in upper-right boundary of M_{-j,n} with e^- = beta_n^R(k)^+
SOURCE_QUANTIFIERS: n in Z, k >= 0
SOURCE_CONCLUSION: the face f immediately to the right of e is a face of M_{-j,n} for large j; if e were not the rightmost edge beta_n^R(k+1) with initial vertex beta_n^R(k)^+ then f would meet another non-missing edge with that initial vertex, contradicting that beta_n^R(k)^+ is a sink in M_{-j,n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-2.13@L1003-L1004 | part (4): vertices on the upper-right boundary are sinks of the stage
EDGE: def:KState.step | source/paper.txt#lem-2.13@L1004-L1007 | corner structure at the boundary vertex
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3(iii): an outgoing edge bounding f could be a missing edge of M_{-j,n}, and "sink" excludes only non-missing outgoing edges. The true argument: e is one of the missing left-boundary edges of a face f_t, beta^R(k)^+ is a vertex of that left boundary after its source, so the corner of f is bounded by e and the incoming left-boundary edge; hence e is the rightmost outgoing edge.

NODE: lem:2.13#right-induction
KIND: step
TITLE: Induction: beta_n^R(k) lies in {lambda_n} union the upper-right boundary of M_{-j,n} for all large j
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L991-L1007
PROOF_SOURCE: source/paper.txt#lem-2.13@L991-L1007
CONTRACT_ID: B.lem-2.13-right-induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10)
SOURCE_QUANTIFIERS: for every k >= 0 there is J(n,k) with, for all j >= J(n,k)
SOURCE_CONCLUSION: beta_n^R(k) belongs to {lambda_n} union the upper-right boundary of M_{-j,n} for all j >= J(n,k) (k=0 trivial, J(n,0)=|n|); the inductive step produces the edge e with e^- = beta_n^R(k)^+ in the boundary for large j and shows e = beta_n^R(k+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, eq:2.10, def:KState.step, lem:2.13#right-contradiction, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-2.13@L999-L1003 | part (3) increasing upper-right boundary, part (1) it increases to an infinite set because inf R = -infinity, part (4) sink
EDGE: eq:2.10 | source/paper.txt#lem-2.13@L1001-L1003 | inf R(-j) = -infinity
EDGE: def:KState.step | source/paper.txt#lem-2.13@L994-L998 | lambda_n common active edge, so lambda_n^+ is a vertex of the upper-right boundary
EDGE: lem:2.13#right-contradiction | source/paper.txt#lem-2.13@L1004-L1007 | identification of e as the rightmost edge
EDGE: def:betaR | source/paper.txt#lem-2.13@L991-L993 | beta_n^R(k+1) is the rightmost edge at beta_n^R(k)^+
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction on k; uses the vertex beta_n^R(k)^+ as a sink in all M_{-j,n}, j >= J(n,k).

NODE: lem:2.13#left-contradiction
KIND: step
TITLE: Corner argument: e is the leftmost incoming edge of beta_n^L(k)^-
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L1023-L1027
PROOF_SOURCE: source/paper.txt#lem-2.13@L1023-L1027
CONTRACT_ID: B.lem-2.13-left-contradiction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta_n^L(k)^- a source in all M_{n,j}, j >= J'(n,k); e in lower-left boundary of M_{n,j} with e^+ = beta_n^L(k)^-
SOURCE_QUANTIFIERS: n in Z, k >= 0
SOURCE_CONCLUSION: the face f immediately to the left of e is a face of M_{n,j}; if e were not the leftmost edge beta_n^L(k+1) with terminal vertex beta_n^L(k)^- then f would meet another non-missing edge with that terminal vertex, contradicting that beta_n^L(k)^- is a source in M_{n,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-2.13@L1022-L1023 | part (4): vertices on the lower-left boundary are sources
EDGE: def:KState.step | source/paper.txt#lem-2.13@L1023-L1027 | corner structure at the boundary vertex
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3(iii), mirror image of lem:2.13#right-contradiction.

NODE: lem:2.13#left-induction
KIND: step
TITLE: Induction: beta_n^L(k) lies in {lambda_n} union the lower-left boundary of M_{n,j} for all large j
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L1008-L1027
PROOF_SOURCE: source/paper.txt#lem-2.13@L1008-L1027
CONTRACT_ID: B.lem-2.13-left-induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10)
SOURCE_QUANTIFIERS: for every k >= 0 there is J'(n,k) with, for all j >= J'(n,k)
SOURCE_CONCLUSION: beta_n^L(k) belongs to {lambda_n} union the lower-left boundary of M_{n,j} for all j >= J'(n,k) (k=0 trivial, J'(n,0)=|n|); the inductive step shows the edge e with e^+ = beta_n^L(k)^- is beta_n^L(k+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, eq:2.10, def:KState.step, lem:2.13#left-contradiction, def:betaL
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-2.13@L1016-L1021 | part (2) increasing lower-left boundary, part (1) infinite because inf L = -infinity, part (4) source
EDGE: eq:2.10 | source/paper.txt#lem-2.13@L1018-L1021 | inf L(j) = -infinity
EDGE: def:KState.step | source/paper.txt#lem-2.13@L1010-L1014 | lambda_n common starting edge, so lambda_n^- is on the lower-left boundary
EDGE: lem:2.13#left-contradiction | source/paper.txt#lem-2.13@L1023-L1027 | identification of e as the leftmost edge
EDGE: def:betaL | source/paper.txt#lem-2.13@L1008-L1010 | beta_n^L(k+1) is the leftmost edge at beta_n^L(k)^-
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Mirror of the right-hand induction.

NODE: lem:2.13#edge-identification
KIND: step
TITLE: Edges of the lower-left boundaries of M_{n,j} are identified with those of the upper-left boundaries of M_{-j',n}, and similarly upper-right with lower-right, except lambda_n
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L1031-L1036
PROOF_SOURCE: source/paper.txt#lem-2.13@L1031-L1036
CONTRACT_ID: B.lem-2.13-edge-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: when doing the KMSW procedure, edges in the first sequence of sets (lower-left of M_{n,j}) are identified with edges in the third (upper-left of M_{-j,n}) except lambda_n, and edges in the fourth are identified with edges in the second except lambda_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9#identification, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9#identification | source/paper.txt#lem-2.13@L1031-L1035 | identification across the two KMSW directions
EDGE: def:KState.step | source/paper.txt#lem-2.13@L1031-L1035 | Definition 2.3 (gluing along the boundaries)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P2: the identification is positional; AUTO-14 makes it explicit in the anchor (three added clauses).

NODE: eq:2.11
KIND: display
TITLE: Boundary limits (2.11)
STATEMENT_SOURCE: source/paper.txt#eq-2.11@L975-L978
PROOF_SOURCE: source/paper.txt#lem-2.13@L1031-L1036
CONTRACT_ID: B.eq-2.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10)
SOURCE_QUANTIFIERS: almost surely, for all n in Z
SOURCE_CONCLUSION: lower-left boundary of M_{n,j} increases to beta_n^L; lower-right boundary of M_{n,j} increases to {lambda_n} union beta_n^R; upper-left boundary of M_{-j,n} increases to {lambda_n} union beta_n^L; upper-right boundary of M_{-j,n} increases to beta_n^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13#right-induction, lem:2.13#left-induction, lem:2.13#monotone-sequences, lem:2.13#edge-identification
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13#right-induction | source/paper.txt#lem-2.13@L1031-L1036 | beta_n^R(k) is eventually in the upper-right boundary of M_{-j,n}
EDGE: lem:2.13#left-induction | source/paper.txt#lem-2.13@L1031-L1036 | beta_n^L(k) is eventually in the lower-left boundary of M_{n,j}
EDGE: lem:2.13#monotone-sequences | source/paper.txt#lem-2.13@L1031-L1033 | monotone sequences
EDGE: lem:2.13#edge-identification | source/paper.txt#lem-2.13@L1031-L1036 | transfers the induction to the other two sequences
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node; covered by the anchor lem:2.13.boundaries as part of its statement.

NODE: lem:2.13.boundaries
KIND: theorem
TITLE: Lemma 2.13, first part: monotone boundary sequences and (2.11)
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L970-L978
PROOF_SOURCE: source/paper.txt#lem-2.13@L989-L1036
CONTRACT_ID: paper.lemma_2_13_boundaries
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights (Omega satisfies (1.3)-(1.5)); the bi-infinite walk Z with law nu
SOURCE_QUANTIFIERS: almost surely; for all n in Z
SOURCE_CONCLUSION: lower-left boundaries of M_{n,j} and upper-right boundaries of M_{-j,n} are increasing sequences of sets not containing lambda_n; lower-right boundaries of M_{n,j} and upper-left boundaries of M_{-j,n} are increasing sequences of sets whose non-empty members contain lambda_n; and (2.11): lower-left of M_{n,j} increases to beta_n^L, lower-right of M_{n,j} to {lambda_n} union beta_n^R, upper-left of M_{-j,n} to {lambda_n} union beta_n^L, upper-right of M_{-j,n} to beta_n^R; (AUTO-14: the positional identification of the missing edges with beta_n^L, S2-P2/P3, is stated as explicit conjuncts)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_13_boundaries.lean
FROZEN_DECL: BipolarBusemann.lemma_2_13_boundaries
FROZEN_ANCHOR_ID: thm.lemma_2_13_boundaries.v1
FROZEN_ABI_SHA256: 7e3746d1227dad2b9562cdfda2bd6e48491553a2dde2d6672c156bc5002c3a85
DEPS: asm:weights, eq:2.10, def:stage, def:2.11#conventions, def:betaL, def:betaR, lem:2.13#monotone-sequences, lem:2.13#right-induction, lem:2.13#left-induction, lem:2.13#edge-identification, eq:2.11
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.13@L970-L971 | standing assumption
EDGE: eq:2.10 | source/paper.txt#lem-2.13@L970-L971 | the almost sure event of the lemma
EDGE: def:stage | source/paper.txt#lem-2.13@L970-L975 | the stages M_{n,j}, M_{-j,n}
EDGE: def:2.11#conventions | source/paper.txt#lem-2.13@L970-L975 | notation M_{a,b}, lambda_n
EDGE: def:betaL | source/paper.txt#lem-2.13@L976-L978 | the limit path beta_n^L
EDGE: def:betaR | source/paper.txt#lem-2.13@L976-L978 | the limit path beta_n^R
EDGE: lem:2.13#monotone-sequences | source/paper.txt#lem-2.13@L1028-L1031 | first sentence of the lemma
EDGE: lem:2.13#right-induction | source/paper.txt#lem-2.13@L991-L1007 | inductive proof for beta_n^R
EDGE: lem:2.13#left-induction | source/paper.txt#lem-2.13@L1008-L1027 | inductive proof for beta_n^L
EDGE: lem:2.13#edge-identification | source/paper.txt#lem-2.13@L1031-L1036 | transfer to the other two sequences
EDGE: eq:2.11 | source/paper.txt#lem-2.13@L1031-L1036 | the displayed limits
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement fields: Lemma 2.13 first part). Typo E-cand-3 (L987) is outside the statement.

NODE: lem:2.13#no-crossing
KIND: step
TITLE: Boundary segments of M_{n,j} do not cross beta_n^L union lambda_n union beta_n^R; M_{n,infinity} lies weakly to the left (M_{-infinity,n} to the right)
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L979-L985
PROOF_SOURCE: source/paper.txt#lem-2.13@L1037-L1041
CONTRACT_ID: B.lem-2.13-no-crossing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.11)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: for all j >= n (resp. j <= n) any segment of the boundary of M_{n,j} (resp. M_{j,n}) does not cross the path; passing to j -> infinity (resp. -infinity), M_{n,infinity} (resp. M_{-infinity,n}) lies weakly on one side of the path in M_{-infinity,infinity}, which is the left (resp. right) side; edges of beta_n^L (resp. beta_n^R) are missing edges of M_{n,infinity} (resp. M_{-infinity,n})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, def:2.2, def:2.9#forward-union, lem:2.13#simple-path
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-2.13@L1037-L1041 | (2.11) identifies the boundary limits with the path
EDGE: def:2.2 | source/paper.txt#lem-2.13@L1039-L1041 | Definition 2.2: sides of the boundary
EDGE: def:2.9#forward-union | source/paper.txt#lem-2.13@L1039-L1041 | limit j -> infinity and missing edges persist (Definition 2.9)
EDGE: lem:2.13#simple-path | source/paper.txt#lem-2.13@L1037-L1038 | the path is simple so that left and right sides make sense
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit step (j -> infinity); the side determination is by (2.11) and Definitions 2.2 and 2.9.

NODE: lem:2.13#exhaustion
KIND: step
TITLE: M_{-infinity,n} union M_{n,infinity} = M_{-infinity,infinity} and each edge other than lambda_n is in exactly one of the two submaps
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L1042-L1046
PROOF_SOURCE: source/paper.txt#lem-2.13@L1042-L1046
CONTRACT_ID: B.lem-2.13-exhaustion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: lambda_n belongs to both M_{n,infinity} and M_{-infinity,n}; the union of M_{-infinity,n} and M_{n,infinity} is M_{-infinity,infinity} (Definitions 2.3 and 2.9) and each edge of E(M_{-infinity,infinity}) minus {lambda_n} lies in exactly one of the submaps described in the statement, hence each M_{n,infinity} (resp. M_{-infinity,n}) equals the described submap
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9, def:2.11#edge-enumeration, lem:2.13#no-crossing
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9 | source/paper.txt#lem-2.13@L1042-L1045 | Definition 2.9: lambda_n belongs to both; the whole-plane map is the union
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-2.13@L1043-L1045 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: lem:2.13#no-crossing | source/paper.txt#lem-2.13@L1041-L1042 | each map is a submap of the described one
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Squeeze argument: M_{n,infinity} is contained in the left submap, M_{-infinity,n} in the right one, they cover the plane, hence equality.

NODE: lem:2.13.submap
KIND: theorem
TITLE: Lemma 2.13, second part: M_{n,infinity} and M_{-infinity,n} are the submaps weakly left / right of the path beta_n^L union lambda_n union beta_n^R
STATEMENT_SOURCE: source/paper.txt#lem-2.13@L979-L985
PROOF_SOURCE: source/paper.txt#lem-2.13@L1037-L1046
CONTRACT_ID: paper.lemma_2_13_submap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; the bi-infinite walk Z with law nu
SOURCE_QUANTIFIERS: almost surely; for all n in Z
SOURCE_CONCLUSION: M_{n,infinity} (resp. M_{-infinity,n}) is the submap of (M_{-infinity,infinity}, lambda_0) of vertices, edges and faces lying weakly to the left (resp. right) of beta_n^L, lambda_n, beta_n^R, where vertices on the path remain vertices, edges on {lambda_n} union beta_n^R (resp. {lambda_n} union beta_n^L) are edges and edges on beta_n^L (resp. beta_n^R) are missing edges (AUTO-14: the positional identification is explicit conjuncts)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean
FROZEN_DECL: BipolarBusemann.lemma_2_13_submap
FROZEN_ANCHOR_ID: thm.lemma_2_13_submap.v1
FROZEN_ABI_SHA256: 47eecbebd50a5e189475d1f98a35dbcf5a8130b89fc77e0a63e964da0a76c9d8
DEPS: asm:weights, lem:2.13.boundaries, lem:2.13#no-crossing, lem:2.13#exhaustion, lem:2.13#simple-path, def:1.2.lrpaths, def:1.4#geometric, def:M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.13@L979-L980 | standing assumption
EDGE: lem:2.13.boundaries | source/paper.txt#lem-2.13@L1037-L1041 | part one (2.11) is used in the proof of part two
EDGE: lem:2.13#no-crossing | source/paper.txt#lem-2.13@L1037-L1041 | one-sidedness
EDGE: lem:2.13#exhaustion | source/paper.txt#lem-2.13@L1042-L1046 | equality of submaps
EDGE: lem:2.13#simple-path | source/paper.txt#lem-2.13@L979-L982 | left/right of the simple path
EDGE: def:1.2.lrpaths | source/paper.txt#lem-2.13@L955-L956 | cross-slice (slice A expects this edge): beta_0^L, beta_0^R of Definition 1.2 are the n=0 case
EDGE: def:1.4#geometric | source/paper.txt#lem-2.13@L955-L956 | cross-slice (slice A expects this edge): for n=0 the lemma identifies the walk-built M_{0,infinity} with the geometric description of Definition 1.4 (AUTO-3)
EDGE: def:M0inf | source/paper.txt#lem-2.13@L955-L956 | cross-slice: the walk-built (M_{0,infinity}, lambda_0) is the object whose geometric description is proved
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement fields: Lemma 2.13 second part). Typo E-cand-3 L987 (boundary of M_{n,infinity} is {lambda_n} union beta_n^R, beta_n^L) read as corrected.

NODE: ext:bg25-def3.8
KIND: external
TITLE: [BG25, Definition 3.8]: Benjamini-Schramm local topology for directed planar maps
STATEMENT_SOURCE: external:BG25#def3.8
PROOF_SOURCE: -
CONTRACT_ID: B.ext-bg25-def3.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the Benjamini-Schramm local topology on rooted directed planar maps: balls of radius r around the initial vertex of the root edge (vertices within distance r, edges between them, faces all of whose boundary vertices are in the set)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (not in the spec table). Cited at L928 for the topology of Prop 2.11; Remark 2.12 and AUTO-6 use the same numbering. Owner: slice B (first citing).

NODE: def:LocalMap
KIND: definition
TITLE: Space of rooted locally finite maps with the Benjamini-Schramm topology
STATEMENT_SOURCE: source/paper.txt#prop-2.11-limit@L927-L929
PROOF_SOURCE: source/paper.txt#prop-2.11-limit@L927-L929
CONTRACT_ID: paper.LocalMap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the space of rooted (locally finite) maps with the Benjamini-Schramm local topology of [BG25, Definition 3.8], generated by ball classes; there is no undefined point; non-planar points are allowed and planarity is stated separately (AUTO-6)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Local/LocalMap.lean
FROZEN_DECL: BipolarBusemann.LocalMap
FROZEN_ANCHOR_ID: def.LocalMap.v1
FROZEN_ABI_SHA256: dc33b9dbd87dd08787830e41534b7c32580b2ce39ed2897c669790eafb1dbae2
DEPS: ext:bg25-def3.8
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bg25-def3.8 | source/paper.txt#prop-2.11-limit@L927-L929 | the topology is that of [BG25, Definition 3.8]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (source item: rooted map classes, BS topology; paper.txt:L927).

NODE: def:LocalMap.mirror
KIND: definition
TITLE: Reflection of a rooted locally finite map, ball by ball
STATEMENT_SOURCE: source/paper.txt#lem-2.14@L1066-L1075
PROOF_SOURCE: source/paper.txt#lem-2.14@L1066-L1075
CONTRACT_ID: paper.LocalMap.mirror
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x a rooted locally finite map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the image of x under an orientation-reversing homeomorphism of the plane: the rotation is inverted and orientations are kept, so that the radius-r ball of the mirror image is the mirror image of the ball
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Local/LocalMap_mirror.lean
FROZEN_DECL: BipolarBusemann.LocalMap.mirror
FROZEN_ANCHOR_ID: def.LocalMap.mirror.v1
FROZEN_ABI_SHA256: cf06884430a9b910181103217eecca85ad12be7bbd778e3dec174cdaf7790429
DEPS: def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap | source/paper.txt#lem-2.14@L1068-L1070 | carrier on which the reflection acts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor; AUTO-4 (every orientation-reversing homeomorphism induces the same mirror).

NODE: def:Weights.IsPlaneLaw
KIND: definition
TITLE: mu is the law of the walk-built rooted whole-plane map (M_{-infinity,infinity}, lambda_0)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-limit@L868-L876
PROOF_SOURCE: source/paper.txt#prop-2.11-limit@L868-L876
CONTRACT_ID: paper.Weights.IsPlaneLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a probability measure mu on LocalMap
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for every radius r and ball class c the mu-probability of {x : ball_r(x) = c} equals the probability under the walk law that the walk-built map exists and has this ball (AUTO-9: cylinder characterization)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Local/Weights_IsPlaneLaw.lean
FROZEN_DECL: BipolarBusemann.Weights.IsPlaneLaw
FROZEN_ANCHOR_ID: def.Weights.IsPlaneLaw.v1
FROZEN_ABI_SHA256: ff8d48fdae698baefe8be5dcc75a67d7eda6f9aaeb9ec3987fd1999f74504fb6
DEPS: def:LocalMap, def:Weights.lawZ, def:2.9, def:2.11#conventions
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap | source/paper.txt#prop-2.11-limit@L927-L929 | carrier
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11-limit@L931-L933 | law of the bi-infinite walk Z
EDGE: def:2.9 | source/paper.txt#prop-2.11-limit@L931-L933 | infinite KMSW procedure applied to Z
EDGE: def:2.11#conventions | source/paper.txt#prop-2.11-limit@L868-L876 | root edge lambda_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:Weights.lawMnRooted
KIND: definition
TITLE: Law on LocalMap of the Omega-weighted map M_n rooted at a uniformly chosen edge
STATEMENT_SOURCE: source/paper.txt#prop-2.11-limit@L918-L935
PROOF_SOURCE: source/paper.txt#prop-2.11-limit@L918-L935
CONTRACT_ID: paper.Weights.lawMnRooted
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfying (1.3)-(1.5); n, l, r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the law, on LocalMap, of the random Omega-weighted bipolar-oriented planar map M_n of size n with left boundary length l and right boundary length r (Definition 1.3), rooted at a uniformly chosen edge
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Local/Weights_lawMnRooted.lean
FROZEN_DECL: BipolarBusemann.Weights.lawMnRooted
FROZEN_ANCHOR_ID: def.Weights.lawMnRooted.v1
FROZEN_ABI_SHA256: f45731a2e876e7244f93e08704c623dcad8be4aefd07dbf85a110a21749ffc46
DEPS: def:Weights.lawMn, def:Mnlr, def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawMn | source/paper.txt#prop-2.11-limit@L927-L929 | law of M_n of Definition 1.3
EDGE: def:Mnlr | source/paper.txt#prop-2.11-limit@L927-L929 | carrier of finite maps
EDGE: def:LocalMap | source/paper.txt#prop-2.11-limit@L927-L929 | carrier of the rooted map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:Weights.dual
KIND: definition
TITLE: Dual set of weights Omega*, (2.12)
STATEMENT_SOURCE: source/paper.txt#eq-2.12@L1048-L1059
PROOF_SOURCE: source/paper.txt#eq-2.12@L1048-L1059
CONTRACT_ID: paper.Weights.dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a set of weights (omega_{a,b})_{a,b>=1}
SOURCE_QUANTIFIERS: a, b >= 1
SOURCE_CONCLUSION: omega*_{a,b} = omega_{b,a} for all a, b >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Walk/Weights_dual.lean
FROZEN_DECL: BipolarBusemann.Weights.dual
FROZEN_ANCHOR_ID: def.Weights.dual.v1
FROZEN_ABI_SHA256: f94cdfdf9b7f4984c8acedc1fc5219675a84734f68c578103b097a84ff7b806d
DEPS: def:Weights
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights | source/paper.txt#eq-2.12@L1051-L1059 | weights structure; the dual again satisfies (1.3)-(1.5)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: eq:2.13
KIND: definition
TITLE: Dual step distribution nu*, (2.13)
STATEMENT_SOURCE: source/paper.txt#eq-2.13@L1060-L1062
PROOF_SOURCE: source/paper.txt#eq-2.13@L1060-L1062
CONTRACT_ID: B.eq-2.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu~ a probability distribution on I
SOURCE_QUANTIFIERS: x, y >= 0 or x = y = -1
SOURCE_CONCLUSION: nu~*(-x,y) = nu~(-y,x) for all x, y >= 0 and nu~*(1,-1) = nu~(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | source/paper.txt#eq-2.13@L1060-L1062 | distributions on I as in (1.8)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (2.13) as a definition node (S2: no typo).

NODE: claim:2.13#dual-properties
KIND: claim
TITLE: Duality is compatible with (1.8) and with the assumptions; Prop 2.11 and Lemma 2.13 hold verbatim for Omega*, nu*
STATEMENT_SOURCE: source/paper.txt#eq-2.13@L1063-L1067
PROOF_SOURCE: source/paper.txt#eq-2.13@L1063-L1067
CONTRACT_ID: B.claim-2.13-dual-properties
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega~ a set of weights; nu~ a distribution on I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Omega~ is related to nu~ by (1.8) iff Omega~* is related to nu~* by (1.8); Omega~ satisfies (1.3)-(1.5) (resp. nu~ satisfies (1.9)) iff Omega~* (resp. nu~*) does; in particular Proposition 2.11 and Lemma 2.13 hold verbatim with Omega, nu replaced by Omega*, nu*
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.dual, eq:2.13, asm:weights, eq:1.9, def:Weights.nu, prop:2.11.exists, prop:2.11.limit, lem:2.13.boundaries, lem:2.13.submap
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.dual | source/paper.txt#eq-2.13@L1063-L1065 | the dual weights
EDGE: eq:2.13 | source/paper.txt#eq-2.13@L1063-L1065 | the dual distribution
EDGE: asm:weights | source/paper.txt#eq-2.13@L1065-L1066 | assumptions (1.3)-(1.5) transfer
EDGE: eq:1.9 | source/paper.txt#eq-2.13@L1065-L1066 | (1.9) transfers: (L*,R*) = (-R,-L) in law
EDGE: def:Weights.nu | source/paper.txt#eq-2.13@L1063-L1065 | relation (1.7)-(1.8) between weights and step law
EDGE: prop:2.11.exists | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (first statement)
EDGE: prop:2.11.limit | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (second statement)
EDGE: lem:2.13.boundaries | source/paper.txt#eq-2.13@L1066-L1067 | Lemma 2.13 for Omega* (first part)
EDGE: lem:2.13.submap | source/paper.txt#eq-2.13@L1066-L1067 | Lemma 2.13 for Omega* (second part)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The two last sentences apply the already-proved statements to the dual weights: the inbound edges to prop:2.11.* and lem:2.13.* are the instantiation (universally quantified over Omega). The index conventions: the Lean statements are for an arbitrary Weights W, so the instance W.dual is covered with no extra node.

NODE: eq:A.1
KIND: display
TITLE: One-sided walk S(n) = X(1)+...+X(n), (A.1)
STATEMENT_SOURCE: source/paper.txt#eq-A.1@L3148-L3154
PROOF_SOURCE: source/paper.txt#eq-A.1@L3148-L3154
CONTRACT_ID: B.eq-A.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: steps X(n) i.i.d. of law nu in (1.8)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: S(n) = X(1)+X(2)+...+X(n), n >= 1, is the one-sided random walk on Z^2 started at (0,0) with i.i.d. steps of law nu; P denotes its law
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.nu, def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | source/paper.txt#eq-A.1@L3148-L3154 | step law nu
EDGE: def:Weights.lawN | source/paper.txt#eq-A.1@L3148-L3154 | one-sided i.i.d. walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Notation of [DW15, DW20, DW19]; cone K = R^2_{>0} (open cone, so the extra 1 in coordinates of A.4, A.5).

NODE: eq:A.2
KIND: display
TITLE: Exit time tau_x of the walk from the open cone K, (A.2)
STATEMENT_SOURCE: source/paper.txt#eq-A.2@L3155-L3160
PROOF_SOURCE: source/paper.txt#eq-A.2@L3155-L3160
CONTRACT_ID: B.eq-A.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z^2_{>=1}
SOURCE_QUANTIFIERS: x in Z^2_{>=1}
SOURCE_CONCLUSION: tau_x = inf{n >= 1 : x + S(n) not in K}, K = R^2_{>0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#eq-A.2@L3155-L3160 | the walk S
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: eq:A.3
KIND: display
TITLE: Reachable set D_n(x), (A.3)
STATEMENT_SOURCE: source/paper.txt#eq-A.3@L3161-L3166
PROOF_SOURCE: source/paper.txt#eq-A.3@L3161-L3166
CONTRACT_ID: B.eq-A.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z^2_{>=1}; n >= 1
SOURCE_QUANTIFIERS: x in Z^2_{>=1}, n >= 1
SOURCE_CONCLUSION: D_n(x) = {y in Z^2_{>=1} : P[x + S(n) = y] > 0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1, eq:A.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#eq-A.3@L3161-L3166 | the walk S
EDGE: eq:A.2 | source/paper.txt#eq-A.3@L3161-L3166 | (A.4) is proved with the extra cone constraint tau_x > n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P13(a): D_n(x) as printed has no cone constraint (tau_x > n); (A.4) as stated is weaker than what is proved and needed. The constraint is carried by eq:A.5 and by the path construction.

NODE: prop:2.11#exists-identification
KIND: step
TITLE: The event {(1,r)+S(n) = (l,1), tau_(1,r) > n} equals E(n+1,l,r)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-first@L3302-L3310
PROOF_SOURCE: source/paper.txt#prop-2.11-first@L3302-L3310
CONTRACT_ID: B.prop-2.11-exists-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r in Z>=1; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: by (A.1)-(A.3), the event (1,r)+S(n) = (l,1), tau_(1,r) > n says the walk S restricted to [0,n] starts at (0,0), has n i.i.d. steps of law nu, ends at (l-1,-r+1) and stays in [0,infinity) x [-r+1,infinity), i.e. it is the event E(n+1,l,r) of (2.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1, eq:A.2, def:coneEvent, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#prop-2.11-first@L3305-L3308 | definition of S
EDGE: eq:A.2 | source/paper.txt#prop-2.11-first@L3305-L3308 | exit time
EDGE: def:coneEvent | source/paper.txt#prop-2.11-first@L3308-L3310 | event E(n,l,r) of (2.3)
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11-first@L3308-L3310 | law of the walk Z on [0,n] equals law of S
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice: n_k = m + k d + 1, k >= 1 (the Lean anchor indexes k >= 0).

NODE: prop:2.11.exists
KIND: theorem
TITLE: Proposition 2.11, first statement: sub-exponential lower bound on P[E(n_k,l,r)]
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L918-L926
PROOF_SOURCE: source/paper.txt#prop-2.11-first@L3302-L3310
CONTRACT_ID: paper.prop_2_11_exists
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights (Omega satisfies (1.3)-(1.5))
SOURCE_QUANTIFIERS: there exist l, r >= 1 and an infinite increasing sequence {n_k} of distinct positive integers, and constants c1, c2 > 0, alpha in (0,1) (depending on Omega, l, r), such that for all k
SOURCE_CONCLUSION: P[E(n_k,l,r)] >= c1 exp(-c2 n_k^alpha) (E-cand-2: the paper prints n_k^{-alpha} in Lemma 2.14(1) only; Proposition 2.11 has n_k^alpha)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean
FROZEN_DECL: BipolarBusemann.prop_2_11_exists
FROZEN_ANCHOR_ID: thm.prop_2_11_exists.v1
FROZEN_ABI_SHA256: ab801bef75d0dd0c5fb1b11d49ec8c5b0144f328d500301c2d8445518c02d3ce
DEPS: asm:weights, lem:A.1, prop:2.11#exists-identification, def:coneEvent, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#prop-2.11@L918-L919 | standing assumption
EDGE: lem:A.1 | source/paper.txt#prop-2.11-first@L3302-L3304 | constants l, r, m, d and the bound (A.5)
EDGE: prop:2.11#exists-identification | source/paper.txt#prop-2.11-first@L3305-L3310 | identifies the event of (A.5) with E(n_k,l,r)
EDGE: def:coneEvent | source/paper.txt#prop-2.11@L924-L926 | the event E(n_k,l,r) of (2.3)
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11@L924-L926 | probability under the walk law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Constants "absolute ... depending on Omega, l, r" per statement.

NODE: eq:A.15
KIND: display
TITLE: The shifted conditioned walk Z-bar^{n_k}, (A.15)
STATEMENT_SOURCE: source/paper.txt#eq-A.15@L3312-L3318
PROOF_SOURCE: source/paper.txt#eq-A.15@L3312-L3318
CONTRACT_ID: B.eq-A.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r in Z>=1; {n_k}; U_{n_k} uniform on [0,n_k-1] cap Z independent of Z_{n_k}; Z_{n_k} the walk conditioned on E(n_k,l,r)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: Zbar^{n_k} : [-U_{n_k}, n_k-1-U_{n_k}] cap Z -> Z^2, j -> Z_{n_k}(j + U_{n_k}) - Z_{n_k}(U_{n_k})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:coneEvent, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: def:coneEvent | source/paper.txt#eq-A.15@L3313-L3317 | conditioning event E(n_k,l,r)
EDGE: def:Weights.nu | source/paper.txt#eq-A.15@L3313-L3317 | i.i.d. steps of law nu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (uniformly shifted conditioned bridge); P[E(n_k,l,r)] > 0 is guaranteed by the first statement.

NODE: prop:2.11#shift-rooting
KIND: step
TITLE: The KMSW image of Zbar^{n_k} is (M_{n_k}, lambda_{U}) with a uniformly chosen root edge
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3318-L3324
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3318-L3324
CONTRACT_ID: B.prop-2.11-shift-rooting
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r in Z>=1; n_k with P[E(n_k,l,r)] > 0
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: applying the KMSW procedure to Zbar^{n_k} gives the random Omega-weighted bipolar-oriented planar map M_{n_k} of size n_k with left boundary length l and right boundary length r, decorated by the uniformly chosen edge lambda_{U_{n_k}}; so the local limit of (M_{n_k}, lambda_U) reduces to the local limit of the walks Zbar^{n_k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:2.6, eq:A.15, def:Weights.lawMnRooted, def:runSteps
ROUTES: -
ROUTE_FOR: -
EDGE: cor:2.6 | source/paper.txt#prop-2.11-second@L3320-L3322 | KMSW image of the conditioned walk has the law of M_n (cross-slice)
EDGE: eq:A.15 | source/paper.txt#prop-2.11-second@L3318-L3320 | the shifted walk
EDGE: def:Weights.lawMnRooted | source/paper.txt#prop-2.11-second@L3322-L3324 | law of M_n rooted at a uniform edge
EDGE: def:runSteps | source/paper.txt#prop-2.11-second@L3320-L3322 | KMSW image; the n_k edges of the finite map are the lambda_j, j in [-U, n_k-1-U]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (finite walk with shifted origin to rooted finite map with uniform root). The invariance of the KMSW map under the shift Z -> Z - z is def:runSteps.

NODE: prop:2.11#walk-local-limit
KIND: step
TITLE: Local limit of the shifted conditioned walks Zbar^{n_k} is the bi-infinite walk Z
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-walk-local-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r; {n_k} with P[E(n_k,l,r)] >= c1 exp(-c2 n_k^alpha), alpha < 1
SOURCE_QUANTIFIERS: k -> infinity; for all N > 0
SOURCE_CONCLUSION: for every N > 0 the walks Zbar^{n_k} and Z (bi-infinite, Z(0) = (0,0), i.i.d. steps of law nu) can be coupled so that the probability that their restrictions to [-N,N] agree tends to 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: prop:2.11#route-dz10, prop:2.11#route-hoeffding
ROUTE_FOR: -
EDGE: prop:2.11#route-dz10 | source/paper.txt#prop-2.11-second@L3325-L3335 | the paper: sub-exponential decay plus the LDP of [DZ10] for empirical measures of the i.i.d. chain
EDGE: prop:2.11#route-hoeffding | source/paper.txt#prop-2.11-second@L3325-L3335 | AUTO-11 re-route: Hoeffding on a truncated alphabet (S2-P5), no rate function
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit passage; the lower bound of the first statement enters as a hypothesis (the second statement quantifies over sequences satisfying it). Citations [She16 Sec 4.2], [Che17 Sec 3.2] are attribution of the similar standard argument and are excluded.

NODE: prop:2.11#rate-function-zero
KIND: step
TITLE: The good rate function of [DZ10] vanishes only at product measures with all marginals nu
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3331-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3331-L3335
CONTRACT_ID: B.prop-2.11-rate-function-zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the i.i.d. sequence of steps viewed as a Markov chain with kernel nu
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the good rate function of the LDP for empirical measures is non-negative and vanishes exactly at the stationary measures whose finite-dimensional marginals are the product nu^{otimes}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dz10-ldp
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dz10-ldp | source/paper.txt#prop-2.11-second@L3331-L3335 | the LDP and its rate function
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stated "not hard to prove", not proved: extractor-level SOURCE_GAP.

NODE: prop:2.11#route-dz10
KIND: route
TITLE: Walk local limit via [DZ10] LDP (paper route)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-route-dz10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dz10-ldp, prop:2.11#rate-function-zero, eq:A.15, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: prop:2.11#walk-local-limit
EDGE: ext:dz10-ldp | source/paper.txt#prop-2.11-second@L3331-L3333 | LDP for empirical measures of Markov chains, Corollary 6.5.10 and Theorem 6.5.12
EDGE: prop:2.11#rate-function-zero | source/paper.txt#prop-2.11-second@L3333-L3335 | the rate function is zero only at the i.i.d. product law
EDGE: eq:A.15 | source/paper.txt#prop-2.11-second@L3325-L3327 | the walks to be compared
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11-second@L3327-L3331 | target law of the limit walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node. The sub-exponential decay bound P[E] >= c1 exp(-c2 n^alpha) enters as a hypothesis of the second statement (not as a dependency on prop:2.11.exists); the LDP rate is exponential in n, so the sub-exponential bound makes the conditioning harmless.

NODE: prop:2.11#hoeffding-blocks
KIND: step
TITLE: Shift-averaged block empirical measures concentrate (Hoeffding) on a truncated alphabet
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-hoeffding-blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: window length w = 2N+1; truncation I_K of I to steps with coordinates at most K (finite)
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: the shift-averaged empirical measure of the w-blocks of an i.i.d. sequence of law nu is an average of w non-overlapping block empirical measures, each concentrating around nu^{otimes w} with Hoeffding bound 2 abs(I_K)^w exp(-2 delta^2 n / w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hoeffding
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hoeffding | source/paper.txt#prop-2.11-second@L3325-L3335 | Hoeffding inequality
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: re-route AUTO-11 / S2-P5(a). Modelled as a step because the Lean route replaces the cited [DZ10] LDP.

NODE: prop:2.11#truncation-tail
KIND: step
TITLE: At most epsilon n steps lie outside the truncated alphabet, with probability at least 1 - exp(-cn)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-truncation-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon > 0; nu(I minus I_K) -> 0 as K -> infinity
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: the unconditioned probability that more than epsilon n steps lie outside I_K is at most exp(-c n) (Hoeffding for one indicator)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hoeffding, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hoeffding | source/paper.txt#prop-2.11-second@L3325-L3335 | Hoeffding inequality for one indicator
EDGE: def:Weights.nu | source/paper.txt#prop-2.11-second@L3325-L3335 | nu is a probability measure on I, so the tail vanishes as K grows
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: AUTO-11 / S2-P5(b).

NODE: prop:2.11#conditioned-window-law
KIND: step
TITLE: Conditioning on E(n_k,l,r) (probability at least c1 exp(-c2 n^alpha)) preserves the window law up to o(1); uniform shift gives the expected block empirical measure
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-conditioned-window-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P[E(n_k,l,r)] >= c1 exp(-c2 n_k^alpha) with alpha < 1
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: dividing the exponential concentration bounds by P[E(n_k,l,r)] gives that the law of Zbar^{n_k} restricted to [-N,N] is within total variation o(1) of the law of Z restricted to [-N,N]; the law at a uniform shift is the expected block empirical measure up to O(N/n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#hoeffding-blocks, prop:2.11#truncation-tail, eq:A.15, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#hoeffding-blocks | source/paper.txt#prop-2.11-second@L3325-L3335 | concentration of block empirical measures
EDGE: prop:2.11#truncation-tail | source/paper.txt#prop-2.11-second@L3325-L3335 | control of steps outside the truncated alphabet
EDGE: eq:A.15 | source/paper.txt#prop-2.11-second@L3325-L3335 | the shifted walk whose window law is computed
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11-second@L3325-L3335 | the limit walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: AUTO-11 / S2-P5(c),(d). Probability decomposition (conditional law, uniform shift).

NODE: prop:2.11#route-hoeffding
KIND: route
TITLE: Walk local limit via Hoeffding on a truncated alphabet (AUTO-11 re-route)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3335
CONTRACT_ID: B.prop-2.11-route-hoeffding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#conditioned-window-law, eq:A.15
ROUTES: -
ROUTE_FOR: prop:2.11#walk-local-limit
EDGE: prop:2.11#conditioned-window-law | source/paper.txt#prop-2.11-second@L3325-L3335 | the total-variation estimate for the window
EDGE: eq:A.15 | source/paper.txt#prop-2.11-second@L3325-L3327 | walks to be compared
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node; S2-P5 repair keeps the statement; no rate function needed. The coupling in the statement is the maximal coupling of the two window laws.

NODE: prop:2.11#ghs-coordinate-exchange
KIND: step
TITLE: GHS20 coordinate convention is the swap of the two coordinates of the encoding walk
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
CONTRACT_ID: B.prop-2.11-ghs-coordinate-exchange
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the convention of the KMSW procedure in [GHS20, Section 3.3.1]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the convention of KMSW in GHS20 exchanges the two coordinates of the encoding walk as compared to the present Definition 2.3; this is the only difference when carrying the statement and proof of [GHS20, Lemma 3.13] over
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#prop-2.11-second@L3338-L3340 | the convention of Definition 2.3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention step (attribution to [GHS20, Section 3.3.1]); the swap is irrelevant per S2-P6(iv).

NODE: prop:2.11#locality-finite-window
KIND: step
TITLE: Locality for the finite maps: the ball is the same in every larger finite window map, so Zbar^{n_k} determines B(r) on {U, n_k-1-U > N}
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3341-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3341-L3345
CONTRACT_ID: B.prop-2.11-locality-finite-window
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N large; the finite map m_{-U, n-1-U} built from Zbar^{n}
SOURCE_QUANTIFIERS: on the event U > N and n-1-U > N
SOURCE_CONCLUSION: if no vertex of the ball is on the boundary of m_{-N,N}, then the ball is identical in every bigger map m_{a,b}, a <= -N, b >= N; hence the walk restricted to [-N,N] determines the ball of the finite rooted map exactly as for the infinite map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9#identification, rem:2.10#whole-plane
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9#identification | source/paper.txt#prop-2.11-second@L3341-L3345 | the embedding of m_{-N,N} into bigger maps maps interior vertices to interior vertices
EDGE: rem:2.10#whole-plane | source/paper.txt#prop-2.11-second@L3341-L3345 | the infinite map is the limit of the finite windows
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6(iii): the paper says the lemma holds verbatim, but [GHS20, Lemma 3.13] concerns the infinite map only; the finite-map statement needs this sentence.

NODE: prop:2.11#interior-ball-window
KIND: step
TITLE: For every r, the window Z restricted to [-N,N] determines the ball B(r) of the infinite map with probability tending to 1
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3341-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3341-L3345
CONTRACT_ID: B.prop-2.11-interior-ball-window
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; B(r) the ball of radius r around the root edge in the infinite map built from Z; Z the bi-infinite walk
SOURCE_QUANTIFIERS: N -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as N -> infinity, Z restricted to [-N,N] determines B(r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#finite-degree, def:2.11#edge-enumeration, ext:bg25-def3.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#finite-degree | source/paper.txt#prop-2.11-second@L3341-L3345 | every vertex has finite degree, so B(r) has finitely many edges, each with a finite time index
EDGE: def:2.11#edge-enumeration | source/paper.txt#prop-2.11-second@L3341-L3345 | every edge of the infinite map is some lambda_t
EDGE: ext:bg25-def3.8 | source/paper.txt#prop-2.11-second@L3341-L3345 | faces of the ball are those whose boundary vertices lie in the vertex set, so a face of the ball contains an edge lambda_t with both endpoints in the ball and t in the window (S2-P6(ii))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P6(i),(ii): the ball must be that of [BG25, Def 3.8], not the GHS20 graph ball, because face degrees are unbounded.

NODE: prop:2.11#route-ghs-locality
KIND: route
TITLE: Locality of the ball via [GHS20, Lemma 3.13] taken verbatim (paper route)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
CONTRACT_ID: B.prop-2.11-route-ghs-locality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ghs20-lem3.13, prop:2.11#ghs-coordinate-exchange, prop:2.11#locality-finite-window
ROUTES: -
ROUTE_FOR: prop:2.11#locality
EDGE: ext:ghs20-lem3.13 | source/paper.txt#prop-2.11-second@L3336-L3338 | statement and proof hold verbatim
EDGE: prop:2.11#ghs-coordinate-exchange | source/paper.txt#prop-2.11-second@L3338-L3340 | only difference: the convention of KMSW
EDGE: prop:2.11#locality-finite-window | source/paper.txt#prop-2.11-second@L3340-L3345 | transfer from the infinite map to the finite maps (missing sentence)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node. Paper route.

NODE: prop:2.11#route-direct-locality
KIND: route
TITLE: Locality of the ball by a deterministic ball-from-window comparison (AUTO-11 re-route)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
CONTRACT_ID: B.prop-2.11-route-direct-locality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#interior-ball-window, prop:2.11#locality-finite-window
ROUTES: -
ROUTE_FOR: prop:2.11#locality
EDGE: prop:2.11#interior-ball-window | source/paper.txt#prop-2.11-second@L3341-L3345 | infinite-map statement proved from finite degree and enumeration
EDGE: prop:2.11#locality-finite-window | source/paper.txt#prop-2.11-second@L3340-L3345 | finite-map statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node; decided in spike C (AUTO-11).

NODE: prop:2.11#locality
KIND: step
TITLE: Local convergence of the encoding walks implies local convergence of the encoded maps
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3336-L3345
CONTRACT_ID: B.prop-2.11-locality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; B(r) the graph-distance ball of radius r around the root edge of the infinite map built from Z
SOURCE_QUANTIFIERS: N -> infinity
SOURCE_CONCLUSION: the probability that Z restricted to [-N,N] determines B(r) tends to 1 (same for the finite maps built from Zbar^{n_k} on {U, n_k-1-U > N}); in other words local convergence of the encoding walks implies local convergence of the encoded maps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: prop:2.11#route-ghs-locality, prop:2.11#route-direct-locality
ROUTE_FOR: -
EDGE: prop:2.11#route-ghs-locality | source/paper.txt#prop-2.11-second@L3336-L3345 | paper: [GHS20, Lemma 3.13] verbatim
EDGE: prop:2.11#route-direct-locality | source/paper.txt#prop-2.11-second@L3336-L3345 | AUTO-11 re-route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (walk window to map ball); S2-P6: true for unbounded steps (+1 sentence).

NODE: prop:2.11#maps-local-limit
KIND: step
TITLE: The rooted maps (M_{n_k}, uniform edge) converge in law in the Benjamini-Schramm topology to (M_{-infinity,infinity}, lambda_0)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-second@L3311-L3345
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3311-L3345
CONTRACT_ID: B.prop-2.11-maps-local-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; l, r; {n_k} with the lower bound of the first statement
SOURCE_QUANTIFIERS: k -> infinity; in distribution
SOURCE_CONCLUSION: the laws of (M_{n_k}, lambda_{U_{n_k}}) converge in the Benjamini-Schramm local topology to the law of (M_{-infinity,infinity}, lambda_0) built from Z by the infinite KMSW procedure
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#shift-rooting, prop:2.11#walk-local-limit, prop:2.11#locality, prop:2.11#locally-planar-infinite, def:LocalMap, ext:ghs20-prop3.16
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#shift-rooting | source/paper.txt#prop-2.11-second@L3318-L3324 | reduces to the walks
EDGE: prop:2.11#walk-local-limit | source/paper.txt#prop-2.11-second@L3325-L3335 | local limit of the walks
EDGE: prop:2.11#locality | source/paper.txt#prop-2.11-second@L3336-L3345 | local limit of walks implies local limit of maps
EDGE: prop:2.11#locally-planar-infinite | source/paper.txt#prop-2.11-second@L3336-L3345 | the limit is a point of LocalMap
EDGE: def:LocalMap | source/paper.txt#prop-2.11-second@L3342-L3345 | the topology
EDGE: ext:ghs20-prop3.16 | source/paper.txt#prop-2.11-second@L3311-L3312 | template: the second and third statements follow a similar argument as [GHS20, Proposition 3.16]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly step. The ext:ghs20-prop3.16 edge records the template relation (uniform case); the premises are discharged by the other DEPS, not by that external. Reviewers may remove the template edge.

NODE: prop:2.11#limit-law
KIND: step
TITLE: The limit law is the cylinder-characterized law of (M_{-infinity,infinity}, lambda_0) and does not depend on l, r, {n_k}
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L927-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3325-L3345
CONTRACT_ID: B.prop-2.11-limit-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights
SOURCE_QUANTIFIERS: for all admissible l, r, {n_k}
SOURCE_CONCLUSION: there is a probability measure mu on LocalMap, the law of (M_{-infinity,infinity}, lambda_0) (cylinder probabilities equal walk probabilities, IsPlaneLaw), which is the limit of the rooted laws for every admissible l, r, {n_k}; in particular it does not depend on them
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11#maps-local-limit, def:Weights.IsPlaneLaw, prop:2.11#locally-planar-infinite, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#maps-local-limit | source/paper.txt#prop-2.11@L927-L933 | convergence to the walk-built law
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#prop-2.11@L930-L933 | identification of the limit by cylinder probabilities (AUTO-9)
EDGE: prop:2.11#locally-planar-infinite | source/paper.txt#prop-2.11@L927-L929 | no mass on undefined: the walk-built map is a.s. a point of LocalMap
EDGE: def:Weights.lawZ | source/paper.txt#prop-2.11@L930-L933 | the walk law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P4: "does not depend on the choice" is a consequence of the convergence and of the definition of the limit without reference to (l, r, {n_k}); "converges" means "in distribution".

NODE: prop:2.11.limit_properties
KIND: theorem
TITLE: Proposition 2.11, third statement: M_{-infinity,infinity} is a.s. an infinite planar map with acyclic orientation, no sink and no source
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L927-L929
PROOF_SOURCE: source/paper.txt#prop-2.11-bipolar@L929-L930
CONTRACT_ID: paper.prop_2_11_limit_properties
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the walk-built (M_{-infinity,infinity}, lambda_0) is an infinite bipolar-oriented planar map with no sink and no source (every vertex has an incoming and an outgoing edge, and there is no directed cycle) (S2-Q1)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_2_11_limit_properties.lean
FROZEN_DECL: BipolarBusemann.prop_2_11_limit_properties
FROZEN_ANCHOR_ID: thm.prop_2_11_limit_properties.v1
FROZEN_ABI_SHA256: 5955a09b1076bd8a5b7b946a7f851f6986f26d05b7783b69c0eafb59f8f962d5
DEPS: asm:weights, prop:2.11#locally-planar-infinite, prop:2.11#acyclic, prop:2.11#no-sink-no-source, def:Vtx
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#prop-2.11@L918-L919 | standing assumption
EDGE: prop:2.11#locally-planar-infinite | source/paper.txt#prop-2.11@L927-L929 | infinite locally finite planar rooted map
EDGE: prop:2.11#acyclic | source/paper.txt#prop-2.11@L927-L929 | acyclic orientation
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#prop-2.11@L929-L930 | no sink and no source
EDGE: def:Vtx | source/paper.txt#prop-2.11@L929-L930 | vertices of the map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (third statement: infinite bipolar-oriented map with no sink and no source, rooted at lambda_0).

NODE: prop:2.11.limit
KIND: theorem
TITLE: Proposition 2.11, second statement: Benjamini-Schramm local limit and its identification
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L927-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-second@L3311-L3345
CONTRACT_ID: paper.prop_2_11_limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; l, r in Z>=1 and an increasing sequence {n_k} of distinct positive integers satisfying the bound of the first statement (AUTO-6/AUTO-9)
SOURCE_QUANTIFIERS: there exists the law mu of (M_{-infinity,infinity}, lambda_0) such that, for all admissible l, r, {n_k}
SOURCE_CONCLUSION: the random maps M_{n_k} of size n_k with left boundary length l and right boundary length r, rooted at a uniformly chosen edge, converge in the Benjamini-Schramm local topology to mu; mu is the law of the infinite KMSW image of Z (bi-infinite walk with i.i.d. nu steps) and does not depend on l, r, {n_k}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_2_11_limit.lean
FROZEN_DECL: BipolarBusemann.prop_2_11_limit
FROZEN_ANCHOR_ID: thm.prop_2_11_limit.v1
FROZEN_ABI_SHA256: 0cb4d200770477ec380c13d796ae883fb7b1df554540029c8cb2130989f5c540
DEPS: asm:weights, prop:2.11#maps-local-limit, prop:2.11#limit-law, def:LocalMap, def:Weights.lawMnRooted, def:Weights.IsPlaneLaw, def:coneEvent, ext:ghs20-prop3.16
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#prop-2.11@L918-L919 | standing assumption
EDGE: prop:2.11#maps-local-limit | source/paper.txt#prop-2.11-second@L3311-L3345 | convergence
EDGE: prop:2.11#limit-law | source/paper.txt#prop-2.11@L930-L933 | identification and independence
EDGE: def:LocalMap | source/paper.txt#prop-2.11@L927-L929 | the topology
EDGE: def:Weights.lawMnRooted | source/paper.txt#prop-2.11@L927-L929 | the rooted finite maps
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#prop-2.11@L930-L933 | the limit law
EDGE: def:coneEvent | source/paper.txt#prop-2.11@L924-L926 | the event E(n_k,l,r) of the lower bound hypothesis
EDGE: ext:ghs20-prop3.16 | source/paper.txt#prop-2.11@L934-L934 | the proposition is the generalization of [GHS20, Proposition 3.16]; template only, see prop:2.11#maps-local-limit
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The anchor quantifies over every admissible triple (bound as hypothesis), so no edge to prop:2.11.exists. The ext:ghs20-prop3.16 edge duplicates the template edge of the assembly step and may be dropped by the orchestrator.

NODE: ext:ghs20-prop3.16
KIND: external
TITLE: [GHS20, Proposition 3.16]: local limit of uniform bipolar-oriented maps
STATEMENT_SOURCE: external:GHS20#prop3.16
PROOF_SOURCE: -
CONTRACT_ID: B.ext-ghs20-prop3.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the uniform bipolar-oriented map of n edges, viewed from a uniformly chosen edge, converges in the Benjamini-Schramm topology to the uniform infinite bipolar-oriented map (via sub-exponential decay of E_n, Cramer large deviations and Lemma 3.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Template for the proof of Proposition 2.11 (source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex, prop:BS at L1803-1816 of the tex; its proof uses [DW] sub-exponential decay, Cramer, and Lemma 3.13 = lem:regular L1758-1771).

NODE: ext:ghs20-lem3.13
KIND: external
TITLE: [GHS20, Lemma 3.13]: the ball around the root edge is determined by a window of the walk
STATEMENT_SOURCE: external:GHS20#lem3.13
PROOF_SOURCE: -
CONTRACT_ID: B.ext-ghs20-lem3.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: with probability 1 every vertex of the uniform infinite bipolar-oriented map has finite degree and for every r there is n = n(r) such that B_r(root) is a subgraph of the window map M^{-n,n} with no vertex on its east or west boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHS20 numbering (lem:regular); depends on its Lemma 3.12 (lem:inner), which is part of the external result. S2-P6: true in the general setting with unbounded steps.

NODE: lem:2.14#choose-sequence
KIND: step
TITLE: Choose l, r, {n_k} and constants from Proposition 2.11 with properties (1) and (2)
STATEMENT_SOURCE: source/paper.txt#lem-2.14-proof@L1073-L1083
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1073-L1083
CONTRACT_ID: B.lem-2.14-choose-sequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfying (1.3)-(1.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by Proposition 2.11 there are l, r in Z>=1, an increasing sequence {n_k} and constants c1, c2 > 0, alpha in (0,1) with (1) P[E(n_k,l,r)] >= c1 exp(-c2 n_k^alpha) (E-cand-2: the printed n_k^{-alpha} read as n_k^alpha) and (2) (M_{n_k}, uniform edge e_k) converges in the BS topology to (M_{-infinity,infinity}, lambda_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11.exists, prop:2.11.limit
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11.exists | source/paper.txt#lem-2.14-proof@L1073-L1078 | property (1)
EDGE: prop:2.11.limit | source/paper.txt#lem-2.14-proof@L1079-L1083 | property (2) with the sequence of (1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter/witness choice. Typo T1 (L1076) read as corrected.

NODE: lem:2.14#finite-reflection
KIND: step
TITLE: Reflection of finite maps: M_{n,l,r} and M_{n,r,l} correspond, face types (a,b) become (b,a), C_{n,l,r} = C*_{n,r,l}
STATEMENT_SOURCE: source/paper.txt#lem-2.14-proof@L1084-L1100
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1084-L1100
CONTRACT_ID: B.lem-2.14-finite-reflection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi an orientation-reversing homeomorphism; M_{n_k} the weighted map with boundary lengths (l,r)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: phi maps a face of type (a,b) to a face of type (b,a), so phi(M_{n_k}) is a random Omega*-weighted bipolar-oriented planar map of size n_k with left boundary length r and right boundary length l, phi(e_k) is a uniform edge of it, and the normalizing constants agree: C_{n_k,l,r} = C*_{n_k,r,l}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.dual, def:Weights.lawMn, def:Mnlr, def:1.2.facetype
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.dual | source/paper.txt#lem-2.14-proof@L1084-L1090 | the dual weights
EDGE: def:Weights.lawMn | source/paper.txt#lem-2.14-proof@L1087-L1090 | Definition 1.3 and (1.2) for both weights
EDGE: def:Mnlr | source/paper.txt#lem-2.14-proof@L1087-L1090 | the sets M_{n,l,r} and M_{n,r,l}
EDGE: def:1.2.facetype | source/paper.txt#lem-2.14-proof@L1084-L1087 | face types (a,b) swap under orientation reversal
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: map to its reflection. S2-P1: "c < infinity" read as 0 < c <= 1.

NODE: lem:2.14#mirror-continuous
KIND: step
TITLE: The reflection acts continuously on rooted maps in the BS topology and the laws transport
STATEMENT_SOURCE: source/paper.txt#lem-2.14-proof@L1088-L1092
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1088-L1092
CONTRACT_ID: B.lem-2.14-mirror-continuous
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi orientation reversing
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the mirror image of the radius-r ball is the radius-r ball of the mirror image, so phi is continuous on LocalMap; hence (phi(M_{n_k}), phi(e_k)) converges to phi(M_{-infinity,infinity}, lambda_0) and phi(e_k) is uniform
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:LocalMap.mirror, def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap.mirror | source/paper.txt#lem-2.14-proof@L1088-L1092 | the reflection on LocalMap and its ball-wise definition
EDGE: def:LocalMap | source/paper.txt#lem-2.14-proof@L1088-L1092 | the topology generated by balls
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P7: continuity of the reflection (mirror preserves balls); AUTO-4.

NODE: lem:2.14#probability-transfer
KIND: step
TITLE: P_nu[E(n_k,l,r)] = P_{nu*}[E(n_k,r,l)] for all k
STATEMENT_SOURCE: source/paper.txt#lem-2.14-proof@L1093-L1103
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1093-L1103
CONTRACT_ID: B.lem-2.14-probability-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega and Omega* satisfy (1.3)-(1.5); k >= 1
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: by Corollary 2.6 for nu and for nu*, P_nu[E(n_k,l,r)] = c^{n_k-1} C_{n_k,l,r} and P_{nu*}[E(n_k,r,l)] = c^{n_k-1} C*_{n_k,r,l} with the same constant c, and C_{n_k,l,r} = C*_{n_k,r,l}; hence property (1) holds for E(n_k,r,l) under nu* with the same c1, c2, alpha
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:2.6, lem:2.14#finite-reflection, claim:2.13#dual-properties, lem:2.14#choose-sequence
ROUTES: -
ROUTE_FOR: -
EDGE: cor:2.6 | source/paper.txt#lem-2.14-proof@L1093-L1099 | applied to nu and to nu* (cross-slice)
EDGE: lem:2.14#finite-reflection | source/paper.txt#lem-2.14-proof@L1099-L1103 | equality of the normalizing constants
EDGE: claim:2.13#dual-properties | source/paper.txt#lem-2.14-proof@L1088-L1090 | Omega* satisfies (1.3)-(1.5), so Corollary 2.6 applies
EDGE: lem:2.14#choose-sequence | source/paper.txt#lem-2.14-proof@L1073-L1078 | property (1) for nu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probabilistic decomposition (two applications of Corollary 2.6). Typo/precision S2-P1: c < infinity read as 0 < c <= 1.

NODE: lem:2.14#uniqueness-conclusion
KIND: step
TITLE: Uniqueness of the local limit under Omega* identifies the mirror image of the law
STATEMENT_SOURCE: source/paper.txt#lem-2.14-proof@L1088-L1103
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1088-L1103
CONTRACT_ID: B.lem-2.14-uniqueness-conclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the reflected finite maps are Omega*-weighted with boundary lengths (r,l), admissible for nu* (property (1)), and converge to the mirror image of mu
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by the uniqueness part of Proposition 2.11 applied to Omega*, the mirror image of the law mu of (M_{-infinity,infinity}, lambda_0) is the law mu' of the infinite Omega*-weighted map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11.limit, claim:2.13#dual-properties, lem:2.14#probability-transfer, lem:2.14#mirror-continuous, lem:2.14#finite-reflection, lem:2.14#choose-sequence
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11.limit | source/paper.txt#lem-2.14-proof@L1088-L1103 | uniqueness of the limit applied to Omega*, with boundary lengths exchanged
EDGE: claim:2.13#dual-properties | source/paper.txt#lem-2.14-proof@L1088-L1103 | Proposition 2.11 holds verbatim for Omega*
EDGE: lem:2.14#probability-transfer | source/paper.txt#lem-2.14-proof@L1099-L1103 | property (1) for nu*
EDGE: lem:2.14#mirror-continuous | source/paper.txt#lem-2.14-proof@L1088-L1092 | convergence of the reflected maps
EDGE: lem:2.14#finite-reflection | source/paper.txt#lem-2.14-proof@L1084-L1090 | the reflected maps are the Omega*-weighted maps
EDGE: lem:2.14#choose-sequence | source/paper.txt#lem-2.14-proof@L1073-L1083 | the sequence and the convergence of M_{n_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P7: the statement is distributional ("has the law of"). Uses that weak limits of probability measures on LocalMap are unique (Hausdorff).

NODE: lem:2.14
KIND: theorem
TITLE: Lemma 2.14: the reflection of the infinite Omega-weighted map is the infinite Omega*-weighted map
STATEMENT_SOURCE: source/paper.txt#lem-2.14@L1068-L1070
PROOF_SOURCE: source/paper.txt#lem-2.14-proof@L1071-L1103
CONTRACT_ID: paper.lemma_2_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; mu the law of (M_{-infinity,infinity}, lambda_0) for Omega and mu' the law of the infinite Omega*-weighted map (IsPlaneLaw); phi an orientation-reversing homeomorphism
SOURCE_QUANTIFIERS: for any such phi
SOURCE_CONCLUSION: the image of mu under the reflection phi is mu' (the law of the infinite Omega*-weighted bipolar-oriented planar map (phi(M_{-infinity,infinity}), phi(lambda_0))); S2-P7, AUTO-4, AUTO-9
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_14.lean
FROZEN_DECL: BipolarBusemann.lemma_2_14
FROZEN_ANCHOR_ID: thm.lemma_2_14.v1
FROZEN_ABI_SHA256: 1754d3d4913778aed9f67a4025e9460e1bfece329b8e51cdd79c3a961c6dfa60
DEPS: asm:weights, def:Weights.dual, def:LocalMap.mirror, def:Weights.IsPlaneLaw, lem:2.14#uniqueness-conclusion, claim:2.13#dual-properties
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.14@L1068-L1068 | standing assumption
EDGE: def:Weights.dual | source/paper.txt#lem-2.14@L1068-L1070 | the dual weights Omega*
EDGE: def:LocalMap.mirror | source/paper.txt#lem-2.14@L1068-L1070 | the reflection
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#lem-2.14@L1068-L1070 | laws of the infinite maps for Omega and Omega*
EDGE: lem:2.14#uniqueness-conclusion | source/paper.txt#lem-2.14-proof@L1071-L1103 | the proof
EDGE: claim:2.13#dual-properties | source/paper.txt#lem-2.14@L1068-L1070 | Omega* satisfies (1.3)-(1.5), so mu' is defined
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The paragraph L1105-1110 (fix phi as a reflection and interpret the lemma as a symmetry) is a convention; it is covered by this node and by the consumers (Lemma 2.15 leftmost).

NODE: lem:2.15#vertex-representatives
KIND: step
TITLE: Every vertex x is lambda_i^+ and y is lambda_j^+ for some i, j
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1120-L1124
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1120-L1124
CONTRACT_ID: B.lem-2.15-vertex-representatives
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x, y vertices of M_{-infinity,infinity}
SOURCE_QUANTIFIERS: a.s., for all x, y
SOURCE_CONCLUSION: since (M_{-infinity,infinity}, lambda_0) has no sink and no source and {lambda_n} enumerates all edges, there are i, j in Z with lambda_i^+ = x and lambda_j^+ = y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.11.limit_properties, def:2.11#edge-enumeration
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11.limit_properties | source/paper.txt#lem-2.15-proof@L1121-L1123 | no sink and no source (every vertex has an incoming edge, hence is the head of some lambda_i)
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-2.15-proof@L1122-L1124 | lambda enumerates all edges
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Representatives (j, sigma) in the Lean statement.

NODE: lem:2.15#boundary-is-path
KIND: step
TITLE: The non-missing edges on the boundary of M_{i,infinity} form {lambda_i} union P_x^R
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1124-L1127
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1124-L1127
CONTRACT_ID: B.lem-2.15-boundary-is-path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x = lambda_i^+
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: by Lemma 2.13, the non-missing edges on the boundary of M_{i,infinity} form {lambda_i} union P_x^R (rightmost path from lambda_i^+ to infinity), and likewise {lambda_j} union P_y^R for M_{j,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13.boundaries, lem:2.13.submap, lem:2.15#vertex-representatives, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-2.15-proof@L1124-L1127 | the lower-right boundary increases to {lambda_i} union beta_i^R
EDGE: lem:2.13.submap | source/paper.txt#lem-2.15-proof@L1124-L1127 | M_{i,infinity} is the submap left of the path; non-missing boundary edges are {lambda_i} union beta_i^R
EDGE: lem:2.15#vertex-representatives | source/paper.txt#lem-2.15-proof@L1122-L1124 | x = lambda_i^+
EDGE: def:betaR | source/paper.txt#lem-2.15-proof@L1124-L1127 | P_x^R = beta_i^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P8 and E-cand-3: the boundary of M_{i,infinity} is {lambda_i} union beta_i^R (the printed beta_0 is a typo).

NODE: lem:2.15#finite-difference
KIND: step
TITLE: M_{i,infinity} = M_{j,infinity} union M_{i,j-1} for i < j, so the boundary edge sets differ by finitely many edges
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1127-L1130
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1127-L1130
CONTRACT_ID: B.lem-2.15-finite-difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i < j
SOURCE_QUANTIFIERS: i < j
SOURCE_CONCLUSION: Definitions 2.3 and 2.9 give M_{i,infinity} = M_{j,infinity} union M_{i,j-1} as an equality of edge sets, and the non-missing edges on the boundary of M_{i,infinity} differ from those on the boundary of M_{j,infinity} by finitely many edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9, def:KState.step, def:2.11#edge-enumeration
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9 | source/paper.txt#lem-2.15-proof@L1127-L1129 | Definition 2.9 (increasing union, concatenation of walks)
EDGE: def:KState.step | source/paper.txt#lem-2.15-proof@L1127-L1129 | Definition 2.3: stages compose along the time axis
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-2.15-proof@L1127-L1129 | edge sets are the sets of lambda_t
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P8: the equality is an equality of edge sets.

NODE: lem:2.15#merge
KIND: step
TITLE: Two rightmost paths whose edge sets differ finitely merge
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1129-L1130
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1129-L1130
CONTRACT_ID: B.lem-2.15-merge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P_x^R and P_y^R infinite directed paths whose edge sets differ by finitely many edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P_x^R and P_y^R merge: there are s, t >= 0 with P_x^R(s+n) = P_y^R(t+n) for all n >= 0 (an edge set of a directed path determines its order)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.15#boundary-is-path, lem:2.15#finite-difference
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.15#boundary-is-path | source/paper.txt#lem-2.15-proof@L1129-L1130 | identifies the two paths with boundaries
EDGE: lem:2.15#finite-difference | source/paper.txt#lem-2.15-proof@L1129-L1130 | finite symmetric difference
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P8: indexing of the enumeration P_x^R(k) is never defined (read from 1).

NODE: lem:2.15.right
KIND: theorem
TITLE: Lemma 2.15, rightmost case: rightmost directed paths from any two vertices merge
STATEMENT_SOURCE: source/paper.txt#lem-2.15@L1114-L1118
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1120-L1130
CONTRACT_ID: paper.lemma_2_15_right
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; the infinite Omega-weighted map (M_{-infinity,infinity}, lambda_0)
SOURCE_QUANTIFIERS: almost surely; for all vertices x, y
SOURCE_CONCLUSION: the rightmost directed paths P_x^R and P_y^R in M_{-infinity,infinity} from x, y to infinity exist and merge: there are s, t >= 0 with P_x^R(s+n) = P_y^R(t+n) for all n >= 0 (S2-P8: indexing)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_15_right.lean
FROZEN_DECL: BipolarBusemann.lemma_2_15_right
FROZEN_ANCHOR_ID: thm.lemma_2_15_right.v1
FROZEN_ABI_SHA256: 235c44386a95f1301f596de12c1160cb95f50009ebbd531b02a94f2172c108f0
DEPS: asm:weights, lem:2.15#vertex-representatives, lem:2.15#boundary-is-path, lem:2.15#finite-difference, lem:2.15#merge, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.15@L1114-L1115 | standing assumption
EDGE: lem:2.15#vertex-representatives | source/paper.txt#lem-2.15-proof@L1120-L1124 | vertices as heads of lambda_i, lambda_j
EDGE: lem:2.15#boundary-is-path | source/paper.txt#lem-2.15-proof@L1124-L1127 | boundaries of M_{i,infinity}, M_{j,infinity}
EDGE: lem:2.15#finite-difference | source/paper.txt#lem-2.15-proof@L1127-L1130 | finite difference of boundaries
EDGE: lem:2.15#merge | source/paper.txt#lem-2.15-proof@L1129-L1130 | merging
EDGE: def:betaR | source/paper.txt#lem-2.15@L1114-L1118 | existence of the rightmost path as beta_i^R (AUTO-14 isSome)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (rightmost case).

NODE: lem:2.15#mirror-paths
KIND: step
TITLE: The reflection maps rightmost directed paths of the Omega*-map to leftmost directed paths of M_{-infinity,infinity}
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1138
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1138
CONTRACT_ID: B.lem-2.15-mirror-paths
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi the fixed reflection; (M-bar, lambda-bar) = phi(M_{-infinity,infinity}, lambda_0) the infinite Omega*-weighted map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: applying phi to the rightmost directed path from phi(x) to infinity in the reflected map gives the leftmost directed path from x to infinity in M_{-infinity,infinity}; so the merging statement for the rightmost paths of the reflected (Omega*) map gives merging of the leftmost paths
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:LocalMap.mirror, lem:2.14, lem:2.15.right, claim:2.13#dual-properties
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap.mirror | source/paper.txt#lem-2.15-proof@L1131-L1138 | reflection exchanges left and right
EDGE: lem:2.14 | source/paper.txt#lem-2.15-proof@L1131-L1134 | the reflected map is the infinite Omega*-weighted map
EDGE: lem:2.15.right | source/paper.txt#lem-2.15-proof@L1131-L1136 | rightmost statement for the reflected map (Omega* instance of the anchor)
EDGE: claim:2.13#dual-properties | source/paper.txt#lem-2.15-proof@L1131-L1134 | Omega* satisfies (1.3)-(1.5), so the rightmost statement applies
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (map to reflection). The Lean anchor is stated for general W, so the Omega* instance is the same theorem; claim:2.13#dual-properties records the hypothesis check.

NODE: lem:2.15.left
KIND: theorem
TITLE: Lemma 2.15, leftmost case: leftmost directed paths from any two vertices merge
STATEMENT_SOURCE: source/paper.txt#lem-2.15@L1114-L1118
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1138
CONTRACT_ID: paper.lemma_2_15_left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; the infinite Omega-weighted map
SOURCE_QUANTIFIERS: almost surely; for all vertices x, y
SOURCE_CONCLUSION: the same merging statement with leftmost directed paths
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_15_left.lean
FROZEN_DECL: BipolarBusemann.lemma_2_15_left
FROZEN_ANCHOR_ID: thm.lemma_2_15_left.v1
FROZEN_ABI_SHA256: aaf42645dce86e7480e91afd596a6a9695e086b2ad48e79528efeb85a86fe0ca
DEPS: asm:weights, lem:2.15#mirror-paths, lem:2.15#vertex-representatives
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.15@L1114-L1115 | standing assumption
EDGE: lem:2.15#mirror-paths | source/paper.txt#lem-2.15-proof@L1131-L1138 | reflection argument
EDGE: lem:2.15#vertex-representatives | source/paper.txt#lem-2.15-proof@L1131-L1134 | vertices phi(x), phi(y)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (leftmost case).

NODE: def:IsLeftmostGeodesic
KIND: definition
TITLE: Leftmost XDP geodesic from the source to the sink (Definition 2.16)
STATEMENT_SOURCE: source/paper.txt#def-2.16@L1159-L1167
PROOF_SOURCE: source/paper.txt#def-2.16@L1159-L1167
CONTRACT_ID: paper.IsLeftmostGeodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; m a finite bipolar-oriented planar map (the only use, S2-P9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a directed path p from the source to the sink with length XDP_m(source, sink) (an XDP geodesic) such that every XDP geodesic lies weakly to the right of p (in the closed right side of p, including p)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/IsLeftmostGeodesic.lean
FROZEN_DECL: BipolarBusemann.IsLeftmostGeodesic
FROZEN_ANCHOR_ID: def.IsLeftmostGeodesic.v1
FROZEN_ABI_SHA256: dae6afeaa724a5663dee4dfe4429bd0673379b7e935a13d8401a1ee406af781e
DEPS: def:XDPKind.dist, def:IsBipolar, def:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#def-2.16@L1160-L1162 | XDP distance of Definition 1.2
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1159-L1160 | finite bipolar-oriented maps with a source and a sink
EDGE: def:2.1 | source/paper.txt#def-2.16@L1159-L1160 | finite planar maps with orientation
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor. S2-P9: the "three-path region" is meaningful only source-to-sink in a bipolar map; in that case both auxiliary paths are the right boundary.

NODE: def:IsRightmostGeodesic
KIND: definition
TITLE: Rightmost XDP geodesic from the source to the sink (Definition 2.16)
STATEMENT_SOURCE: source/paper.txt#def-2.16@L1159-L1167
PROOF_SOURCE: source/paper.txt#def-2.16@L1159-L1167
CONTRACT_ID: paper.IsRightmostGeodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; m a finite bipolar-oriented planar map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: an XDP geodesic p such that every XDP geodesic lies weakly to the left of p
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/IsRightmostGeodesic.lean
FROZEN_DECL: BipolarBusemann.IsRightmostGeodesic
FROZEN_ANCHOR_ID: def.IsRightmostGeodesic.v1
FROZEN_ABI_SHA256: e6d1871fe020c7dd76e9c430206a2118744dc3444de4615627da0f135e8c6d05
DEPS: def:XDPKind.dist, def:IsBipolar, def:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#def-2.16@L1160-L1162 | XDP distance of Definition 1.2
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1159-L1160 | finite bipolar-oriented maps
EDGE: def:2.1 | source/paper.txt#def-2.16@L1159-L1160 | finite planar maps with orientation
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:2.16#unique-extreme
KIND: step
TITLE: Existence and uniqueness of the leftmost (rightmost) XDP geodesic source to sink
STATEMENT_SOURCE: source/paper.txt#def-2.16@L1168-L1170
PROOF_SOURCE: source/paper.txt#def-2.16@L1168-L1170
CONTRACT_ID: B.def-2.16-unique-extreme
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a finite bipolar-oriented planar map; XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is a directed path from the source to the sink (the left boundary path of the external face), hence there is a unique leftmost (resp. rightmost) XDP geodesic from the source to the sink
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsLeftmostGeodesic, def:IsRightmostGeodesic, def:IsBipolar
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsLeftmostGeodesic | source/paper.txt#def-2.16@L1168-L1170 | leftmost geodesic
EDGE: def:IsRightmostGeodesic | source/paper.txt#def-2.16@L1168-L1170 | rightmost geodesic
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1267-L1270 | the left boundary path of the external face is a directed path from source to sink
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P9: "It is clear that ..." (L1168) and "always exists" (L1267-1270) are unproved; the audit repair: prefixes of geodesics are geodesics (XDP(s,v)=i at position i), so two geodesics agree in position at common vertices and the left envelope is a geodesic. This step also carries the existence sentence of L1267-1270.

NODE: def:2.17#finite-mass
KIND: step
TITLE: C_{l,r} is finite and positive: C_{l,r} = P[E(r), L(tau_r) = l] <= C_r <= 1
STATEMENT_SOURCE: source/paper.txt#def-2.17-wd@L1200-L1202
PROOF_SOURCE: source/paper.txt#def-2.17-wd@L1238-L1240
CONTRACT_ID: B.def-2.17-finite-mass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.5); l, r >= 1; footnote 11: sum over M_{l,r} of c^{s(m)} prod omega^{f(m)} > 0 for positivity
SOURCE_QUANTIFIERS: l, r >= 1
SOURCE_CONCLUSION: the total mass C_{l,r} of (2.14) is finite (so the Boltzmann distribution is well-defined); the map of Definition 2.17 is the map of (2.16) conditioned to have left boundary length l, equivalently fixing the left boundary length in Lemma 2.18
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.18, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.18 | source/paper.txt#def-2.17-wd@L1238-L1240 | Lemma 2.18 gives C_r = P[E(r)] <= 1 and the law (2.16), of which the Boltzmann map is the conditioned version
EDGE: def:Weights.nu | source/paper.txt#def-2.17-wd@L1190-L1192 | c = (1+sum omega)^{-1} in (0,1] (AUTO-7)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P11(i),(ii): the identification C_{l,r} = P[E(r), L(tau_r)=l] is not stated; the order of presentation is reversed but not circular. Positivity is the footnote-11 premise (AUTO-12), carried by the statements of Lemma 2.19.

NODE: def:Weights.lawMLR
KIND: definition
TITLE: Boltzmann Omega-weighted bipolar-oriented planar map M_{l,r} (Definition 2.17, (2.14))
STATEMENT_SOURCE: source/paper.txt#def-2.17@L1179-L1197
PROOF_SOURCE: source/paper.txt#def-2.17@L1179-L1197
CONTRACT_ID: paper.Weights.lawMLR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.5); l, r >= 1; M_{l,r} non-empty (footnote 10, vacuous) with positive total weight (footnote 11, AUTO-12)
SOURCE_QUANTIFIERS: l, r >= 1
SOURCE_CONCLUSION: the random bipolar-oriented planar map M with l left and r right boundary edges has distribution P[M = m] = C_{l,r}^{-1} c^{s(m)} prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)} for m in M_{l,r} and 0 otherwise, where c = (1 + sum omega_{a,b})^{-1} and C_{l,r} > 0 is the normalizing constant
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Maps/Weights_lawMLR.lean
FROZEN_DECL: BipolarBusemann.Weights.lawMLR
FROZEN_ANCHOR_ID: def.Weights.lawMLR.v1
FROZEN_ABI_SHA256: bda20a5fb235eff30dd26d4f26e793790728b8948ecaf9aca9a464a83a11d391
DEPS: def:Mnlr, def:1.2.facetype, def:Weights.nu, def:2.17#finite-mass
ROUTES: -
ROUTE_FOR: -
EDGE: def:Mnlr | source/paper.txt#def-2.17@L1179-L1182 | the set M_{l,r} of finite bipolar maps with l left and r right boundary edges (union over n)
EDGE: def:1.2.facetype | source/paper.txt#def-2.17@L1171-L1177 | face types and numbers f_{a,b}(m), size s(m)
EDGE: def:Weights.nu | source/paper.txt#def-2.17@L1190-L1192 | c = (1+sum omega)^{-1}
EDGE: def:2.17#finite-mass | source/paper.txt#def-2.17@L1200-L1202 | well-definedness: finite total mass C_{l,r}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (source characterization requires well-definedness first, def:2.17#finite-mass). Footnote 10 is excluded (always true, S2-P10); footnote 11 is AUTO-12.

NODE: def:tauR
KIND: definition
TITLE: Hitting time tau_r of -r by the second coordinate R
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1214
PROOF_SOURCE: source/paper.txt#lem-2.18@L1211-L1214
CONTRACT_ID: paper.tauR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = (L,R) with i.i.d. increments of law nu, Z(0) = (0,0); r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: tau_r is the smallest n in Z>=1 with R(n) = -r (valued in infinity if there is none; finite a.s.)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/tauR.lean
FROZEN_DECL: BipolarBusemann.tauR
FROZEN_ANCHOR_ID: def.tauR.v1
FROZEN_ABI_SHA256: c5328ec9ef7812cab472d0b3115435abfa5f25a0053aa97c85139f0937a894b5
DEPS: def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawZ | source/paper.txt#lem-2.18@L1211-L1214 | the walk Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:eventR
KIND: definition
TITLE: The event E(r) = {L(n) >= 0 for all n in [0,tau_r]}, (2.15)
STATEMENT_SOURCE: source/paper.txt#eq-2.15@L1215-L1217
PROOF_SOURCE: source/paper.txt#eq-2.15@L1215-L1217
CONTRACT_ID: paper.eventR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E(r) = {L(n) >= 0 for all n in [0,tau_r] cap Z} (if tau_r is infinity, all n in Z>=0)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/KMSW/eventR.lean
FROZEN_DECL: BipolarBusemann.eventR
FROZEN_ANCHOR_ID: def.eventR.v1
FROZEN_ABI_SHA256: a24d06d6b9f64070a40981d9ffd4c0c792ff1f5ef4f3ea516833203fe8d743ad
DEPS: def:tauR
ROUTES: -
ROUTE_FOR: -
EDGE: def:tauR | source/paper.txt#eq-2.15@L1215-L1217 | the hitting time
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (display (2.15)).

NODE: lem:2.18#tau-finite
KIND: step
TITLE: tau_r < infinity almost surely and C_r = P[E(r)] lies in (0,1)
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1226
PROOF_SOURCE: source/paper.txt#lem-2.18@L1211-L1226
CONTRACT_ID: B.lem-2.18-tau-finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.5); r >= 1
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: tau_r is almost surely finite (R has mean zero, is non-degenerate and decreases only by steps -1) and P[E(r)] lies in (0,1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.10, asm:weights, def:eventR, def:tauR
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.10 | source/paper.txt#lem-2.18@L1211-L1214 | R oscillates, hence hits -r
EDGE: asm:weights | source/paper.txt#lem-2.18@L1211-L1214 | (1.3), (1.4): some face has b >= 2 so P[E(r)] < 1; r consecutive (1,-1) steps give P[E(r)] >= c^r > 0
EDGE: def:eventR | source/paper.txt#lem-2.18@L1226-L1226 | E(r)
EDGE: def:tauR | source/paper.txt#lem-2.18@L1211-L1214 | tau_r
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P11(iii),(iv): tau_r < infinity is presupposed by the definition of E(r) and C_r in (0,1) is asserted without proof; repair: C_r >= c^r and C_r <= 1 - P[first step has x >= 1].

NODE: lem:2.18#walk-set-equality
KIND: step
TITLE: Walks Z restricted to [0,tau_r-1] satisfying E(r) are exactly the walks satisfying E(n,l,r), n, l >= 1, followed by a (1,-1) step
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1241-L1247
PROOF_SOURCE: source/paper.txt#lem-2.18@L1241-L1247
CONTRACT_ID: B.lem-2.18-walk-set-equality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: under E(r) one must have Z(tau_r) - Z(tau_r - 1) = (1,-1), and the set of walks Z restricted to [0,tau_r-1] satisfying E(r) is exactly the union over n, l >= 1 of the set of walks Z restricted to [0,n-1] satisfying E(n,l,r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:coneEvent, def:eventR, def:tauR, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:coneEvent | source/paper.txt#lem-2.18@L1241-L1245 | the event E(n,l,r) in (2.3)
EDGE: def:eventR | source/paper.txt#lem-2.18@L1241-L1245 | the event E(r) in (2.15)
EDGE: def:tauR | source/paper.txt#lem-2.18@L1241-L1245 | the hitting time
EDGE: def:Step | source/paper.txt#lem-2.18@L1241-L1243 | down-steps of R are exactly (1,-1) (increments in I)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P11(v): the set equality is right because R(j) > -r for j < tau_r iff R(j) >= -r+1.

NODE: lem:2.18#length-size
KIND: step
TITLE: The length of the walk equals s(m) - 1 for the associated map m
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1245-L1248
PROOF_SOURCE: source/paper.txt#lem-2.18@L1245-L1248
CONTRACT_ID: B.lem-2.18-length-size
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m the map associated with a walk Z via the KMSW procedure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by Definition 2.3 the length of the walk Z (number of steps) is s(m) - 1, where s(m) is the number of edges of m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#lem-2.18@L1245-L1248 | Definition 2.3: the map built from n steps has size n+1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter relation used in (2.17).

NODE: lem:2.18#bijection-both-ways
KIND: step
TITLE: Theorem 2.5 in both directions: every m in M_r arises from a walk satisfying E(r), and every such walk gives such an m
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1241-L1248
PROOF_SOURCE: source/paper.txt#lem-2.18@L1241-L1248
CONTRACT_ID: B.lem-2.18-bijection-both-ways
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the KMSW procedure maps the walks Z restricted to [0,tau_r-1] with E(r) onto the maps in M_r = union over l of M_{l,r}, bijectively; in particular M(r) lies in M_r and the conditional probability of leaving M_r is zero
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.5, def:ConeWalk, lem:2.18#walk-set-equality
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5 | source/paper.txt#lem-2.18@L1241-L1247 | forward map, injectivity and surjectivity of the KMSW bijection (cross-slice)
EDGE: def:ConeWalk | source/paper.txt#lem-2.18@L1241-L1247 | walks of Theorem 2.5
EDGE: lem:2.18#walk-set-equality | source/paper.txt#lem-2.18@L1243-L1247 | the walk class
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P11 last paragraph: the proof uses Theorem 2.5 in both directions (closes S1-Q3; the cone-free bijection of L697 is not used).

NODE: eq:2.17
KIND: display
TITLE: Probability of a single walk, (2.17)
STATEMENT_SOURCE: source/paper.txt#eq-2.17@L1249-L1253
PROOF_SOURCE: source/paper.txt#eq-2.17@L1249-L1253
CONTRACT_ID: B.eq-2.17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a walk with associated map m; (2.4)-(2.6) proved without conditioning
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[Z restricted to [0,s(m)-1] = Z] = c^{s(m)-1} prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.5, eq:2.6, cor:2.6#face-count, lem:2.18#length-size
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.5 | source/paper.txt#eq-2.17@L1249-L1253 | product of nu over the steps equals c^{n-1} prod omega^{#(-x,y)}
EDGE: eq:2.6 | source/paper.txt#eq-2.17@L1249-L1253 | the unconditioned computation of (2.4)-(2.6)
EDGE: cor:2.6#face-count | source/paper.txt#eq-2.17@L1249-L1253 | #(-x,y) = f_{y+1,x+1}(m)
EDGE: lem:2.18#length-size | source/paper.txt#eq-2.17@L1249-L1253 | length s(m)-1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.17).

NODE: eq:2.18
KIND: display
TITLE: Conditional probability of m given E(r), (2.18)
STATEMENT_SOURCE: source/paper.txt#eq-2.18@L1255-L1265
PROOF_SOURCE: source/paper.txt#eq-2.18@L1255-L1265
CONTRACT_ID: B.eq-2.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_r
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[M(r) = m | E(r)] = P[E(r)]^{-1} P[Z restricted to [0,s(m)-1] = Z, Z(s(m)) - Z(s(m)-1) = (1,-1)] = (c^{s(m)} / P[E(r)]) prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.17, lem:2.18#bijection-both-ways, lem:2.18#walk-set-equality, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.17 | source/paper.txt#eq-2.18@L1255-L1265 | single walk probability
EDGE: lem:2.18#bijection-both-ways | source/paper.txt#eq-2.18@L1255-L1260 | M(r) = m iff the walk is the one of m followed by a (1,-1) step
EDGE: lem:2.18#walk-set-equality | source/paper.txt#eq-2.18@L1255-L1260 | the final step is forced to be (1,-1), probability c
EDGE: def:Weights.nu | source/paper.txt#eq-2.18@L1262-L1265 | nu(1,-1) = c
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.18); the extra factor c is nu(1,-1).

NODE: lem:2.18
KIND: theorem
TITLE: Lemma 2.18: law of the KMSW image of the walk conditioned on E(r)
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1226
PROOF_SOURCE: source/paper.txt#lem-2.18@L1241-L1265
CONTRACT_ID: paper.lemma_2_18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; r in Z>=1; Z = (L,R) i.i.d. nu increments with Z(0) = (0,0)
SOURCE_QUANTIFIERS: for each r >= 1
SOURCE_CONCLUSION: conditioned on E(r), the image M(r) of Z restricted to [0,tau_r-1] under the KMSW procedure has the law (2.16): P[M(r) = m | E(r)] = C_r^{-1} c^{s(m)} prod omega^{f(m)} for m in M_r (zero otherwise), c = (1+sum omega)^{-1}, and C_r = P[E(r)] in (0,1)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_18.lean
FROZEN_DECL: BipolarBusemann.lemma_2_18
FROZEN_ANCHOR_ID: thm.lemma_2_18.v1
FROZEN_ABI_SHA256: a85ce8b70f9164ebb949aae2b1e79e261e57a4bf131e9ce31527f61f34f2caaa
DEPS: asm:weights, def:tauR, def:eventR, def:Mnlr, def:KReps, def:runSteps, lem:2.18#tau-finite, lem:2.18#bijection-both-ways, eq:2.18, cor:2.6, lem:2.8, lem:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.18@L1211-L1211 | standing assumption
EDGE: def:tauR | source/paper.txt#lem-2.18@L1211-L1214 | tau_r
EDGE: def:eventR | source/paper.txt#lem-2.18@L1215-L1217 | E(r)
EDGE: def:Mnlr | source/paper.txt#lem-2.18@L1217-L1226 | the maps M_r
EDGE: def:KReps | source/paper.txt#lem-2.18@L1217-L1226 | KMSW image represents a map class
EDGE: def:runSteps | source/paper.txt#lem-2.18@L1217-L1219 | KMSW image of Z restricted to [0,tau_r-1]
EDGE: lem:2.18#tau-finite | source/paper.txt#lem-2.18@L1211-L1226 | tau_r finite and C_r in (0,1)
EDGE: lem:2.18#bijection-both-ways | source/paper.txt#lem-2.18@L1241-L1247 | the image is in M_r and (2.16) is a law on it
EDGE: eq:2.18 | source/paper.txt#lem-2.18@L1255-L1265 | comparison with (2.16)
EDGE: cor:2.6 | source/paper.txt#lem-2.18@L1241-L1241 | cross-slice: the proof of Corollary 2.6 is reused
EDGE: lem:2.8 | source/paper.txt#lem-2.18@L1241-L1241 | cross-slice: used through the proof of Corollary 2.6 (slice A expects this edge)
EDGE: lem:2.7 | source/paper.txt#lem-2.18@L1241-L1241 | cross-slice: used through the proof of Corollary 2.6 (slice A expects this edge)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The edges to lem:2.7 and lem:2.8 are indirect (through thm:2.5 / cor:2.6) and were requested by slice A; the orchestrator may drop them. Typos P1 (c < infinity read 0 < c <= 1).

NODE: lem:2.19#classes
KIND: step
TITLE: The map classes M^L_{l,h}, M^R_{h,r}, M^h_{l,r}
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1308-L1317
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1308-L1317
CONTRACT_ID: B.lem-2.19-classes
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; l, r, h >= 1
SOURCE_QUANTIFIERS: h with P[abs(P) = h] > 0
SOURCE_CONCLUSION: M^L_{l,h}: bipolar maps with l left and h right boundary edges whose right boundary is the unique XDP geodesic from source to sink; M^R_{h,r}: bipolar maps with h left and r right boundary edges whose left boundary is an (not necessarily unique) XDP geodesic; M^h_{l,r}: maps in M_{l,r} with XDP distance source-to-sink equal to h
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:XDPKind.dist, def:Mnlr, def:IsBipolar
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#lem-2.19-proof@L1308-L1317 | XDP distance
EDGE: def:Mnlr | source/paper.txt#lem-2.19-proof@L1308-L1317 | bipolar maps with prescribed boundary lengths
EDGE: def:IsBipolar | source/paper.txt#lem-2.19-proof@L1308-L1317 | bipolar maps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node (parameter choice h; the asymmetry reflects the leftmost geodesic). Typo T3(ii).

NODE: lem:2.19#geodesic-prefix
KIND: step
TITLE: Prefix property of geodesics: XDP(s,v) = i and XDP(v,t) = h - i for v at position i on a geodesic
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
CONTRACT_ID: B.lem-2.19-geodesic-prefix
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P an XDP geodesic from the source s to the sink t of length h; v on P at position i
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: XDP(s,v) = i and XDP(v,t) = h - i (otherwise replacing the prefix would shorten/lengthen P)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:XDPKind.dist, def:IsBipolar
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#lem-2.19-proof@L1318-L1327 | XDP distance
EDGE: def:IsBipolar | source/paper.txt#lem-2.19-proof@L1318-L1327 | acyclic orientation
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P12: the geodesic prefix property is used (implicitly) to prove that Phi is a bijection but is never stated.

NODE: lem:2.19#cut-pieces-in-classes
KIND: step
TITLE: Cutting m in M^h_{l,r} along its leftmost XDP geodesic gives m^L in M^L_{l,h} and m^R in M^R_{h,r}
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
CONTRACT_ID: B.lem-2.19-cut-pieces-in-classes
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M^h_{l,r}; P the leftmost XDP geodesic
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the two submaps formed by cutting m along P lie in the classes: m^L in M^L_{l,h} (nothing strictly left of P so P is the unique geodesic of m^L) and m^R in M^R_{h,r} (P is a geodesic); pieces may be pinched
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#classes, lem:2.19#geodesic-prefix, def:IsLeftmostGeodesic, def:2.16#unique-extreme
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#classes | source/paper.txt#lem-2.19-proof@L1318-L1327 | target classes
EDGE: lem:2.19#geodesic-prefix | source/paper.txt#lem-2.19-proof@L1318-L1327 | sub-segments of P are geodesics
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19-proof@L1318-L1327 | definition of the cutting geodesic
EDGE: def:2.16#unique-extreme | source/paper.txt#lem-2.19-proof@L1318-L1327 | the leftmost geodesic exists and is unique
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P12(a),(c): the paper says "the inverse bijection is given by cutting" without verifying that the pieces lie in the classes; pinched pieces (right boundary sharing edges with the left boundary) are the common case.

NODE: lem:2.19#glue-in-class
KIND: step
TITLE: Gluing m^L in M^L_{l,h} and m^R in M^R_{h,r} gives a map in M^h_{l,r} whose leftmost XDP geodesic is the glue line
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
CONTRACT_ID: B.lem-2.19-glue-in-class
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m^L in M^L_{l,h}; m^R in M^R_{h,r}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the glued map belongs to M_{l,r}, has XDP distance h between source and sink, and its leftmost XDP geodesic is the identified boundary: every path in the glued map is a concatenation of pieces in m^L and m^R between consecutive vertices of P, and in each piece the XDP inequality compares with the segment of P
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#classes, lem:2.19#geodesic-prefix, def:IsLeftmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#classes | source/paper.txt#lem-2.19-proof@L1318-L1327 | source classes
EDGE: lem:2.19#geodesic-prefix | source/paper.txt#lem-2.19-proof@L1318-L1327 | comparison of pieces with the segment of the geodesic
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19-proof@L1318-L1327 | the glue line is leftmost
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P12(b): the glued map has XDP distance h and the glue line as its leftmost geodesic (uniqueness in m^L, geodesic left boundary in m^R); not argued in the paper.

NODE: lem:2.19#Phi
KIND: step
TITLE: The gluing map Phi : M^L_{l,h} x M^R_{h,r} -> M^h_{l,r} and the cutting map Phi^{-1}: a bijection
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
CONTRACT_ID: B.lem-2.19-Phi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r, h >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Phi(m^L,m^R) identifies the right boundary of m^L with the left boundary of m^R respecting orientations; Phi is a bijection from M^L_{l,h} x M^R_{h,r} onto M^h_{l,r} (the paper writes M_{l,r}, T3(i)), with inverse given by cutting along the leftmost XDP geodesic from source to sink
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#cut-pieces-in-classes, lem:2.19#glue-in-class, def:2.16#unique-extreme
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#cut-pieces-in-classes | source/paper.txt#lem-2.19-proof@L1323-L1327 | the inverse maps into the product of classes
EDGE: lem:2.19#glue-in-class | source/paper.txt#lem-2.19-proof@L1318-L1323 | Phi maps into M^h_{l,r} and the glue line is the cutting geodesic
EDGE: def:2.16#unique-extreme | source/paper.txt#lem-2.19-proof@L1323-L1327 | cutting is well-defined
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction/bijection step. Typo T3(i) read as corrected (image is M^h_{l,r}).

NODE: eq:2.19
KIND: display
TITLE: Size identity s(m) = s(m^L) + s(m^R) - h, (2.19)
STATEMENT_SOURCE: source/paper.txt#eq-2.19@L1328-L1334
PROOF_SOURCE: source/paper.txt#eq-2.19@L1328-L1334
CONTRACT_ID: B.eq-2.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M^h_{l,r}; (m^L,m^R) = Phi^{-1}(m)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: s(m) = s(m^L) + s(m^R) - h (the edge set of m is the union of those of m^L, m^R, disjoint except the h edges of the geodesic counted twice)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#Phi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#Phi | source/paper.txt#eq-2.19@L1328-L1334 | edge sets of m, m^L, m^R via the cutting
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.19). Typo T3(ii): M^h_{l,r}.

NODE: eq:2.20
KIND: display
TITLE: Face-type identity f_{a,b}(m) = f_{a,b}(m^L) + f_{a,b}(m^R), (2.20)
STATEMENT_SOURCE: source/paper.txt#eq-2.20@L1336-L1340
PROOF_SOURCE: source/paper.txt#eq-2.20@L1336-L1340
CONTRACT_ID: B.eq-2.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M^h_{l,r}; (m^L,m^R) = Phi^{-1}(m)
SOURCE_QUANTIFIERS: a, b >= 1
SOURCE_CONCLUSION: f_{a,b}(m) = f_{a,b}(m^L) + f_{a,b}(m^R) for all a, b >= 1 (faces of type (a,b) of m are the disjoint union of those of m^L and m^R; types are unchanged by cutting)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#Phi, def:1.2.facetype
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#Phi | source/paper.txt#eq-2.20@L1336-L1340 | faces of m, m^L, m^R via the cutting
EDGE: def:1.2.facetype | source/paper.txt#eq-2.20@L1336-L1340 | face types are local to left and right boundary paths
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.20). S2-P12: faces of m are the non-external faces of m^L and m^R; types are a local property.

NODE: eq:2.21
KIND: display
TITLE: Conditional law of M given abs(P) = h factors, (2.21)
STATEMENT_SOURCE: source/paper.txt#eq-2.21@L1341-L1357
PROOF_SOURCE: source/paper.txt#eq-2.21@L1341-L1357
CONTRACT_ID: B.eq-2.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M^h_{l,r}; (m^L,m^R) = Phi^{-1}(m); P[abs(P) = h] > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[M = m | abs(P) = h] = (c^{-h} / (C_{l,r} P[abs(P) = h])) (c^{s(m^L)} prod omega^{f(m^L)}) (c^{s(m^R)} prod omega^{f(m^R)})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.lawMLR, eq:2.19, eq:2.20, lem:2.19#Phi
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawMLR | source/paper.txt#eq-2.21@L1341-L1344 | the Boltzmann law (2.14)
EDGE: eq:2.19 | source/paper.txt#eq-2.21@L1341-L1348 | size identity
EDGE: eq:2.20 | source/paper.txt#eq-2.21@L1341-L1348 | face-type identity
EDGE: lem:2.19#Phi | source/paper.txt#eq-2.21@L1341-L1344 | the event abs(P) = h is the image of Phi
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.21). Typo T3(iii): P[M = m | ...].

NODE: lem:2.19#parts-defined
KIND: step
TITLE: The leftmost XDP geodesic, M^L, M^R and its length are almost surely defined (isSome)
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1318-L1327
CONTRACT_ID: B.lem-2.19-parts-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega, l, r; positive total weight (footnote 11, AUTO-12)
SOURCE_QUANTIFIERS: almost surely under the Boltzmann law
SOURCE_CONCLUSION: M^L, M^R (the classes of the left and right parts of the leftmost XDP geodesic) and abs(P) are uniquely determined by the class of M, hence defined almost surely
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:leftPart_opt, def:rightPart_opt, def:2.16#unique-extreme, lem:2.19#Phi
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftPart_opt | source/paper.txt#lem-2.19@L1272-L1285 | M^L as a function of the class
EDGE: def:rightPart_opt | source/paper.txt#lem-2.19@L1272-L1285 | M^R as a function of the class
EDGE: def:2.16#unique-extreme | source/paper.txt#lem-2.19@L1272-L1280 | unique leftmost XDP geodesic
EDGE: lem:2.19#Phi | source/paper.txt#lem-2.19-proof@L1318-L1327 | the parts are the components of Phi^{-1}, hence unique
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-14 (a.s. isSome conjunct): strengthening of the printed statement.

NODE: def:leftPart_opt
KIND: definition
TITLE: M^L as a function of the map class (leftmost geodesic, Lemma 2.19)
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
PROOF_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
CONTRACT_ID: paper.leftPart?
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a class c of finite bipolar maps
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the submap of M consisting of vertices, edges and faces weakly to the left of the leftmost XDP geodesic P (including P), as a function of the class c (some x if uniquely determined, none otherwise)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/leftPart_opt.lean
FROZEN_DECL: BipolarBusemann.leftPart?
FROZEN_ANCHOR_ID: def.leftPart?.v1
FROZEN_ABI_SHA256: 65984f10eba3c67ed9ff53004111dd01bbff4590656afc556aa1ecc9808a56a3
DEPS: def:IsLeftmostGeodesic, def:Mnlr
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19@L1272-L1280 | the geodesic P
EDGE: def:Mnlr | source/paper.txt#lem-2.19@L1272-L1280 | classes of finite maps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:rightPart_opt
KIND: definition
TITLE: M^R as a function of the map class (leftmost geodesic, Lemma 2.19)
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
PROOF_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
CONTRACT_ID: paper.rightPart?
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a class c of finite bipolar maps
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the submap of M consisting of vertices, edges and faces weakly to the right of the leftmost XDP geodesic P (including P), as a function of the class c
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/rightPart_opt.lean
FROZEN_DECL: BipolarBusemann.rightPart?
FROZEN_ANCHOR_ID: def.rightPart?.v1
FROZEN_ABI_SHA256: 9db852f2bed869bf1bbb53b2c47379ae5a52c00433d4d124946533f6b18bfaaf
DEPS: def:IsLeftmostGeodesic, def:Mnlr
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19@L1272-L1280 | the geodesic P
EDGE: def:Mnlr | source/paper.txt#lem-2.19@L1272-L1280 | classes of finite maps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: lem:2.19#factorization
KIND: step
TITLE: The conditional law (2.21) is a constant times a function of m^L times a function of m^R, hence M^L and M^R are conditionally independent given abs(P) = h
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1358-L1359
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1358-L1359
CONTRACT_ID: B.lem-2.19-factorization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h with P[abs(P) = h] > 0
SOURCE_QUANTIFIERS: for all sets A, B of values
SOURCE_CONCLUSION: the right-hand side of (2.21) factorizes as a function of m^L times a function of m^R times a constant, so P[M^L in A, M^R in B | abs(P) = h] = P[M^L in A | abs(P) = h] P[M^R in B | abs(P) = h] (Phi is a bijection so the factorization is on a product set)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.21, lem:2.19#Phi, lem:2.19#parts-defined
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.21 | source/paper.txt#lem-2.19-proof@L1358-L1359 | the factorized formula
EDGE: lem:2.19#Phi | source/paper.txt#lem-2.19-proof@L1358-L1359 | the product structure of the support
EDGE: lem:2.19#parts-defined | source/paper.txt#lem-2.19-proof@L1358-L1359 | M^L, M^R are random variables (a.s. defined)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability/independence step (carrier: law of the class). The reduction "for any h with P[abs(P)=h] > 0" (L1308) is the quantifier of the anchor.

NODE: lem:2.19.leftmost
KIND: theorem
TITLE: Lemma 2.19, leftmost case: M^L and M^R are conditionally independent given abs(P)
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1285
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1308-L1359
CONTRACT_ID: paper.lemma_2_19_leftmost
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; XDP in {LDP, SDP}; l, r >= 1; positive total weight of M_{l,r} (footnote 11, AUTO-12; replaces "M_{l,r} not empty")
SOURCE_QUANTIFIERS: for every h (P[abs(P) = h] > 0) and sets A, B
SOURCE_CONCLUSION: for the Boltzmann Omega-weighted map M with left boundary length l and right boundary length r (Definition 2.17) and P its leftmost XDP geodesic from source to sink, M^L and M^R are conditionally independent given abs(P) = XDP_M(source, sink); (AUTO-14: a.s. isSome conjunct)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_19_leftmost.lean
FROZEN_DECL: BipolarBusemann.lemma_2_19_leftmost
FROZEN_ANCHOR_ID: thm.lemma_2_19_leftmost.v1
FROZEN_ABI_SHA256: 8c40b61bf0b88e2210d54c9b03ed76868ff5efcc3471f4cf72e69d4ebbd77832
DEPS: asm:weights, def:Weights.lawMLR, def:IsLeftmostGeodesic, def:leftPart_opt, def:rightPart_opt, def:XDPKind.dist, lem:2.19#parts-defined, lem:2.19#factorization
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.19@L1272-L1272 | standing assumption
EDGE: def:Weights.lawMLR | source/paper.txt#lem-2.19@L1274-L1276 | the Boltzmann law
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19@L1275-L1277 | the leftmost XDP geodesic P
EDGE: def:leftPart_opt | source/paper.txt#lem-2.19@L1277-L1280 | M^L
EDGE: def:rightPart_opt | source/paper.txt#lem-2.19@L1277-L1280 | M^R
EDGE: def:XDPKind.dist | source/paper.txt#lem-2.19@L1281-L1282 | abs(P) = XDP distance
EDGE: lem:2.19#parts-defined | source/paper.txt#lem-2.19@L1272-L1285 | a.s. defined conjunct
EDGE: lem:2.19#factorization | source/paper.txt#lem-2.19-proof@L1358-L1359 | conditional independence from the factorization
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The footnote-11 premise (positive total weight) is the hypothesis hC of the anchor (AUTO-12). BG25 Lemma 3.15 is the template (attribution citation excluded).

NODE: lem:2.19#rightmost-mirror
KIND: step
TITLE: Reflection exchanges leftmost and rightmost XDP geodesics and Omega with Omega*; the rightmost case follows from the leftmost case for Omega*
STATEMENT_SOURCE: source/paper.txt#lem-2.19-proof@L1360-L1367
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1360-L1367
CONTRACT_ID: B.lem-2.19-rightmost-mirror
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi the reflection; M the Omega-weighted map with boundary lengths (l,r)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi(M) is an Omega*-weighted Boltzmann map with boundary lengths (r,l); P is the rightmost XDP geodesic of M iff phi(P) is the leftmost XDP geodesic of phi(M); hence the leftmost result for (phi(M), phi(P)) gives the rightmost result for (M, P)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19.leftmost, claim:2.13#dual-properties, def:Weights.dual, def:Weights.lawMLR, def:IsRightmostGeodesic, def:IsLeftmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19.leftmost | source/paper.txt#lem-2.19-proof@L1364-L1367 | leftmost case applied to phi(M), phi(P) with weights Omega*
EDGE: claim:2.13#dual-properties | source/paper.txt#lem-2.19-proof@L1360-L1363 | Omega* satisfies (1.3)-(1.5)
EDGE: def:Weights.dual | source/paper.txt#lem-2.19-proof@L1360-L1363 | the dual weights
EDGE: def:Weights.lawMLR | source/paper.txt#lem-2.19-proof@L1362-L1364 | phi(M) is Omega*-Boltzmann (Definition 2.17)
EDGE: def:IsRightmostGeodesic | source/paper.txt#lem-2.19-proof@L1364-L1366 | rightmost geodesic of M corresponds to leftmost of phi(M)
EDGE: def:IsLeftmostGeodesic | source/paper.txt#lem-2.19-proof@L1364-L1366 | leftmost geodesic of phi(M)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (finite map to its reflection). S2-P12: the rightmost case also holds directly (classes swap).

NODE: lem:2.19.rightmost
KIND: theorem
TITLE: Lemma 2.19, rightmost case: the same result with P the rightmost XDP geodesic
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1283-L1285
PROOF_SOURCE: source/paper.txt#lem-2.19-proof@L1360-L1367
CONTRACT_ID: paper.lemma_2_19_rightmost
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: asm:weights; XDP in {LDP, SDP}; l, r >= 1; positive total weight of M_{l,r}
SOURCE_QUANTIFIERS: for every h and sets A, B
SOURCE_CONCLUSION: the same conditional independence of the left and right parts of the Boltzmann map given the XDP distance holds when P is the rightmost XDP geodesic from x to y
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_2_19_rightmost.lean
FROZEN_DECL: BipolarBusemann.lemma_2_19_rightmost
FROZEN_ANCHOR_ID: thm.lemma_2_19_rightmost.v1
FROZEN_ABI_SHA256: a3e2ba5740d4c933e32affa2aacc7fa45bf0d3961d53bfc6cfe0325fe665a1c8
DEPS: asm:weights, def:Weights.lawMLR, def:IsRightmostGeodesic, lem:2.19#rightmost-mirror
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.19@L1283-L1283 | standing assumption
EDGE: def:Weights.lawMLR | source/paper.txt#lem-2.19@L1283-L1285 | the Boltzmann law
EDGE: def:IsRightmostGeodesic | source/paper.txt#lem-2.19@L1283-L1285 | the rightmost geodesic
EDGE: lem:2.19#rightmost-mirror | source/paper.txt#lem-2.19-proof@L1360-L1367 | proof by reflection
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (rightmost case; the a.s. isSome conjunct for the rightmost parts is the anchor's own, not a graph node).

NODE: ext:sto67-llt
KIND: external
TITLE: [Sto67, Corollary 1]: local limit theorem for lattice random walks
STATEMENT_SOURCE: external:Sto67#cor1
PROOF_SOURCE: -
CONTRACT_ID: B.ext-sto67-llt
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for i.i.d. non-degenerate lattice steps in dimension d, P[S(i) = x] is at least C i^{-d/2} for i along the period and x in the lattice (used with d = 2: probability at least C n^{-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owner: slice B (first citing, L3251). Re-routed by AUTO-11 to a pigeonhole + deterministic connector (route lem:A.1#route-pigeonhole).

NODE: ext:ros70
KIND: external
TITLE: [Ros70, p. 279]: Rosenthal (maximal) inequality
STATEMENT_SOURCE: external:Ros70#p279-maximal-inequality
PROOF_SOURCE: -
CONTRACT_ID: B.ext-ros70
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E max_{1<=j<=i} abs(S_1(j))^{2+eta} <= K_eta (i E abs(L)^{2+eta} + (i E[L^2])^{(2+eta)/2}) for centered i.i.d. sums (A.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owner: slice B. S2-P13(d): Rosenthal is stated for sums; the maximal version follows with Doob. Re-routed by AUTO-11 to Marcinkiewicz-Zygmund + Doob.

NODE: ext:dz10-ldp
KIND: external
TITLE: [DZ10, Corollary 6.5.10 and Theorem 6.5.12]: LDP for empirical measures of Markov chains
STATEMENT_SOURCE: external:DZ10#cor6.5.10-thm6.5.12
PROOF_SOURCE: -
CONTRACT_ID: B.ext-dz10-ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: large deviation principle for the empirical measure (of blocks / pair empirical measures) of a Markov chain with good rate function
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owner: slice B. Re-routed by AUTO-11 to a truncated-alphabet Hoeffding argument.

NODE: ext:hoeffding
KIND: external
TITLE: Hoeffding inequality (bounded independent summands)
STATEMENT_SOURCE: external:standard#hoeffding
PROOF_SOURCE: -
CONTRACT_ID: B.ext-hoeffding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[abs(average - mean) >= delta] <= 2 exp(-2 delta^2 n) for averages of n independent [0,1]-valued variables
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (AUTO-11 route for [DZ10]).

NODE: ext:marcinkiewicz-zygmund
KIND: external
TITLE: Marcinkiewicz-Zygmund inequality
STATEMENT_SOURCE: external:standard#marcinkiewicz-zygmund
PROOF_SOURCE: -
CONTRACT_ID: B.ext-marcinkiewicz-zygmund
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E abs(sum of centered independent variables)^p <= C_p E (sum of squares)^{p/2} for p >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (AUTO-11 route for [Ros70]).

NODE: ext:doob-lp-maximal
KIND: external
TITLE: Doob L^p maximal inequality
STATEMENT_SOURCE: external:standard#doob-lp
PROOF_SOURCE: -
CONTRACT_ID: B.ext-doob-lp-maximal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E max_{j<=i} abs(M_j)^p <= (p/(p-1))^p E abs(M_i)^p for martingales and p > 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (AUTO-11 route for [Ros70]); also used to pass from the Rosenthal sum inequality to its maximal version (S2-P13(d)).

NODE: ext:rw-oscillation
KIND: external
TITLE: Oscillation of a non-degenerate mean-zero real random walk
STATEMENT_SOURCE: external:standard#random-walk-oscillation
PROOF_SOURCE: -
CONTRACT_ID: B.ext-rw-oscillation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a real random walk with i.i.d. non-degenerate mean-zero steps has liminf -infinity and limsup +infinity almost surely (Chung-Fuchs / Hewitt-Savage)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID, cited by (2.10), which the paper asserts without proof (see the gap note on eq:2.10).

NODE: lem:A.1#bundles
KIND: step
TITLE: Existence of a1 > b1, b2 > a2 with positive weights; the bundles A and B
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3183-L3189
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3183-L3189
CONTRACT_ID: B.lem-A.1-bundles
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3) non-triviality and (1.4) mean zero
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there are a1 > b1 >= 1 and b2 > a2 >= 1 with omega_{a1,b1} and omega_{a2,b2} strictly positive; so S has positive probability to make a (-b1+1, a1-1)-step and a (-b2+1, a2-1)-step; bundle A (b1-1 steps (1,-1) then a (-b1+1, a1-1) step) moves the walk by (0, a1-b1) in b1 steps; bundle B ((-b2+1, a2-1) step then a2-1 steps (1,-1)) moves it by (a2-b2, 0) in a2 steps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-A.1-proof@L3183-L3185 | (1.3) and (1.4): if all positive weights had a <= b then sum (a-1)omega < sum (b-1)omega, contradicting mean zero; symmetrically for b <= a
EDGE: def:Weights.nu | source/paper.txt#lem-A.1-proof@L3185-L3189 | (1.8): the steps (-x,y) have probability c omega_{y+1,x+1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Witness choice (a1, b1, a2, b2) and bundle construction. S2-P13: existence argument verified.

NODE: eq:A.6
KIND: display
TITLE: Choice of the constants l, r, m, d (and N), (A.6)
STATEMENT_SOURCE: source/paper.txt#eq-A.6@L3190-L3196
PROOF_SOURCE: source/paper.txt#eq-A.6@L3190-L3196
CONTRACT_ID: B.eq-A.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a1 > b1, b2 > a2 as in the bundles
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: N = 2 max{a1,b1,a2,b2}; l = r = m + 1 = 4N(a1-b1)(b2-a2) + 1; d = 2N b1 (b2-a2) + 2N (a1-b1)(b2-a2) + 2N a2 (a1-b1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.6@L3190-L3196 | a1, b1, a2, b2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice. S2-P13: formulas verified for seven quadruples; m >= 16 so m >= 8 holds.

NODE: lem:A.1#cone-containment
KIND: step
TITLE: The prescribed paths never leave Z^2_{>=1}
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3209-L3220
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3209-L3220
CONTRACT_ID: B.lem-A.1-cone-containment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a1 > b1, b2 > a2, N = 2 max{a1,b1,a2,b2}; bundle A started at (x,y) has first coordinate >= x and second >= y-b1+1; bundle B has first coordinate >= x-b2+1 and second >= y
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: starting from (1, r) and following the steps (1)-(3) (resp. 1, 2, 4, 5) of the construction, the walk stays in Z^2_{>=1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#lem-A.1-proof@L3209-L3220 | N, m, d
EDGE: lem:A.1#bundles | source/paper.txt#lem-A.1-proof@L3209-L3216 | bundle coordinate lower bounds
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Explicit coordinate check ("one can check that"); stated in the paper, not computed.

NODE: lem:A.1#path-A4
KIND: step
TITLE: A path of exactly n = m + kd steps from (1,r) to (l,1) inside Z^2_{>=1}, for every k >= 0
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3197-L3220
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3197-L3220
CONTRACT_ID: B.lem-A.1-path-A4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r, m, d as in (A.6); k >= 0
SOURCE_QUANTIFIERS: for every k >= 0
SOURCE_CONCLUSION: the walk has positive probability to go from (1, r) = (1, m+1) to (l, 1) = (m+1, 1) in n = m + kd steps without leaving the cone: (1) m/2 consecutive (1,-1) steps landing at (m/2+1, m/2+1); (2) k times a d-step loop with zero total displacement (2N(b2-a2) bundles A, 2N(a1-b1)(b2-a2) steps (1,-1), 2N(a1-b1) bundles B); (3) m/2 consecutive (1,-1) steps; total m/2 + kd + m/2 = m + kd steps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, lem:A.1#bundles, lem:A.1#cone-containment, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#lem-A.1-proof@L3197-L3208 | constants
EDGE: lem:A.1#bundles | source/paper.txt#lem-A.1-proof@L3197-L3208 | bundles and (1,-1) steps
EDGE: lem:A.1#cone-containment | source/paper.txt#lem-A.1-proof@L3209-L3220 | the path stays in the cone
EDGE: def:Weights.nu | source/paper.txt#lem-A.1-proof@L3197-L3200 | every step used has positive probability under nu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction step.

NODE: eq:A.4
KIND: display
TITLE: (l,1) lies in D_n((1,r)) for all n = m + kd, (A.4)
STATEMENT_SOURCE: source/paper.txt#eq-A.4@L3170-L3175
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3197-L3220
CONTRACT_ID: B.eq-A.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r, m, d from (A.6)
SOURCE_QUANTIFIERS: n = m + kd, k >= 0
SOURCE_CONCLUSION: (l,1) in D_n((1,r)) for all n = m + kd, k >= 0 (as proved: with the cone constraint tau_(1,r) > n, S2-P13(a))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#path-A4, eq:A.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#path-A4 | source/paper.txt#lem-A.1-proof@L3197-L3220 | the explicit path of positive probability
EDGE: eq:A.3 | source/paper.txt#eq-A.4@L3170-L3175 | D_n(x)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (A.4); S2-P13(a): the cone constraint missing from (A.3) is carried by the proof.

NODE: eq:A.7
KIND: display
TITLE: Step count of part 2, (A.7)
STATEMENT_SOURCE: source/paper.txt#eq-A.7@L3226-L3232
PROOF_SOURCE: source/paper.txt#eq-A.7@L3226-L3232
CONTRACT_ID: B.eq-A.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = m + kd, k >= [n^alpha]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: part 2 takes [n^alpha](2N b1 (b2-a2) + N (a1-b1)(b2-a2)) steps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#eq-A.7@L3226-L3232 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.7@L3226-L3232 | steps per bundle
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node; bookkeeping, verified (S2-P13).

NODE: eq:A.8
KIND: display
TITLE: Landing point z of part 2, (A.8)
STATEMENT_SOURCE: source/paper.txt#eq-A.8@L3233-L3237
PROOF_SOURCE: source/paper.txt#eq-A.8@L3233-L3237
CONTRACT_ID: B.eq-A.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = m + kd
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: z = (m/2 + 1 + [n^alpha] m/4, m/2 + 1 + [n^alpha] m/4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#eq-A.8@L3233-L3237 | m
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.8@L3233-L3237 | displacement of bundles A and (1,-1) steps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: eq:A.9
KIND: display
TITLE: Step count of part 4, (A.9)
STATEMENT_SOURCE: source/paper.txt#eq-A.9@L3238-L3246
PROOF_SOURCE: source/paper.txt#eq-A.9@L3238-L3246
CONTRACT_ID: B.eq-A.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = m + kd
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: part 4 takes [n^alpha](N (a1-b1)(b2-a2) + 2N a2 (a1-b1)) steps, after which the walk lands at (m/2+1, m/2+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#eq-A.9@L3238-L3246 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.9@L3238-L3246 | steps per bundle
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: lem:A.1#path-A5
KIND: step
TITLE: The five-part path of length n = m + kd with [n^alpha] unit loops cheaply and k - [n^alpha] loops at the landing point z
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3249
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3249
CONTRACT_ID: B.lem-A.1-path-A5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = m + kd; n large enough that k >= [n^alpha]
SOURCE_QUANTIFIERS: n = m + kd, k >= [n^alpha]
SOURCE_CONCLUSION: the walk goes from (1,r) to (l,1) in n steps: 1 m/2 steps (1,-1) to (m/2+1, m/2+1); 2 bundles A and (1,-1) steps (A.7) to z of (A.8); 3 a path of (k - [n^alpha])d = n - m - [n^alpha]d steps returning to z (positive probability, repeating (2) of the construction k - [n^alpha] times); 4 (1,-1) steps and bundles B (A.9) back to (m/2+1, m/2+1); 5 m/2 steps (1,-1) to (l,1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, eq:A.7, eq:A.8, eq:A.9, lem:A.1#cone-containment, lem:A.1#path-A4
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#lem-A.1-proof@L3221-L3249 | constants
EDGE: eq:A.7 | source/paper.txt#lem-A.1-proof@L3227-L3232 | part 2 steps
EDGE: eq:A.8 | source/paper.txt#lem-A.1-proof@L3233-L3237 | landing point
EDGE: eq:A.9 | source/paper.txt#lem-A.1-proof@L3238-L3246 | part 4 steps
EDGE: lem:A.1#cone-containment | source/paper.txt#lem-A.1-proof@L3247-L3249 | steps 1,2,4,5 stay in the cone
EDGE: lem:A.1#path-A4 | source/paper.txt#lem-A.1-proof@L3240-L3243 | part 3 repeats the zero-displacement loop of the A4 construction
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction step; "as long as n is sufficiently large (depending on m and d) so that k >= [n^alpha]". S2-P13(b): k >= [n^alpha] holds only for astronomically large k when alpha is near 1; constants must not be explicit in n.

NODE: lem:A.1#cheap-parts
KIND: step
TITLE: Steps 1, 2, 4, 5 complete with probability at least C1 exp(-C2 [n^alpha])
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3250-L3250
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3250-L3250
CONTRACT_ID: B.lem-A.1-cheap-parts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the path of lem:A.1#path-A5
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: the probability that the walk completes steps 1, 2, 4, 5 is at least C1 exp(-C2 [n^alpha]) for some C1, C2 > 0 (each step has positive probability and the number of steps is linear in [n^alpha])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#path-A5, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#path-A5 | source/paper.txt#lem-A.1-proof@L3250-L3250 | the steps
EDGE: def:Weights.nu | source/paper.txt#lem-A.1-proof@L3250-L3250 | minimal probability of each of the used steps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary estimate (product of positive step probabilities; the exponent is linear in the number of steps).

NODE: lem:A.1#sublattice-period
KIND: step
TITLE: Lattice and period bookkeeping for the local limit theorem
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-sublattice-period
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu non-degenerate; the walk returns to 0 in d steps by the loop (2)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[S(i) = 0] >= C/i holds only along i in the multiples of the period of the walk (gcd of return times to 0; d is a multiple) and for the sublattice generated by the support; the step count of part 3 is n - m - [n^alpha]d, a multiple of d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#path-A4, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#path-A4 | source/paper.txt#lem-A.1-proof@L3251-L3254 | the loop (2) shows d is a multiple of the period
EDGE: asm:weights | source/paper.txt#lem-A.1-proof@L3251-L3254 | non-degeneracy: the support contains (1,-1) and a point off the line x+y=0 by (1.3); (1.4) forces 0 in the interior of the convex hull
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P13(c): the paper never mentions period or sublattice when applying [Sto67, Corollary 1].

NODE: lem:A.1#pigeonhole-mass
KIND: step
TITLE: Some x with abs(x) <= K sqrt(i) has P[S(i) = x] >= c/i
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-pigeonhole-mass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: second moments finite (1.9); i >= 1
SOURCE_QUANTIFIERS: K large
SOURCE_CONCLUSION: by Chebyshev P[abs(S(i)) <= K sqrt(i)] >= 1/2, so some lattice point x in that ball has P[S(i) = x] >= c/i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#lem-A.1-proof@L3251-L3254 | second moment finite
EDGE: def:Weights.nu | source/paper.txt#lem-A.1-proof@L3251-L3254 | covariance of nu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: AUTO-11 / S2-P13(e) (replaces the local limit theorem).

NODE: lem:A.1#connector-path
KIND: step
TITLE: A deterministic path of length O(abs(x)) from z + x to z with probability at least exp(-C abs(x))
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-connector-path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z^2 with abs(x) <= K sqrt(n); z at distance at least [n^alpha] m/4 from the boundary
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the semigroup generated by the support of nu is a group (0 is interior to the convex hull), so there is a deterministic path from z + x back to z of length O(sqrt(n)) with probability at least exp(-C sqrt(n)) >= exp(-C n^alpha) for alpha >= 1/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, lem:A.1#bundles
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-A.1-proof@L3251-L3254 | (1.3), (1.4): 0 in the interior of the convex hull of the support
EDGE: lem:A.1#bundles | source/paper.txt#lem-A.1-proof@L3251-L3254 | explicit steps in the support
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: AUTO-11 / S2-P13(e).

NODE: lem:A.1#loop-padding
KIND: step
TITLE: Pad the length mismatch with loops (2) after fixing the residues mod the period
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-loop-padding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: part-3 step count n - m - [n^alpha]d
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the length difference between the pigeonhole path plus connector and the required n - m - [n^alpha]d steps is padded with loops of the form (2) of d steps each, after matching residues modulo the period
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#path-A4, lem:A.1#sublattice-period
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#path-A4 | source/paper.txt#lem-A.1-proof@L3251-L3254 | the loop (2) of d steps
EDGE: lem:A.1#sublattice-period | source/paper.txt#lem-A.1-proof@L3251-L3254 | residues modulo the period
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source passage: AUTO-11 / S2-P13(e).

NODE: lem:A.1#route-sto67
KIND: route
TITLE: Part 3 lower bound via [Sto67, Corollary 1] (paper route)
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-route-sto67
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:sto67-llt, lem:A.1#sublattice-period, def:Weights.nu
ROUTES: -
ROUTE_FOR: lem:A.1#part3-lower
EDGE: ext:sto67-llt | source/paper.txt#lem-A.1-proof@L3251-L3254 | applied with mu = nu, dimension 2, x = (0,0): probability at least C n^{-1}
EDGE: lem:A.1#sublattice-period | source/paper.txt#lem-A.1-proof@L3251-L3254 | the period / lattice restriction of the LLT
EDGE: def:Weights.nu | source/paper.txt#lem-A.1-proof@L3251-L3253 | mu = nu non-degenerate by (1.3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node. Paper route.

NODE: lem:A.1#route-pigeonhole
KIND: route
TITLE: Part 3 lower bound by pigeonhole plus deterministic connector (AUTO-11 re-route)
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-route-pigeonhole
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#pigeonhole-mass, lem:A.1#connector-path, lem:A.1#loop-padding
ROUTES: -
ROUTE_FOR: lem:A.1#part3-lower
EDGE: lem:A.1#pigeonhole-mass | source/paper.txt#lem-A.1-proof@L3251-L3254 | P[S(i) = x] >= c/i for some x
EDGE: lem:A.1#connector-path | source/paper.txt#lem-A.1-proof@L3251-L3254 | return to z at cost exp(-C n^alpha)
EDGE: lem:A.1#loop-padding | source/paper.txt#lem-A.1-proof@L3251-L3254 | length matching
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node; the pigeonhole bound is combined with the connector below the c/n scale (exp(-C sqrt n) times c/n is still exp(-C n^alpha) order).

NODE: lem:A.1#part3-lower
KIND: step
TITLE: Step 3 (the return to z in n - m - [n^alpha]d steps) has probability at least C n^{-1}
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3251-L3254
CONTRACT_ID: B.lem-A.1-part3-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z the landing point; i = n - m - [n^alpha]d steps
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: the walk completes step 3, i.e. goes from z to z in i steps (ignoring the cone constraint), with probability at least C n^{-2/2} = C n^{-1} for some C > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:A.1#route-sto67, lem:A.1#route-pigeonhole
ROUTE_FOR: -
EDGE: lem:A.1#route-sto67 | source/paper.txt#lem-A.1-proof@L3251-L3254 | paper: [Sto67, Corollary 1] local limit theorem
EDGE: lem:A.1#route-pigeonhole | source/paper.txt#lem-A.1-proof@L3251-L3254 | AUTO-11: pigeonhole + connector
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probabilistic lower bound; both routes cite S2-P13(c),(e). Note the pigeonhole route needs only exp(-C n^alpha)-order loss; the total (A.5) is exp(-c2 n^alpha), so a c/n factor can be absorbed into c2.

NODE: eq:A.10
KIND: display
TITLE: Rosenthal maximal inequality, (A.10)
STATEMENT_SOURCE: source/paper.txt#eq-A.10@L3257-L3262
PROOF_SOURCE: source/paper.txt#eq-A.10@L3257-L3262
CONTRACT_ID: B.eq-A.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_1(j) centered i.i.d. sums of L with E abs(L)^{2+eta} < infinity
SOURCE_QUANTIFIERS: i >= 1
SOURCE_CONCLUSION: E max_{1<=j<=i} abs(S_1(j))^{2+eta} <= K_eta (i E[abs(L)^{2+eta}] + (i E[L^2])^{(2+eta)/2})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: eq:A.10#route-ros70, eq:A.10#route-mz-doob
ROUTE_FOR: -
EDGE: eq:A.10#route-ros70 | source/paper.txt#eq-A.10@L3257-L3260 | paper: Rosenthal inequality [Ros70, p. 279]
EDGE: eq:A.10#route-mz-doob | source/paper.txt#eq-A.10@L3257-L3260 | AUTO-11: Marcinkiewicz-Zygmund + Doob
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P13(d): the printed "Rosenthal maximal inequality" is Rosenthal for sums plus Doob; the term i E abs(L)^{2+eta} is always dominated, so only the second exponent of (A.12) binds.

NODE: eq:A.10#route-ros70
KIND: route
TITLE: (A.10) from Rosenthal [Ros70]
STATEMENT_SOURCE: source/paper.txt#eq-A.10@L3257-L3260
PROOF_SOURCE: source/paper.txt#eq-A.10@L3257-L3260
CONTRACT_ID: B.eq-A.10-route-ros70
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ros70
ROUTES: -
ROUTE_FOR: eq:A.10
EDGE: ext:ros70 | source/paper.txt#eq-A.10@L3257-L3260 | Rosenthal inequality
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node.

NODE: eq:A.10#route-mz-doob
KIND: route
TITLE: (A.10) (in the weaker form E max <= C i^{(2+eta)/2}) from Marcinkiewicz-Zygmund and Doob
STATEMENT_SOURCE: source/paper.txt#eq-A.10@L3257-L3260
PROOF_SOURCE: source/paper.txt#eq-A.10@L3257-L3260
CONTRACT_ID: B.eq-A.10-route-mz-doob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:marcinkiewicz-zygmund, ext:doob-lp-maximal
ROUTES: -
ROUTE_FOR: eq:A.10
EDGE: ext:marcinkiewicz-zygmund | source/paper.txt#eq-A.10@L3257-L3260 | moment bound for the sum
EDGE: ext:doob-lp-maximal | source/paper.txt#eq-A.10@L3257-L3260 | maximal version
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node (AUTO-11). Gives E max abs(S_1(j))^{2+eta} <= C i^{(2+eta)/2} E abs(L)^{2+eta}, the same exponent (2+eta)(1/2 - alpha) in (A.11).

NODE: eq:A.11
KIND: display
TITLE: Maximal tail bound P[max abs(S_1(j)) >= 2[i^alpha]] <= ..., (A.11)
STATEMENT_SOURCE: source/paper.txt#eq-A.11@L3265-L3271
PROOF_SOURCE: source/paper.txt#eq-A.11@L3265-L3271
CONTRACT_ID: B.eq-A.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i >= 1; alpha in (0,1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[max_{1<=j<=i} abs(S_1(j)) >= 2[i^alpha]] <= K_eta (i^{1-alpha(2+eta)} E abs(L)^{2+eta} + i^{(2+eta)(1/2-alpha)} (E L^2)^{(2+eta)/2})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.10
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.10 | source/paper.txt#eq-A.11@L3265-L3271 | Markov inequality applied to (A.10), with 2[i^alpha] >= i^alpha for i >= 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Markov step; elementary below the threshold apart from the inequality 2[x] >= x.

NODE: eq:A.12
KIND: display
TITLE: Exponent inequalities, (A.12)
STATEMENT_SOURCE: source/paper.txt#eq-A.12@L3272-L3277
PROOF_SOURCE: source/paper.txt#eq-A.12@L3272-L3277
CONTRACT_ID: B.eq-A.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1/2 + 1/(2+eta), 1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: 1 - alpha(2+eta) < -1 and (2+eta)(1/2 - alpha) < -1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-A.12@L3272-L3277 | eta > 0 of (1.5): the interval for alpha is non-empty
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary calculus (S2-P13: both hold exactly for alpha > 1/2 + 1/(2+eta); the first is implied by the second).

NODE: eq:A.13
KIND: display
TITLE: P[max abs(S_1(j)) >= 2[i^alpha]] = o(1/i), (A.13)
STATEMENT_SOURCE: source/paper.txt#eq-A.13@L3278-L3282
PROOF_SOURCE: source/paper.txt#eq-A.13@L3278-L3282
CONTRACT_ID: B.eq-A.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1/2 + 1/(2+eta), 1)
SOURCE_QUANTIFIERS: as i -> infinity
SOURCE_CONCLUSION: P[max_{1<=j<=i} abs(S_1(j)) >= 2[i^alpha]] = o(i^{-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.11, eq:A.12, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.11 | source/paper.txt#eq-A.13@L3278-L3282 | the bound
EDGE: eq:A.12 | source/paper.txt#eq-A.13@L3278-L3282 | exponents < -1
EDGE: eq:1.9 | source/paper.txt#eq-A.13@L3278-L3282 | moment assumption (1.9): finite (2+eta) moment and finite variance
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: eq:A.14
KIND: display
TITLE: P[max abs(S_2(j)) >= 2[i^alpha]] = o(1/i), (A.14)
STATEMENT_SOURCE: source/paper.txt#eq-A.14@L3283-L3287
PROOF_SOURCE: source/paper.txt#eq-A.14@L3283-L3287
CONTRACT_ID: B.eq-A.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha as in (A.13)
SOURCE_QUANTIFIERS: as i -> infinity
SOURCE_CONCLUSION: the same bound with S_1, L replaced by S_2, R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.13, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.13 | source/paper.txt#eq-A.14@L3283-L3287 | same argument for the second coordinate
EDGE: eq:1.9 | source/paper.txt#eq-A.14@L3283-L3287 | (1.9) for R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: lem:A.1#exit-only-in-3
KIND: step
TITLE: If steps 1-5 complete, the walk can exit Z^2_{>=1} only during step 3
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3254-L3256
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3254-L3256
CONTRACT_ID: B.lem-A.1-exit-only-in-3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a1 > b1, b2 > a2, N = 2 max{...}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: if the walk completes steps 1-5 as prescribed, it can only exit Z^2_{>=1} during step 3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#cone-containment, lem:A.1#path-A5
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#cone-containment | source/paper.txt#lem-A.1-proof@L3254-L3256 | steps 1,2,4,5 never exit
EDGE: lem:A.1#path-A5 | source/paper.txt#lem-A.1-proof@L3254-L3256 | the structure of the five parts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split by parts of the path.

NODE: lem:A.1#distance-to-boundary
KIND: step
TITLE: The landing point z is at distance at least [n^alpha] m/4 >= 2[n^alpha] from the boundary of Z^2_{>=1}
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3288-L3291
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3288-L3291
CONTRACT_ID: B.lem-A.1-distance-to-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2 so m >= 8
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m >= 8 by (A.6), so the landing point z of (A.8) is at distance at least [n^alpha] m/4 >= 2[n^alpha] from the boundary of Z^2_{>=1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.6, eq:A.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.6 | source/paper.txt#lem-A.1-proof@L3288-L3290 | m >= 8
EDGE: eq:A.8 | source/paper.txt#lem-A.1-proof@L3288-L3291 | coordinates of z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P13: m >= 16, so m >= 8 is true.

NODE: lem:A.1#exit-prob
KIND: step
TITLE: The probability of exiting Z^2_{>=1} during step 3 is o(n^{-1})
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3254-L3256
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3288-L3291
CONTRACT_ID: B.lem-A.1-exit-prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: part 3 has i = n - m - [n^alpha]d steps started at z
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: applying (A.13) and (A.14) to the part of the walk in step 3 (displacement of both coordinates smaller than 2[i^alpha] <= 2[n^alpha]) gives that the walk stays in Z^2_{>=1} during step 3 except on an event of probability o(n^{-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.13, eq:A.14, lem:A.1#distance-to-boundary, lem:A.1#exit-only-in-3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.13 | source/paper.txt#lem-A.1-proof@L3288-L3291 | first coordinate
EDGE: eq:A.14 | source/paper.txt#lem-A.1-proof@L3288-L3291 | second coordinate
EDGE: lem:A.1#distance-to-boundary | source/paper.txt#lem-A.1-proof@L3288-L3291 | z is far from the boundary
EDGE: lem:A.1#exit-only-in-3 | source/paper.txt#lem-A.1-proof@L3254-L3256 | exit only possible in step 3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound over the two coordinates.

NODE: lem:A.1#A5-assembly
KIND: step
TITLE: Combine the five parts: P[(1,r)+S(n) = (l,1), tau > n] >= c1 exp(-c2 n^alpha) for large n = m + kd
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
CONTRACT_ID: B.lem-A.1-A5-assembly
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= [n^alpha]; alpha in (1/2 + 1/(2+eta), 1)
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: the probability is at least P[steps 1,2,4,5] times (C n^{-1} - o(n^{-1})) >= C1 exp(-C2 [n^alpha]) C' n^{-1} >= c1 exp(-c2 n^alpha) (independence of the increments over disjoint time blocks)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#cheap-parts, lem:A.1#part3-lower, lem:A.1#exit-prob, lem:A.1#exit-only-in-3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#cheap-parts | source/paper.txt#lem-A.1-proof@L3250-L3250 | probability of parts 1,2,4,5
EDGE: lem:A.1#part3-lower | source/paper.txt#lem-A.1-proof@L3251-L3254 | lower bound for part 3
EDGE: lem:A.1#exit-prob | source/paper.txt#lem-A.1-proof@L3254-L3256 | exit during part 3 has probability o(1/n)
EDGE: lem:A.1#exit-only-in-3 | source/paper.txt#lem-A.1-proof@L3254-L3256 | exit only in part 3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly of the product estimate over time blocks (increments independent).

NODE: lem:A.1#small-n
KIND: step
TITLE: The finitely many small n are absorbed into c1 using (A.4)
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3224
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3224
CONTRACT_ID: B.lem-A.1-small-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = m + kd with k < [n^alpha] or n small
SOURCE_QUANTIFIERS: finitely many n
SOURCE_CONCLUSION: for the finitely many n = m + kd below the threshold, the probability is positive by (A.4), so c1, c2 can be chosen to make the bound hold for all n = m + kd, k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.4, lem:A.1#A5-assembly
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.4 | source/paper.txt#lem-A.1-proof@L3221-L3224 | positive probability for every n = m + kd
EDGE: lem:A.1#A5-assembly | source/paper.txt#lem-A.1-proof@L3221-L3224 | the bound for large n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Quantifier closure (constants c1, c2 not explicit in n, S2-P13(b)).

NODE: eq:A.5
KIND: display
TITLE: P[(1,r)+S(n) = (l,1), tau_(1,r) > n] >= c1 exp(-c2 n^alpha), (A.5)
STATEMENT_SOURCE: source/paper.txt#eq-A.5@L3176-L3182
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
CONTRACT_ID: B.eq-A.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, r, m, d from (A.6); alpha in (1/2 + 1/(2+eta), 1)
SOURCE_QUANTIFIERS: n = m + kd, k >= 0
SOURCE_CONCLUSION: P[(1,r) + S(n) = (l,1), tau_(1,r) > n] >= c1 exp(-c2 n^alpha) for all n = m + kd, k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#A5-assembly, lem:A.1#small-n, eq:A.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#A5-assembly | source/paper.txt#lem-A.1-proof@L3221-L3291 | large n
EDGE: lem:A.1#small-n | source/paper.txt#lem-A.1-proof@L3221-L3224 | small n
EDGE: eq:A.2 | source/paper.txt#eq-A.5@L3176-L3182 | tau_(1,r)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (A.5).

NODE: lem:A.1
KIND: lemma
TITLE: Lemma A.1: constants l, r, m, d and the sub-exponential lower bound
STATEMENT_SOURCE: source/paper.txt#lem-A.1@L3170-L3182
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3183-L3291
CONTRACT_ID: B.lem-A.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.5); nu the distribution (1.8) satisfying (1.9); eta > 0 of (1.5); alpha in (1/2 + 1/(2+eta), 1)
SOURCE_QUANTIFIERS: there exist l, r, m, d in Z>=1 (depending on Omega); then for alpha in the range there exist c1, c2 > 0 (depending on Omega) such that for these l, r, m, d
SOURCE_CONCLUSION: (l,1) in D_n((1,r)) for all n = m + kd, k >= 0 (A.4), and P[(1,r)+S(n) = (l,1), tau_(1,r) > n] >= c1 exp(-c2 n^alpha) for all n = m + kd, k >= 0 (A.5)
CONSTANT_SCOPE: l, r, m, d depend only on Omega; alpha is chosen from the interval, c1, c2 depend on Omega (and alpha)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.9, def:Weights.nu, eq:A.6, eq:A.4, eq:A.5
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-A.1@L3170-L3172 | assumptions (1.3)-(1.5)
EDGE: eq:1.9 | source/paper.txt#lem-A.1@L3170-L3172 | (1.9) satisfied by nu
EDGE: def:Weights.nu | source/paper.txt#lem-A.1@L3170-L3172 | distribution (1.8)
EDGE: eq:A.6 | source/paper.txt#lem-A.1@L3170-L3172 | the constants
EDGE: eq:A.4 | source/paper.txt#lem-A.1@L3173-L3174 | (A.4)
EDGE: eq:A.5 | source/paper.txt#lem-A.1@L3176-L3182 | (A.5)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lemma node (not a frozen anchor; consumed by prop:2.11.exists). Remark A.2 (alternative approach via [DW15, Theorem 6]) is excluded (R2).

NODE: ext:bd94-conditioned
KIND: external
TITLE: Conditioning a random walk to stay non-negative is an h-transform ([BD94, Theorem 1], Section 2)
STATEMENT_SOURCE: external:BD94#thm1
PROOF_SOURCE: external:BD94#proof
CONTRACT_ID: ext.bd94-conditioned
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1d random walk with zero mean and finite variance
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a one-dimensional random walk that oscillates (here mean zero, finite variance), conditioning to stay non-negative in the limit sense exists and equals the h-transform with the renewal function U of the strict ladder heights; U is harmonic for the walk killed on entering the negative half-line
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at paper.txt:L1399, L1422 and footnote 12 (L1463-1470). Used here only for harmonicity of U (S3-P1), not for the limit-conditioning equivalence (S3-P2).

NODE: ext:fel71-wiener-hopf
KIND: external
TITLE: E[H_1] < infinity for mean-zero finite-variance walks ([Fel71, p. 612, XVIII.5 Theorem 1])
STATEMENT_SOURCE: external:Fel71#XVIII.5-thm1
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-wiener-hopf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zero-mean finite-variance walk
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a random walk with zero mean and finite variance the first strict descending ladder height H_1 has finite expectation
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:fel71-renewal
KIND: external
TITLE: Blackwell renewal theorem ([Fel71, p. 360, XI.1])
STATEMENT_SOURCE: external:Fel71#XI.1
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-renewal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: renewal sequence with finite mean; t a multiple of the span
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a renewal process with finite mean mu and span lambda, U(x) - U(x - t) tends to t/mu for every multiple t of the span
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:cc08-lemma4.1
KIND: external
TITLE: [CC08, Lemma 4.1] (= Lemma 3.10): killed-at-negative h-transform lower-bound identity
STATEMENT_SOURCE: external:CC08#lem4.1
PROOF_SOURCE: external:CC08#proof
CONTRACT_ID: ext.cc08-lemma4.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U as in (3.2); (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for (x,y) in Z>=0 x Z and integer s in [0,x], P-hat_(x,y)[L-hat(j) >= x - s for all j >= 0] = U(s)/U(x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:dw20-thm2
KIND: external
TITLE: Invariance principle for random walks conditioned to stay in a cone ([DW20, Theorem 2])
STATEMENT_SOURCE: external:DW20#thm2
PROOF_SOURCE: external:DW20#proof
CONTRACT_ID: ext.dw20-thm2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: assumptions in [DW20, below (2)] on the cone and the moments; x in K+
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a random walk in a cone K with i.i.d. zero-mean identity-covariance steps with finite alpha-moments (alpha > p where p is the cone exponent, plus alpha>2 if p<2) started at x in K+, the rescaled walk under the h-transform P^(V)_x converges in law, uniformly on compacts, to Brownian motion conditioned to stay in the closed cone (law given by [DW20, (3)])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:dw15
KIND: external
TITLE: Cone exponent and harmonic function facts of [DW15] used in Appendix B
STATEMENT_SOURCE: external:DW15#sec1-cone-exponent
PROOF_SOURCE: external:DW15#proof
CONTRACT_ID: ext.dw15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: [DW15, (1)]: p characterized by P[tau^bm_z > t] ~ c t^{-p/2}; [DW15, above Thm 1]: definition of K+ (via D_{R,gamma}); [DW15, above Thm 3, (5)]: the law P^(V)_x and the harmonic function V; [DW15, Section 2.4]: V for a half-plane cone given through the exit-time expectation
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at paper.txt:L3366, L3376, L3382-3383, L3387, L3396, L3411. Content collapsed into one external node (definitions and the half-plane formula).

NODE: ext:wald
KIND: external
TITLE: Wald's identity
STATEMENT_SOURCE: external:standard#wald
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.wald
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eta a stopping time with finite mean; E|X_1| < infinity
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a stopping time eta with E[eta] < infinity and i.i.d. integrable increments, E[S_eta] = E[eta] E[X_1]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:bessel3
KIND: external
TITLE: 3d Bessel process; BM conditioned to stay positive ([RY99, p. 252])
STATEMENT_SOURCE: external:standard#bessel3
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.bessel3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: one-dimensional Brownian motion conditioned to stay positive is the 3d Bessel process; the planar Brownian motion conditioned to stay in a half-plane is (A,B) with A a 3d Bessel process and B an independent standard Brownian motion
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:reflection-principle
KIND: external
TITLE: Reflection principle for Brownian motion ([MP10, Theorem 2.35])
STATEMENT_SOURCE: external:standard#reflection
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.reflection-principle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the exit time of a standard 1d Brownian motion from (0,infinity), started at x > 0, has density giving P[tau > t] ~ c t^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:strong-markov-walk
KIND: external
TITLE: Strong Markov property of the i.i.d. walk at stopping times
STATEMENT_SOURCE: external:standard#strong-markov
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.strong-markov-walk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau a stopping time
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a stopping time tau of the filtration of the i.i.d. walk, the post-tau increments are independent of the past up to tau and have the original law (on tau<infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:hewitt-savage
KIND: external
TITLE: Hewitt-Savage 0-1 law
STATEMENT_SOURCE: external:standard#hewitt-savage
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.hewitt-savage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i.i.d. sequence
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: any event measurable with respect to an i.i.d. sequence and invariant under finite permutations of the sequence has probability 0 or 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:backward-martingale
KIND: external
TITLE: Backward (reverse) martingale convergence theorem
STATEMENT_SOURCE: external:standard#backward-martingale
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.backward-martingale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X integrable; F_k decreasing
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for an integrable X and a decreasing sequence of sigma-algebras F_k, E[X|F_k] converges a.s. (and in L^1) to E[X | intersection of the F_k]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: NEW external ID (not in spec table): cited in BG25 Proof of Prop 4.7 (bg25-v2.txt:L2587), used via paper.txt:L1865.

NODE: def:ladderH
KIND: definition
TITLE: Strict descending ladder process (H_k, T_k) of L, (3.1)
STATEMENT_SOURCE: source/paper.txt#eq-3.1@L1401-L1407
PROOF_SOURCE: -
CONTRACT_ID: paper.ladderH
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L|[0,infinity) walk with i.i.d. steps of zero mean and finite variance (1.9)
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: T_0 = 0, H_k = -L(T_k), T_{k+1} = min{j > T_k : L(j) < -H_k}, for all k >= 0 (H_k = none when T_k = infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/ladderH.lean
FROZEN_DECL: BipolarBusemann.ladderH
FROZEN_ANCHOR_ID: def.ladderH.v1
FROZEN_ABI_SHA256: e1a0fb805d6f0e8aaf2cb6d8c99fe50b44b1509e7490709dc976daf90470822b
DEPS: def:Weights.lawN, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawN | source/paper.txt#eq-3.1@L1401-L1407 | L is the first coordinate of the one-sided walk Z restricted to [0,infinity)
EDGE: def:Step | source/paper.txt#eq-3.1@L1401-L1407 | steps of L are first coordinates of steps in I
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (value in Option Z since T_k may be infinite). Sign convention differs from [BD94] (paper L1396-1400).

NODE: eq:3.1#Tk-finite
KIND: step
TITLE: The ladder epochs T_k are almost surely finite
STATEMENT_SOURCE: source/paper.txt#eq-3.1@L1393-L1398
PROOF_SOURCE: source/paper.txt#eq-3.1@L1393-L1398
CONTRACT_ID: C.eq.3.1.Tk-finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L|[0,infinity) has i.i.d. steps of zero mean and finite variance (1.9)
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: almost surely T_k < infinity for every k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, ext:rw-oscillation, ext:strong-markov-walk, def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#eq-3.1@L1393-L1395 | zero mean and finite variance of the steps of L
EDGE: ext:rw-oscillation | source/paper.txt#eq-3.1@L1393-L1395 | a non-degenerate mean-zero walk goes below every level, so each T_{k+1} < infinity
EDGE: ext:strong-markov-walk | source/paper.txt#eq-3.1@L1393-L1395 | iteration over k (T_{k+1} - T_k is the first strict descent of the post-T_k walk)
EDGE: def:ladderH | source/paper.txt#eq-3.1@L1393-L1395 | T_k is the k-th ladder epoch
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted in a parenthesis with its reason (zero mean, finite variance); verified in S3 (design F2, F3), not an S3 gap. Needed for H_k, U well-defined and by def:3.1#L-to-infinity.

NODE: def:Weights.U
KIND: definition
TITLE: Renewal function U of the ladder heights, (3.2)
STATEMENT_SOURCE: source/paper.txt#eq-3.2@L1413-L1418
PROOF_SOURCE: -
CONTRACT_ID: paper.Weights.U
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P_0 = law of L|[0,infinity) started from 0 (def:Weights.lawN)
SOURCE_QUANTIFIERS: x in R>=0
SOURCE_CONCLUSION: U(x) = sum_{k >= 0} P_0[H_k <= x]; in particular U(0) = 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/Weights_U.lean
FROZEN_DECL: BipolarBusemann.Weights.U
FROZEN_ANCHOR_ID: def.Weights.U.v1
FROZEN_ABI_SHA256: 75d608ad466082fc7a2f8243588e7490f68abaa2453ff49ae43a632ed7b74754
DEPS: def:ladderH, def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: def:ladderH | source/paper.txt#eq-3.2@L1413-L1418 | H_k of (3.1)
EDGE: def:Weights.lawN | source/paper.txt#eq-3.2@L1413-L1418 | P_0 is the law of L restricted to [0,infinity)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (value in R>=0 infinity; "H_k <= x" includes T_k < infinity). U(x) = U(floor x) (S3-P1).

NODE: eq:3.2#U-basic
KIND: step
TITLE: Elementary bounds U(0) = 1 and 1 <= U(x) <= floor(x) + 1; U nondecreasing
STATEMENT_SOURCE: source/paper.txt#eq-3.2@L1416-L1416
PROOF_SOURCE: source/paper.txt#eq-3.2@L1416-L1416
CONTRACT_ID: C.eq.3.2.U-basic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U as in (3.2); strict integer-valued ladder heights
SOURCE_QUANTIFIERS: x in R>=0
SOURCE_CONCLUSION: U(0) = 1, 1 <= U(x) <= floor(x) + 1 < infinity, and U is nondecreasing
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.U, def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.U | source/paper.txt#eq-3.2@L1416-L1416 | definition of U
EDGE: def:ladderH | source/paper.txt#eq-3.2@L1416-L1416 | H_0 = 0 and H_k >= k for the strict ladder heights
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "In particular, U(0) = 1" is stated; U(x) <= x+1 and positivity (division by U(x_1) in (3.3)) are used silently (S3-P2, S3-P6). Consumed by Lemma 3.14, the kernel (3.3) and the direct Lemma 3.12 route.

NODE: def:IsQuadrantLaw
KIND: definition
TITLE: h-transformed walk law P-hat_z, (3.3)-(3.4)
STATEMENT_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
PROOF_SOURCE: -
CONTRACT_ID: paper.IsQuadrantLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z = (x,y) in Z>=0 x Z; Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: z, then n >= 0, then words of steps
SOURCE_CONCLUSION: P-hat_z is the law of the time-homogeneous Markov chain on Z>=0 x Z with transition p((x1,y1),(x2,y2)) = U(x2)/U(x1) nu(x2-x1, y2-y1) (3.3); equivalently the P-hat_z-law of Z|[0,n] is the P_z-law weighted by U(L(n))/U(x) 1{L(j) >= 0 for all j in [0,n]} (3.4)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/IsQuadrantLaw.lean
FROZEN_DECL: BipolarBusemann.IsQuadrantLaw
FROZEN_ANCHOR_ID: def.IsQuadrantLaw.v1
FROZEN_ABI_SHA256: ae06ddd49c9a5bfaa673cf939b1ce5a3170bbb9680f76b96bbb8126628d2d52d
DEPS: def:Weights.U, def:Weights.nu, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.U | source/paper.txt#eq-3.3-3.4@L1427-L1446 | the function U acting on the first coordinate
EDGE: def:Weights.nu | source/paper.txt#eq-3.3-3.4@L1427-L1446 | nu is the step distribution
EDGE: def:Step | source/paper.txt#eq-3.3-3.4@L1427-L1446 | walks on Z>=0 x Z with steps in I
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor: the predicate "mu is the law of Z-hat started at x" on measures on N -> Step, in prefix (3.4) form. (3.3)/(3.4) are taken as the definition of P-hat (S3-P2, Q1); the [BD94] limit-conditioning is not used (see ext:bd94-conditioned).

NODE: eq:3.3#kernel-stochastic
KIND: step
TITLE: The kernel p-hat of (3.3) is stochastic: U is harmonic for L killed on entering the negative half-line
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1423-L1426
PROOF_SOURCE: source/paper.txt#eq-3.3@L1423-L1426
CONTRACT_ID: C.eq.3.3.kernel-stochastic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); U as in (3.2)
SOURCE_QUANTIFIERS: x1 in Z>=0
SOURCE_CONCLUSION: sum_{(x2,y2)} p((x1,y1),(x2,y2)) = 1, i.e. sum_{a >= -x1} nu_L(a) U(x1+a) = U(x1) for all x1 >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.U, def:Weights.nu, ext:bd94-conditioned, eq:3.2#U-basic
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.U | source/paper.txt#eq-3.3@L1423-L1426 | harmonic function
EDGE: def:Weights.nu | source/paper.txt#eq-3.3@L1423-L1426 | marginal nu_L of the first coordinate
EDGE: ext:bd94-conditioned | source/paper.txt#eq-3.3@L1422-L1422 | [BD94, Section 2]: U is the harmonic function of the conditioning
EDGE: eq:3.2#U-basic | source/paper.txt#eq-3.3@L1423-L1426 | U(x1) in (0,infinity) so that the ratio is defined
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P1 (the paper says "p-hat is a transition function" without proving sum = 1; imported from [BD94]). Needed for the existence statement eq:3.3-3.4.wd.

NODE: eq:3.3#existence
KIND: step
TITLE: Existence of the law on step sequences from the consistent prefix masses
STATEMENT_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
PROOF_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
CONTRACT_ID: C.eq.3.3.existence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: x in Z>=0
SOURCE_CONCLUSION: the prefix masses (3.4) are consistent (telescoping with harmonicity of U) and define a probability measure on N -> Step
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.3#kernel-stochastic, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.3#kernel-stochastic | source/paper.txt#eq-3.3-3.4@L1427-L1446 | consistency of prefix masses needs the kernel to be stochastic
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3-3.4@L1427-L1446 | the prefix formula to be realised
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q1/S3-P2 (the paper defines P-hat_z as "the law of the Markov chain" without a construction step; Ionescu-Tulcea/Kolmogorov extension is implicit).

NODE: eq:3.3#uniqueness
KIND: step
TITLE: Uniqueness of the law with prescribed prefix masses
STATEMENT_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
PROOF_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
CONTRACT_ID: C.eq.3.3.uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mu, mu-prime probability measures on N -> Step both satisfying IsQuadrantLaw W x
SOURCE_QUANTIFIERS: x in Z>=0
SOURCE_CONCLUSION: mu = mu-prime (cylinder sets generate the sigma-algebra and form a pi-system)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3-3.4@L1427-L1446 | both measures have the same cylinder masses
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q1/S3-P2 (implicit in "the law of the Markov chain").

NODE: eq:3.3-3.4.wd
KIND: theorem
TITLE: The conditioned law P-hat_z exists and is unique, (3.3)-(3.4)
STATEMENT_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
PROOF_SOURCE: source/paper.txt#eq-3.3-3.4@L1427-L1446
CONTRACT_ID: paper.exists_unique_quadrantLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); x in Z>=0 (the starting height; y irrelevant)
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: there is exactly one probability measure mu on N -> Step such that IsQuadrantLaw W x mu holds (the law of the h-transformed walk P-hat_(x,y))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean
FROZEN_DECL: BipolarBusemann.exists_unique_quadrantLaw
FROZEN_ANCHOR_ID: thm.exists_unique_quadrantLaw.v1
FROZEN_ABI_SHA256: 71def3684a797f701af3098a9c66887bd2752fc241c3116e1f57569d62f8abc9
DEPS: def:IsQuadrantLaw, eq:3.3#existence, eq:3.3#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3-3.4@L1427-L1446 | statement predicate
EDGE: eq:3.3#existence | source/paper.txt#eq-3.3-3.4@L1427-L1446 | existence
EDGE: eq:3.3#uniqueness | source/paper.txt#eq-3.3-3.4@L1427-L1446 | uniqueness
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Not stated as a result in the paper: it is the well-definedness of the definition (3.3)-(3.4) (AU-M1-anchors); the proof pieces are SOURCE_GAP steps.

NODE: eq:3.4
KIND: display
TITLE: Prefix weighting by U(L(n))/U(x) 1{L >= 0 on [0,n]}, (3.4)
STATEMENT_SOURCE: source/paper.txt#eq-3.4@L1440-L1446
PROOF_SOURCE: source/paper.txt#eq-3.4@L1440-L1446
CONTRACT_ID: C.eq.3.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); z = (x,y)
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: for each n the P-hat_z-law of Z|[0,n] has density U(L(n))/U(x) 1{L(j) >= 0 for all j in [0,n]} with respect to the P_z-law of Z|[0,n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.4@L1440-L1446 | (3.4) is the prefix form of the defining property
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Equivalently" in the source; the frozen IsQuadrantLaw is literally this prefix form. Consumers: Lemma 3.10 (occupation), (3.13), the direct Lemma 3.12 route.

NODE: eq:3.3#markov-property
KIND: step
TITLE: Markov property of Z-hat at deterministic times
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1423-L1426
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1980-L1983
CONTRACT_ID: C.eq.3.3.markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: conditionally on Z-hat|[0,n], the post-n increments of Z-hat have the law of Z-hat under P-hat_{Z-hat(n)} (shifted)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQuadrantLaw, eq:3.3-3.4.wd
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3@L1423-L1426 | P-hat_z is the law of a time-homogeneous Markov chain
EDGE: eq:3.3-3.4.wd | source/paper.txt#eq-3.3@L1423-L1426 | the chain is well-defined
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Used as "the Markov property of Z-hat" in Lemma 3.14 (L1980-1983) and BG25 Lemma 4.9/4.12 (bg25-v2.txt:L1975, L2077).

NODE: def:3.1
KIND: definition
TITLE: Quadrant map (M-hat, lambda-hat_0) (Definition 3.1)
STATEMENT_SOURCE: source/paper.txt#def-3.1@L1455-L1462
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z-hat normalized to start from (0,0) with law P-hat_(0,0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M-hat, lambda-hat_0) is the infinite bipolar-oriented planar map obtained from Z-hat via the infinite KMSW procedure of Definition 2.9, with root edge the edge where the procedure starts; it is called the quadrant map (a.s. no missing edges)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.3-3.4.wd, def:2.9, def:HalfPlane
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.3-3.4.wd | source/paper.txt#def-3.1@L1455-L1458 | the law P-hat_(0,0) of Z-hat exists
EDGE: def:2.9 | source/paper.txt#def-3.1@L1455-L1458 | infinite KMSW procedure
EDGE: def:HalfPlane | source/paper.txt#def-3.1@L1455-L1458 | the walk-built infinite map (carrier of vertices) as in AUTO-3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "almost surely no missing edges" is the claim def:3.1#no-missing-edges-source-sink. Carrier: walk-built map (AUTO-3), as for M_{0,infinity}.

NODE: def:3.1#boundaries
KIND: definition
TITLE: Left and right boundary of the quadrant map
STATEMENT_SOURCE: source/paper.txt#def-3.1@L1479-L1484
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.1.boundaries
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the left (resp. right) boundary of M-hat is the path on the boundary of the external face from lambda-hat_0^- to infinity with the external face immediately to the left (resp. right)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9, def:2.2, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9 | source/paper.txt#def-3.1@L1479-L1484 | the infinite map as increasing union of finite stages
EDGE: def:2.2 | source/paper.txt#def-3.1@L1479-L1484 | boundary conventions (external face on the left/right)
EDGE: def:3.1 | source/paper.txt#def-3.1@L1479-L1484 | the quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P5 (for an infinite map the "external face" has no meaning without Definition 2.9; the working definition is the eventual boundary lists of the stages, given in the construction remark L1493-1531 and used by the frozen def:CutVertex).

NODE: def:3.1#lambda0-right-boundary
KIND: claim
TITLE: lambda-hat_0 is the first edge of the right boundary of M-hat
STATEMENT_SOURCE: source/paper.txt#def-3.1@L1485-L1491
PROOF_SOURCE: source/paper.txt#def-3.1@L1485-L1491
CONTRACT_ID: C.def.3.1.lambda0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lambda-hat_0 lies on the right boundary of M-hat and is its first edge
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.3#init, def:2.2, def:2.9, def:3.1#boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.3#init | source/paper.txt#def-3.1@L1485-L1489 | lambda_0 is the starting edge of all finite maps built from Z-hat restricted to [0,n]
EDGE: def:2.2 | source/paper.txt#def-3.1@L1485-L1489 | lower-right boundaries of these maps
EDGE: def:2.9 | source/paper.txt#def-3.1@L1489-L1491 | right boundary via Definition 2.9
EDGE: def:3.1#boundaries | source/paper.txt#def-3.1@L1489-L1491 | right boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:3.1#lower-left-empty
KIND: step
TITLE: The lower-left boundary of M-hat_{0,j} is empty for all j
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1498-L1503
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1498-L1503
CONTRACT_ID: C.def.3.1.lower-left-empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z-hat under P-hat_(0,0): L-hat(0) = 0 and L-hat(j) >= 0 for all j
SOURCE_QUANTIFIERS: j >= 0
SOURCE_CONCLUSION: the lower-left boundary of M-hat_{0,j} is empty for every j >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#def-3.1-remark@L1500-L1503 | Lemma 2.7(1): #lower-left = L(0) - min L
EDGE: def:IsQuadrantLaw | source/paper.txt#def-3.1-remark@L1500-L1503 | L-hat >= 0 forever under P-hat_(0,0) by (3.4) (the indicator)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:3.1#R-dominated
KIND: step
TITLE: Stochastic domination of R-hat by R: nu-hat_x[b >= t] <= nu[b >= t]
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1504-L1509
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1504-L1509
CONTRACT_ID: C.def.3.1.R-dominated
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); nu-hat_x(a,b) = nu(a,b) U(x+a)/U(x)
SOURCE_QUANTIFIERS: x >= 0, t in Z
SOURCE_CONCLUSION: nu-hat_x[b >= t] <= nu[b >= t] for all x >= 0 and t; hence (Strassen coupling) R-hat_n <= R-prime_n for an i.i.d. copy R-prime of R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQuadrantLaw, def:Weights.nu, def:Weights.U, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQuadrantLaw | source/paper.txt#def-3.1-remark@L1504-L1509 | one-step law nu-hat_x of Z-hat from (3.3)
EDGE: def:Weights.nu | source/paper.txt#def-3.1-remark@L1504-L1509 | compared with nu
EDGE: def:Weights.U | source/paper.txt#def-3.1-remark@L1504-L1509 | monotonicity of U: U(x+a) <= U(x) for a <= 0
EDGE: def:Step | source/paper.txt#def-3.1-remark@L1504-L1509 | support of nu: a = 1 iff (a,b) = (1,-1); a <= 0 implies b >= 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (the sentence "one can show ... stochastically dominated from above" is unproved and its sense unspecified; true in the coupling sense via the one-step comparison). The adopted repair (AUTO-10) is the one-step bound plus coupling.

NODE: def:3.1#inf-R-minus-infty
KIND: step
TITLE: Under P-hat_(0,0): inf R-hat = -infinity and infinitely many weak running-minimum times of R-hat
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1504-L1512
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1504-L1512
CONTRACT_ID: C.def.3.1.inf-R
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: almost surely under P-hat_(0,0)
SOURCE_CONCLUSION: inf_{j >= 0} R-hat(j) = -infinity, and there are infinitely many j >= 0 with R-hat(j) <= R-hat(n) for all n <= j-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.10, def:3.1#R-dominated, ext:rw-oscillation
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.10 | source/paper.txt#def-3.1-remark@L1504-L1506 | inf R = -infinity a.s. for the free walk (zero mean, finite variance)
EDGE: def:3.1#R-dominated | source/paper.txt#def-3.1-remark@L1506-L1510 | transfers inf R = -infinity from R to R-hat
EDGE: ext:rw-oscillation | source/paper.txt#def-3.1-remark@L1504-L1506 | zero-mean non-degenerate walk is unbounded below
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (inherits the domination sentence). Weak running minima exist as soon as the infimum is -infinity.

NODE: def:3.1#upper-right-empty
KIND: step
TITLE: At weak running-minimum times of R-hat the upper-right boundary of M-hat_{0,j} is empty
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1510-L1516
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1510-L1516
CONTRACT_ID: C.def.3.1.upper-right-empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R-hat(j) <= R-hat(n) for all n <= j-1
SOURCE_QUANTIFIERS: j with the property
SOURCE_CONCLUSION: the upper-right boundary of M-hat_{0,j} is empty (Lemma 2.7(1): #upper-right = R(j) - min R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:3.1#inf-R-minus-infty
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#def-3.1-remark@L1511-L1515 | Lemma 2.7(1)
EDGE: def:3.1#inf-R-minus-infty | source/paper.txt#def-3.1-remark@L1510-L1511 | infinitely many such j exist
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:3.1#no-missing-edges-source-sink
KIND: step
TITLE: Almost surely M-hat has no missing edges, a unique source lambda-hat_0^-, and no sink
STATEMENT_SOURCE: source/paper.txt#def-3.1@L1472-L1476
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1512-L1519
CONTRACT_ID: C.def.3.1.no-missing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: almost surely under P-hat_(0,0)
SOURCE_CONCLUSION: M-hat has no missing edges, has the unique source lambda-hat_0^- and has no sink (the sink is "at infinity")
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1#lower-left-empty, def:3.1#upper-right-empty, def:2.3#case-1a, def:2.3#case-2b, def:2.9
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#lower-left-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | no lower-left missing edges
EDGE: def:3.1#upper-right-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | upper-right boundary empty infinitely often
EDGE: def:2.3#case-1a | source/paper.txt#def-3.1-remark@L1514-L1517 | Definition 2.3: a missing edge cannot stay on the upper-right boundary forever (cases of the procedure)
EDGE: def:2.3#case-2b | source/paper.txt#def-3.1-remark@L1514-L1517 | cases of Definition 2.3 consuming upper-right missing edges
EDGE: def:2.9 | source/paper.txt#def-3.1-remark@L1516-L1519 | infinite union of the stages
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3, S3-Q2 (feeds Lemma 3.6: "every vertex has an outgoing edge"); the deduction is only sketched in the remark and rests on the domination sentence. Proved after Prop 4.1 in the paper by identification with M_{-infinity,infinity}.

NODE: def:3.1#right-boundary-infinite
KIND: step
TITLE: The lower-right boundaries increase to an infinite set, the right boundary of M-hat
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1520-L1523
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1520-L1523
CONTRACT_ID: C.def.3.1.right-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the lower-right boundaries of M-hat_{0,j} are increasing in j and increase to an infinite set, which is the right boundary of M-hat
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:3.1#inf-R-minus-infty, def:3.1#boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#def-3.1-remark@L1520-L1523 | Lemma 2.7(2) monotonicity and Lemma 2.7(1) sizes
EDGE: def:3.1#inf-R-minus-infty | source/paper.txt#def-3.1-remark@L1521-L1523 | inf R-hat = -infinity makes the sets unbounded
EDGE: def:3.1#boundaries | source/paper.txt#def-3.1-remark@L1522-L1523 | the limit is the right boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:3.1#L-to-infinity
KIND: step
TITLE: L-hat tends to infinity almost surely
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1526
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1526
CONTRACT_ID: C.def.3.1.L-to-infinity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: almost surely under P-hat_(0,0)
SOURCE_CONCLUSION: lim_{j -> infinity} L-hat(j) = infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.10, eq:3.4, eq:3.1#Tk-finite
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.10 | source/paper.txt#def-3.1-remark@L1524-L1525 | "Lemma 3.10 will imply" (forward reference)
EDGE: eq:3.4 | source/paper.txt#def-3.1-remark@L1524-L1525 | occupation identity E[1/U(L-hat_n)] = P[T > n] (derivation not in the paper)
EDGE: eq:3.1#Tk-finite | source/paper.txt#def-3.1-remark@L1524-L1525 | T < infinity so that P[T > n] -> 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (the derivation of L-hat -> infinity from Lemma 3.10 is not written: P[inf_{j>=n} L-hat_j < K] <= U(K) P[T > n] -> 0).

NODE: def:3.1#left-boundary-infinite
KIND: step
TITLE: Infinitely many edges stay on the upper-left boundary; they form the left boundary of M-hat
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1531
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1531
CONTRACT_ID: C.def.3.1.left-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: there are infinitely many j >= 0 with L-hat(j) < L-hat(n) for all n > j (typo n >= j in the source corrected to n > j); for such j the active edge lambda-hat_j stays on the upper-left boundary of M-hat_{0,n} for all n >= j; these edges form the left boundary of M-hat
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:3.1#L-to-infinity, def:3.1#boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#def-3.1-remark@L1526-L1531 | Lemma 2.7(1)
EDGE: def:3.1#L-to-infinity | source/paper.txt#def-3.1-remark@L1524-L1527 | L-hat -> infinity gives last-passage times j_m
EDGE: def:3.1#boundaries | source/paper.txt#def-3.1-remark@L1530-L1531 | left boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo S3-T2 (L1527): "for all n >= j" read as n > j. SOURCE_GAP: S3-P5 (equivalence of the "stays on the upper-left boundary" description with the external-face description).

NODE: def:CutVertex
KIND: definition
TITLE: Cut vertex of the quadrant map (Definition 3.2)
STATEMENT_SOURCE: source/paper.txt#def-3.2@L1548-L1552
PROOF_SOURCE: -
CONTRACT_ID: paper.CutVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v is a cut vertex of M-hat if v lies on both the left and right boundaries of M-hat
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/CutVertex.lean
FROZEN_DECL: BipolarBusemann.CutVertex
FROZEN_ANCHOR_ID: def.CutVertex.v1
FROZEN_ABI_SHA256: c7ee2f8fe7583af5b4a8276d289fa4ec94bb632b8def3ae0cb87916b3af33205
DEPS: def:3.1#boundaries, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#boundaries | source/paper.txt#def-3.2@L1548-L1552 | left and right boundaries
EDGE: def:3.1 | source/paper.txt#def-3.2@L1548-L1552 | the quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor: boundaries read off the eventual boundary lists (S3-P5).

NODE: def:3.2#separating
KIND: claim
TITLE: Equivalent description: v is the source or removing v disconnects M-hat
STATEMENT_SOURCE: source/paper.txt#def-3.2@L1553-L1556
PROOF_SOURCE: source/paper.txt#def-3.2@L1553-L1556
CONTRACT_ID: C.def.3.2.separating
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v is a cut vertex iff either v is the unique source lambda-hat_0^- or removing v disconnects M-hat
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:CutVertex, lem:3.8#bwd-disconnect
ROUTES: -
ROUTE_FOR: -
EDGE: def:CutVertex | source/paper.txt#def-3.2@L1553-L1556 | the definition being characterized
EDGE: lem:3.8#bwd-disconnect | source/paper.txt#def-3.2@L1553-L1556 | proved only for v = lambda-hat_n^- inside Lemma 3.8 (one direction)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P5 (only proved for v = lambda-hat_n^- in Lemma 3.8; the converse "separating => on both boundaries" is not shown). Consumed by Lemma 3.6 (a path to infinity must visit each cut vertex).

NODE: def:3.8#notation
KIND: definition
TITLE: Edges lambda-hat_n and sub-maps M-hat_{a,b} of the quadrant map
STATEMENT_SOURCE: source/paper.txt#s3.2-notation@L1646-L1653
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.8.notation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z-hat with law P-hat_(0,0)
SOURCE_QUANTIFIERS: n >= 1; 0 <= a <= b <= infinity
SOURCE_CONCLUSION: lambda-hat_n is the edge of M-hat created at the step Z-hat(n) - Z-hat(n-1); {lambda-hat_n}_{n >= 0} enumerates the edges of M-hat; M-hat_{a,b} is the map with missing edges and acyclic orientation built from Z-hat|[a,b] by the KMSW procedure (Definitions 2.3, 2.9), M-hat_{0,infinity} = M-hat, M-hat_{infinity,infinity} = empty
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:runSteps, def:2.9, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:runSteps | source/paper.txt#s3.2-notation@L1650-L1652 | finite KMSW procedure on Z-hat restricted to [a,b]
EDGE: def:2.9 | source/paper.txt#s3.2-notation@L1650-L1652 | infinite KMSW procedure for b = infinity
EDGE: def:3.1 | source/paper.txt#s3.2-notation@L1646-L1649 | quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8#fwd-step
KIND: step
TITLE: If lambda-hat_n^- is a cut vertex distinct from earlier initial vertices then the step at n is (1,-1)
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1686-L1692
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1686-L1692
CONTRACT_ID: C.lem.3.8.fwd-step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: property 1 of Lemma 3.8; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: Z-hat(n) - Z-hat(n-1) = (1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.3#case-1b, lem:2.7, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1687-L1690 | otherwise Definition 2.3 gives lambda_n^- = lambda_j^- or a non-empty lower-left boundary
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1690-L1692 | Lemma 2.7(1): non-empty lower-left boundary means L-hat(n) < 0
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.8-proof@L1690-L1692 | L-hat >= 0 under P-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8#fwd-An
KIND: step
TITLE: Property 1 implies A_n
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1692-L1706
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1692-L1706
CONTRACT_ID: C.lem.3.8.fwd-An
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: property 1; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: A_n occurs: the face immediately right of lambda_n^- in M-hat_{0,n} is the external face, so Case (1)(b) is used and the lower-right boundary grows by one; Lemma 2.7(1) gives R-hat(n) <= R-hat(j) - 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.8#fwd-step, def:3.1#right-boundary-infinite, def:2.3#case-1b, lem:2.7, def:quadA
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.8#fwd-step | source/paper.txt#lem-3.8-proof@L1692-L1693 | step is (1,-1)
EDGE: def:3.1#right-boundary-infinite | source/paper.txt#lem-3.8-proof@L1692-L1694 | lambda_n lies on the right boundary of M-hat, the union of the M-hat_{0,n}
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1694-L1700 | checking the cases of Definition 2.3 forces Case (1)(b)
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1700-L1706 | Lemma 2.7(1) converts the boundary count to A_n
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1700-L1706 | A_n of (3.5)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8#fwd-Bn
KIND: step
TITLE: Property 1 implies B_n
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1706-L1712
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1706-L1712
CONTRACT_ID: C.lem.3.8.fwd-Bn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: property 1; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: B_n occurs: lambda_n^- on the left boundary of M-hat implies the lower-left boundary of M-hat_{n,j} is empty for all j >= n, hence L-hat(j) >= L-hat(n) by Lemma 2.7(1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1#boundaries, def:2.3#case-1b, lem:2.7, def:quadB, def:3.1#left-boundary-infinite
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#boundaries | source/paper.txt#lem-3.8-proof@L1706-L1709 | lambda_n^- lies on the left boundary
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1708-L1711 | Definition 2.3 and 2.9
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1710-L1712 | Lemma 2.7(1)
EDGE: def:quadB | source/paper.txt#lem-3.8-proof@L1710-L1712 | B_n of (3.5)
EDGE: def:3.1#left-boundary-infinite | source/paper.txt#lem-3.8-proof@L1706-L1709 | the left boundary consists of the edges that stay on the upper-left boundary
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8#bwd-case1b
KIND: step
TITLE: A_n implies Case (1)(b) at step n, lambda_n^- is a sink of M-hat_{0,n-1} distinct from earlier initial vertices
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1714-L1727
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1714-L1727
CONTRACT_ID: C.lem.3.8.bwd-case1b
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: event A_n; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: Case (1)(b) is used to build M-hat_{0,n} from M-hat_{0,n-1}; lambda_n^- lies on the lower-right and (degenerate) upper-right boundary of M-hat_{0,n-1}, hence is a sink (Lemma 2.7(4)) and differs from lambda_j^- for j <= n-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:2.3#case-1b, def:quadA
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1714-L1727 | Lemma 2.7(1) and (4)
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1717-L1722 | checking the cases of Definition 2.3
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1714-L1716 | A_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8#bwd-disconnect
KIND: step
TITLE: B_n and Case (1)(b) imply lambda_n^- separates M-hat into M-hat_{0,n-1} and M-hat_{n,infinity}
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1727-L1737
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1727-L1737
CONTRACT_ID: C.lem.3.8.bwd-disconnect
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events A_n, B_n; n >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: removing lambda_n^- disconnects M-hat_{0,j} into M-hat_{0,n-1} and M-hat_{n,j} for all j >= n; letting j -> infinity (Definition 2.9) the same holds for M-hat; hence lambda_n^- is a cut vertex
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.8#bwd-case1b, lem:2.7, def:2.3#case-1b, def:2.9, def:CutVertex, def:quadB, def:3.1#left-boundary-infinite, def:3.1#right-boundary-infinite
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.8#bwd-case1b | source/paper.txt#lem-3.8-proof@L1727-L1730 | Case (1)(b) and sink property
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1730-L1733 | Lemma 2.7(1): B_n gives empty lower-left boundary of M-hat_{n,j}
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1732-L1735 | Definition 2.3 (Case (1)(b) gluing)
EDGE: def:2.9 | source/paper.txt#lem-3.8-proof@L1735-L1737 | passage j -> infinity via the increasing union
EDGE: def:CutVertex | source/paper.txt#lem-3.8-proof@L1736-L1737 | lambda_n^- is on both boundaries
EDGE: def:quadB | source/paper.txt#lem-3.8-proof@L1730-L1732 | B_n
EDGE: def:3.1#left-boundary-infinite | source/paper.txt#lem-3.8-proof@L1735-L1737 | conclusion "lies on the left boundary"
EDGE: def:3.1#right-boundary-infinite | source/paper.txt#lem-3.8-proof@L1735-L1737 | conclusion "lies on the right boundary" (lambda_n^- from Case (1)(b) is a new lower-right boundary vertex)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit interchange j -> infinity (increasing union). The conclusion "disconnects" is turned into "lies on both boundaries" only implicitly (S3-P5).

NODE: lem:3.8#second
KIND: step
TITLE: Second statement: step (1,-1) and M-hat_{0,n-1} is the submap between cut vertices lambda-hat_0^- and lambda-hat_n^-
STATEMENT_SOURCE: source/paper.txt#lem-3.8-proof@L1738-L1740
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1738-L1740
CONTRACT_ID: C.lem.3.8.second
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: properties 1/2 hold; n > 0
SOURCE_QUANTIFIERS: n > 0
SOURCE_CONCLUSION: Z-hat(n) - Z-hat(n-1) = (1,-1) and M-hat_{0,n-1} is the submap of M-hat between the cut vertices lambda-hat_0^- and lambda-hat_n^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.8#bwd-case1b, lem:3.8#bwd-disconnect, def:2.3#case-1b, lem:3.8#fwd-step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.8#bwd-case1b | source/paper.txt#lem-3.8-proof@L1738-L1740 | Case (1)(b) at step n
EDGE: lem:3.8#bwd-disconnect | source/paper.txt#lem-3.8-proof@L1738-L1740 | the separating structure
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1738-L1740 | "follows directly from Definition 2.3"
EDGE: lem:3.8#fwd-step | source/paper.txt#lem-3.8-proof@L1738-L1740 | step (1,-1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.8
KIND: lemma
TITLE: Cut vertices iff A_n and B_n (Lemma 3.8)
STATEMENT_SOURCE: source/paper.txt#lem-3.8@L1654-L1679
PROOF_SOURCE: source/paper.txt#lem-3.8-proof@L1685-L1740
CONTRACT_ID: C.lem.3.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map M-hat under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely, for every n in Z>=0
SOURCE_CONCLUSION: First, equivalence: (1) lambda-hat_n^- is a cut vertex of M-hat and lambda-hat_n^- != lambda-hat_j^- for 0 <= j <= n-1; (2) A_n and B_n occur, with A_n = {R-hat(n) <= R-hat(j) - 1 for 0 <= j <= n-1}, B_n = {L-hat(j) >= L-hat(n) for j >= n} (3.5). Second: when these hold and n > 0, Z-hat(n) - Z-hat(n-1) = (1,-1) and M-hat_{0,n-1} is the submap of M-hat between the cut vertices lambda-hat_0^- and lambda-hat_n^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.8#notation, def:CutVertex, def:quadA, def:quadB, lem:3.8#fwd-step, lem:3.8#fwd-An, lem:3.8#fwd-Bn, lem:3.8#bwd-case1b, lem:3.8#bwd-disconnect, lem:3.8#second
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.8#notation | source/paper.txt#lem-3.8@L1646-L1653 | lambda-hat_n, M-hat_{a,b}
EDGE: def:CutVertex | source/paper.txt#lem-3.8@L1654-L1660 | cut vertex
EDGE: def:quadA | source/paper.txt#lem-3.8@L1661-L1668 | A_n
EDGE: def:quadB | source/paper.txt#lem-3.8@L1661-L1668 | B_n
EDGE: lem:3.8#fwd-step | source/paper.txt#lem-3.8-proof@L1686-L1692 | 1 => 2: step
EDGE: lem:3.8#fwd-An | source/paper.txt#lem-3.8-proof@L1692-L1706 | 1 => A_n
EDGE: lem:3.8#fwd-Bn | source/paper.txt#lem-3.8-proof@L1706-L1712 | 1 => B_n
EDGE: lem:3.8#bwd-case1b | source/paper.txt#lem-3.8-proof@L1714-L1727 | 2 => 1: Case (1)(b)
EDGE: lem:3.8#bwd-disconnect | source/paper.txt#lem-3.8-proof@L1727-L1737 | 2 => 1: separation
EDGE: lem:3.8#second | source/paper.txt#lem-3.8-proof@L1738-L1740 | second statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The case n = 0 is trivial by definitions (L1685). Generalizes [BG25, Lemma 4.8] (bg25-v2.txt:L1911-1939), whose proof via BG25 Lemma 3.6 is replaced by the direct proof from Lemma 2.7. Quantifier: a.s. for all n (countable).

NODE: bg25:lem4.9#Tm-def
KIND: definition
TITLE: Cut-vertex times T_m (BG25 Lemma 4.9)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1953
PROOF_SOURCE: -
CONTRACT_ID: bg25.lem4.9.Tm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant walk Z-hat under P-hat_(0,0)
SOURCE_QUANTIFIERS: m in N
SOURCE_CONCLUSION: T_0 = 0 and T_m = the m-th smallest n >= 1 with A_n and B_n (infinity if fewer exist); equivalently (Lemma 3.8) lambda-hat_{T_m}^- is the m-th cut vertex of M-hat visited for the first time at time T_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:quadA, def:quadB, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1950 | A_n
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1950 | B_n
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1951-L1953 | equivalence with cut vertices (replaces BG25 Lemma 4.8)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "remain verbatim" at paper.txt:L1744-1748, L1757; BG25 numbering v2.

NODE: bg25:lem4.9#char
KIND: step
TITLE: {T_m = n} iff A_n, exactly m earlier "good" running minima, and B_n; first two conditions depend only on Z-hat|[0,n]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1975
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1975
CONTRACT_ID: bg25.lem4.9.char
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, m >= 1
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: T_m = n iff (i) A_n, (ii) there are exactly m times j in [1,n] with R-hat a running minimum at j and L-hat(i) >= L-hat(j) for i in [j,n], (iii) B_n; (i),(ii) are measurable with respect to Z-hat|[0,n]; hence conditioning on Z-hat|[0,n] and {T_m = n} is conditioning on Z-hat|[0,n] and B_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9#Tm-def, def:quadA, def:quadB, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1962 | definition of T_m
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1962-L1964 | A_n
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1966-L1968 | B_n
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1968 | T_m through A_n and B_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Steps use only that A_j are strict running minima and that B_j for j < n follows from L(i) >= L(j) on [j,n] and B_n (S3 step table); no triangulation-specific fact.

NODE: bg25:lem4.9#regeneration
KIND: step
TITLE: Conditional law of the future given Z-hat|[0,n] and B_n is P-hat_(0,0) (shifted)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1972-L1979
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1972-L1979
CONTRACT_ID: bg25.lem4.9.regeneration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 1; quadrant walk
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: conditionally on Z-hat|[0,n] and {T_m = n}, (Z-hat(.+n) - Z-hat(n))|[0,infinity) is a walk with the law of Z started at (0,0) conditioned that its first coordinate stays non-negative, i.e. P-hat_(0,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.3#markov-property, lem:3.10, eq:3.9, bg25:lem4.9#char, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.3#markov-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1972-L1975 | Markov property at the deterministic time n
EDGE: lem:3.10 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1975-L1979 | P-hat_x[Z restricted to [0,m] = p, L-hat >= x forever] = nu(p) U(l_m - x)/U(x) needs (3.8) for general s = l_m - x, not only s = 0
EDGE: eq:3.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1975-L1979 | P-hat_x[L-hat >= x forever] = 1/U(x)
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1972-L1973 | conditioning on {T_m = n} equals conditioning on B_n
EDGE: def:IsQuadrantLaw | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1975-L1979 | shifted walk under B_n is again of the form (3.3)-(3.4) from (0,0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P9 (the paper says "[BG25, Lemma 4.9] remains unchanged"; in BG25 the last step is "from (4.1) by inspection" with U(x) = x+1; in general it needs Lemma 3.10 with general s and (3.9)). Adopted route per AUTO-10.

NODE: bg25:lem4.9
KIND: lemma
TITLE: Renewal structure of cut-vertex times (BG25 Lemma 4.9), generalized unchanged
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1958
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1979
CONTRACT_ID: bg25.lem4.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant walk Z-hat under P-hat_(0,0); Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: m in N
SOURCE_CONCLUSION: On the event {T_m < infinity}, the conditional law of (Z-hat(.+T_m) - Z-hat(T_m))|[0,infinity) given Z-hat|[0,T_m] is the law P-hat_(0,0) of Z-hat
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9#Tm-def, bg25:lem4.9#char, bg25:lem4.9#regeneration
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1953 | T_m
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1971 | characterization of {T_m = n}
EDGE: bg25:lem4.9#regeneration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1972-L1979 | law of the future
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec ID `bg25:lem4.9`; statement and proof "remain verbatim and are thus skipped" (paper.txt:L1744-1748, L1757, L1872). Not replaced by Lemma 3.9 (L1853-1855).

NODE: bg25:prop4.3#count-identity
KIND: step
TITLE: #S = min{m : T_m = infinity} where S = {n : A_n and B_n}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2142-L2148
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2142-L2148
CONTRACT_ID: bg25.prop4.3.count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S the set of n in N_0 for which A_n cap B_n occurs
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: #S = min{m in N : T_m = infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9#Tm-def
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2144-L2148 | T_m enumerates S in increasing order
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.3#geometric
KIND: step
TITLE: If P[#S < infinity] > 0 then #S is geometric with positive success probability, so E[#S] < infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2148-L2166
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2148-L2166
CONTRACT_ID: bg25.prop4.3.geometric
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P-hat_(0,0)[#S < infinity] > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P[T_m = infinity | Z|[0,T_{m-1}]] = P[T_1 = infinity] > 0 on {T_{m-1} < infinity} (4.6); thus #S is geometric and E[#S] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9, bg25:prop4.3#count-identity
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2148-L2158 | regeneration at T_{m-1} gives (4.6)
EDGE: bg25:prop4.3#count-identity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2146-L2148 | #S = min{m: T_m = infinity}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.3#expectation-infinite
KIND: step
TITLE: E[#S] = sum_n P[A_n cap B_n] = infinity by Lemma 3.12
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2172
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2172
CONTRACT_ID: bg25.prop4.3.expectation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E-hat_(0,0)[#S] = sum_{n >= 0} P-hat_(0,0)[A_n cap B_n] = infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.12, def:quadA, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2168 | replaces BG25 Lemma 4.12
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2168 | A_n
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2168 | B_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotone convergence: #S = sum of indicators of A_n cap B_n (term n = 0 is trivially 1).

NODE: prop:3.3#reduction
KIND: step
TITLE: By Lemma 3.8, Prop 3.3 is equivalent to: infinitely many n with A_n cap B_n
STATEMENT_SOURCE: source/paper.txt#prop-3.3-proof@L1742-L1756
PROOF_SOURCE: source/paper.txt#prop-3.3-proof@L1742-L1756
CONTRACT_ID: C.prop.3.3.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the quadrant map has infinitely many cut vertices iff #{n : A_n cap B_n} = infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.8, def:CutVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.8 | source/paper.txt#prop-3.3-proof@L1742-L1744 | cut vertices lambda_n^- distinct iff A_n cap B_n (first statement)
EDGE: def:CutVertex | source/paper.txt#prop-3.3-proof@L1742-L1744 | cut vertices of M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Direction: cut vertices of M-hat are exactly the lambda_n^- with property 1 (all n); distinct n give distinct vertices by the condition lambda_j^- != lambda_n^-. Needs also that every cut vertex is some lambda_n^- (edge enumeration), implicit in the source.

NODE: bg25:prop4.3
KIND: application
TITLE: Proof of Prop 3.3: [BG25, Proof of Proposition 4.3] with Lemma 3.8 for BG25 Lemma 4.8 and Lemma 3.12 for BG25 Lemma 4.12
STATEMENT_SOURCE: source/paper.txt#prop-3.3-proof@L1852-L1855
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2142-L2172
CONTRACT_ID: bg25.prop4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: #{n : A_n cap B_n} = infinity almost surely
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:prop4.3#count-identity, bg25:prop4.3#geometric, bg25:prop4.3#expectation-infinite
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:prop4.3#count-identity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2142-L2148 | #S = min{m : T_m = infinity}
EDGE: bg25:prop4.3#geometric | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2148-L2166 | geometric alternative
EDGE: bg25:prop4.3#expectation-infinite | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2166-L2172 | contradiction E[#S] = infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Changes listed at paper.txt:L1852-1855: replace [BG25, Lemma 4.8] by Lemma 3.8 (appears in prop:3.3#reduction) and [BG25, Lemma 4.12] by Lemma 3.12 (appears in the expectation step); [BG25, Lemma 4.9] unchanged.

NODE: prop:3.3
KIND: proposition
TITLE: The quadrant map has infinitely many cut vertices (Proposition 3.3)
STATEMENT_SOURCE: source/paper.txt#prop-3.3@L1559-L1562
PROOF_SOURCE: source/paper.txt#prop-3.3-proof@L1852-L1855
CONTRACT_ID: paper.prop_3_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0) (Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229))
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: almost surely, the quadrant map M-hat has infinitely many cut vertices
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_3_3.lean
FROZEN_DECL: BipolarBusemann.prop_3_3
FROZEN_ANCHOR_ID: thm.prop_3_3.v1
FROZEN_ABI_SHA256: 8f01172a087e0f633e2ec1c31fba9fa195db88349d12fa3501ea7efc963849e4
DEPS: prop:3.3#reduction, bg25:prop4.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3#reduction | source/paper.txt#prop-3.3-proof@L1742-L1756 | reduction to A_n cap B_n via Lemma 3.8
EDGE: bg25:prop4.3 | source/paper.txt#prop-3.3-proof@L1852-L1855 | renewal and divergence argument
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Rest of the proof of BG25 Prop 4.3 is "verbatim" with the two replacements.

NODE: lem:3.9#EH1-finite
KIND: step
TITLE: E_0[H_1] < infinity (Wiener-Hopf)
STATEMENT_SOURCE: source/paper.txt#lem-3.9-proof@L1771-L1779
PROOF_SOURCE: source/paper.txt#lem-3.9-proof@L1771-L1779
CONTRACT_ID: C.lem.3.9.EH1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9): L has i.i.d. steps of zero mean and finite variance
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E_0[H_1] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:fel71-wiener-hopf, eq:1.9, def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: ext:fel71-wiener-hopf | source/paper.txt#lem-3.9-proof@L1777-L1779 | [Fel71, XVIII.5 Theorem 1]
EDGE: eq:1.9 | source/paper.txt#lem-3.9-proof@L1775-L1777 | zero mean, finite variance
EDGE: def:ladderH | source/paper.txt#lem-3.9-proof@L1771-L1775 | H_1 first strict descending ladder height
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:3.6
KIND: display
TITLE: Renewal limit (U(x) - U(x-t))/t -> 1/E_0[H_1] for multiples t of the span of H_1, (3.6)
STATEMENT_SOURCE: source/paper.txt#lem-3.9-proof@L1780-L1790
PROOF_SOURCE: source/paper.txt#lem-3.9-proof@L1780-L1790
CONTRACT_ID: C.eq.3.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9); t a multiple of the span of H_1
SOURCE_QUANTIFIERS: t in span multiples
SOURCE_CONCLUSION: lim_{x -> infinity} (U(x) - U(x - t))/t = 1/E_0[H_1] in (0,infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.9#EH1-finite, ext:fel71-renewal, def:Weights.U
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.9#EH1-finite | source/paper.txt#lem-3.9-proof@L1780-L1782 | finite mean of H_1
EDGE: ext:fel71-renewal | source/paper.txt#lem-3.9-proof@L1783-L1786 | Blackwell renewal theorem [Fel71, XI.1]
EDGE: def:Weights.U | source/paper.txt#lem-3.9-proof@L1780-L1786 | U is the renewal function
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:3.7
KIND: display
TITLE: Linear growth U(x)/x -> 1/E_0[H_1], (3.7)
STATEMENT_SOURCE: source/paper.txt#lem-3.9-proof@L1787-L1790
PROOF_SOURCE: source/paper.txt#lem-3.9-proof@L1787-L1790
CONTRACT_ID: C.eq.3.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (3.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lim_{x -> infinity} U(x)/x = 1/E_0[H_1] in (0,infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.6 | source/paper.txt#lem-3.9-proof@L1787-L1790 | "This equation then clearly implies" (summing the increments over multiples of the span)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Telescoping/Cesaro step called clear in the source.

NODE: lem:3.9#route-paper
KIND: route
TITLE: Lemma 3.9 via Wiener-Hopf and the renewal theorem (the paper proof)
STATEMENT_SOURCE: source/paper.txt#lem-3.9-proof@L1771-L1790
PROOF_SOURCE: source/paper.txt#lem-3.9-proof@L1771-L1790
CONTRACT_ID: C.lem.3.9.route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: U(x)/x -> c_U = 1/E_0[H_1] in (0,infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.7, eq:3.6
ROUTES: -
ROUTE_FOR: lem:3.9
EDGE: eq:3.7 | source/paper.txt#lem-3.9-proof@L1787-L1790 | conclusion of the proof
EDGE: eq:3.6 | source/paper.txt#lem-3.9-proof@L1780-L1786 | renewal limit
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper route.

NODE: lem:3.9#route-ladder-law
KIND: route
TITLE: Lemma 3.9 via the exact ladder law and Wald (adopted re-route, ERRATA AUTO-10)
STATEMENT_SOURCE: source/paper.txt#lem-3.9@L1768-L1770
PROOF_SOURCE: review/plans/fluctuation-design.md#D3-lemma-3.9@L25-L27
CONTRACT_ID: C.lem.3.9.route-ladder-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9); W: (1.3)-(1.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: U(x)/x -> c_U > 0 using only top-level inputs: the exact law of H_1 (P[H_1 = j] = P[a <= -j]/nu_1) and Wald
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:wald, eq:1.9, def:ladderH, def:Weights.U, eq:3.2#U-basic, def:Weights.nu
ROUTES: -
ROUTE_FOR: lem:3.9
EDGE: ext:wald | source/paper.txt#lem-3.9-proof@L1771-L1779 | identities for E[H_1] from the exact ladder law
EDGE: eq:1.9 | source/paper.txt#lem-3.9-proof@L1771-L1779 | variance and mean of nu
EDGE: def:ladderH | source/paper.txt#lem-3.9-proof@L1771-L1775 | ladder heights
EDGE: def:Weights.U | source/paper.txt#lem-3.9-proof@L1771-L1790 | renewal function
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.9-proof@L1771-L1790 | U(x) <= x+1 and U(x) >= (x+1)/E[H_1]
EDGE: def:Weights.nu | source/paper.txt#lem-3.9-proof@L1771-L1779 | nu_1 = nu(1,-1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10: re-route keeping the statement; only the top-level inputs are modelled. Not consumed in the paper route of Lemma 3.12 beyond c_U (S3-P6). PROOF_SOURCE is the pinned re-route record (CORPUS, AUTO-16).

NODE: lem:3.9
KIND: lemma
TITLE: U grows asymptotically linearly: U(x)/x -> c_U in (0,infinity) (Lemma 3.9)
STATEMENT_SOURCE: source/paper.txt#lem-3.9@L1768-L1770
PROOF_SOURCE: source/paper.txt#lem-3.9-proof@L1771-L1790
CONTRACT_ID: C.lem.3.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9) for the i.i.d. step distribution of L; U as in (3.2); Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is a positive constant c_U = c_U(Omega) with U(x)/x -> c_U as x -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:3.9#route-paper, lem:3.9#route-ladder-law
ROUTE_FOR: -
EDGE: lem:3.9#route-paper | source/paper.txt#lem-3.9-proof@L1771-L1790 | paper proof: Wiener-Hopf + renewal theorem
EDGE: lem:3.9#route-ladder-law | source/paper.txt#lem-3.9-proof@L1771-L1790 | re-route AUTO-10
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not frozen. Consumer: only the BG25-Lemma-4.12 route of Lemma 3.12 (S3-P6/S3-Q3); a leaf otherwise. Spec 2 says "no consumer in the paper's own proofs" beyond c_U in (4.4).

NODE: lem:3.10
KIND: lemma
TITLE: Lemma 3.10 ([CC08, Lemma 4.1]): P-hat_(x,y)[L-hat >= x - s forever] = U(s)/U(x)
STATEMENT_SOURCE: source/paper.txt#lem-3.10@L1793-L1799
PROOF_SOURCE: external:CC08#lem4.1
CONTRACT_ID: C.lem.3.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U as in (3.2); (x,y) in Z>=0 x Z; s in [0,x] cap Z; Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: (x,y), then s
SOURCE_CONCLUSION: P-hat_(x,y)[L-hat(j) >= x - s for all j >= 0] = U(s)/U(x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:cc08-lemma4.1, def:IsQuadrantLaw, def:Weights.U, eq:3.2#U-basic
ROUTES: -
ROUTE_FOR: -
EDGE: ext:cc08-lemma4.1 | source/paper.txt#lem-3.10@L1793-L1799 | cited statement
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.10@L1793-L1799 | the law P-hat_(x,y)
EDGE: def:Weights.U | source/paper.txt#lem-3.10@L1793-L1799 | U
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.10@L1793-L1799 | U(x) > 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Generalization of [BG25, Lemma 4.10] (bg25-v2.txt:L1997-2029, proved there by truncation at sigma_k and gambler's ruin for the lazy walk; not reused). General s is used by BG25 Lemma 4.9 (S3-P9).

NODE: eq:3.9
KIND: display
TITLE: The case s = 0: P-hat_(x,y)[L-hat(j) >= x forever] = 1/U(x), (3.9)
STATEMENT_SOURCE: source/paper.txt#eq-3.9@L1806-L1806
PROOF_SOURCE: source/paper.txt#eq-3.9@L1806-L1806
CONTRACT_ID: C.eq.3.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U(0) = 1; (x,y) in Z>=0 x Z
SOURCE_QUANTIFIERS: (x,y)
SOURCE_CONCLUSION: P-hat_(x,y)[L-hat(j) >= x for all j >= 0] = 1/U(x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.10, eq:3.2#U-basic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.10 | source/paper.txt#eq-3.9@L1800-L1806 | s = 0 in (3.8)
EDGE: eq:3.2#U-basic | source/paper.txt#eq-3.9@L1804-L1806 | U(0) = 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:diffusiveWalk
KIND: definition
TITLE: Re-scaled walk of Lemma 3.11
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1812-L1820
PROOF_SOURCE: -
CONTRACT_ID: paper.diffusiveWalk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step path of Z-hat; sigma_L, sigma_R standard deviations of L, R for (L,R) ~ nu
SOURCE_QUANTIFIERS: n >= 1, t >= 0
SOURCE_CONCLUSION: t -> n^{-1/2} (L-hat(floor(tn))/sigma_L, R-hat(floor(tn))/sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Diffusive/diffusiveWalk.lean
FROZEN_DECL: BipolarBusemann.diffusiveWalk
FROZEN_ANCHOR_ID: def.diffusiveWalk.v1
FROZEN_ABI_SHA256: 66e58d8ddf8710e99dfc69127355897db216062b5dd0b24ef0e645e0d0b51eb3
DEPS: def:Step, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#lem-3.11@L1812-L1820 | walk of steps in I
EDGE: eq:1.9 | source/paper.txt#lem-3.11@L1809-L1812 | sigma_L, sigma_R finite
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:conditionedLimitPath
KIND: definition
TITLE: Limit path (A, rho A + sqrt(1 - rho^2) B) of Lemma 3.11
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1812-L1820
PROOF_SOURCE: -
CONTRACT_ID: paper.conditionedLimitPath
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A a 3d Bessel process, B an independent standard 1d Brownian motion (built from four independent Brownian motions)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: t -> (A_t, rho A_t + sqrt(1 - rho^2) B_t)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Diffusive/conditionedLimitPath.lean
FROZEN_DECL: BipolarBusemann.conditionedLimitPath
FROZEN_ANCHOR_ID: def.conditionedLimitPath.v1
FROZEN_ABI_SHA256: 24e95edbf2d703eba43421383128dc2779fef78f35d3898890d1ca7b14c92a3c
DEPS: ext:bessel3, eq:1.9#rho
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bessel3 | source/paper.txt#lem-3.11@L1816-L1820 | the Bessel process A
EDGE: eq:1.9#rho | source/paper.txt#lem-3.11@L1816-L1820 | rho in (-1,0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: lem:3.11#cone-assumptions
KIND: step
TITLE: K = {a > 0} satisfies the two assumptions of [DW20, below (2)]
STATEMENT_SOURCE: source/paper.txt#app-B@L3353-L3354
PROOF_SOURCE: source/paper.txt#app-B@L3353-L3354
CONTRACT_ID: C.lem.3.11.cone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K the open right half-plane
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: K satisfies the cone assumptions of [DW20, below (2)] ("clearly")
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw20-thm2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw20-thm2 | source/paper.txt#app-B@L3347-L3354 | assumptions listed below (2) of [DW20]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Also paper.txt:L1829-1837 (open cone, closed half-plane for the limit).

NODE: eq:B.1
KIND: display
TITLE: Linear transformation T(a,b) = (a/sigma_L, (b/sigma_R - rho a/sigma_L)/sqrt(1 - rho^2)), (B.1)
STATEMENT_SOURCE: source/paper.txt#app-B@L3356-L3360
PROOF_SOURCE: -
CONTRACT_ID: C.eq.B.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sigma_L, sigma_R > 0, |rho| < 1
SOURCE_QUANTIFIERS: (a,b) in R^2
SOURCE_CONCLUSION: T: R^2 -> R^2, (a,b) -> (a/sigma_L, (1/sqrt(1-rho^2)) (b/sigma_R - rho a/sigma_L))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9#rho, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3356-L3360 |  restricted to rho restricted to < 1 needed to divide by sqrt(1 - rho^2) (S3-P7)
EDGE: eq:1.9 | source/paper.txt#app-B@L3356-L3360 | sigma_L, sigma_R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo-free after PDF check p.52. S3-P7: needs (1.3) via |rho| < 1.

NODE: lem:3.11#T-normalized
KIND: step
TITLE: T(Z) has i.i.d. steps of zero mean and identity covariance
STATEMENT_SOURCE: source/paper.txt#app-B@L3361-L3362
PROOF_SOURCE: source/paper.txt#app-B@L3361-L3362
CONTRACT_ID: C.lem.3.11.T-normalized
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the walk T(Z) has i.i.d. steps with zero mean and identity covariance matrix
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.1, eq:1.9, eq:1.9#rho
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.1 | source/paper.txt#app-B@L3361-L3362 | definition of T
EDGE: eq:1.9 | source/paper.txt#app-B@L3361-L3362 | zero mean, finite variances
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3361-L3362 | correlation rho used to decorrelate
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Routine covariance calculation.

NODE: lem:3.11#p-equals-1
KIND: step
TITLE: The cone exponent of the half-plane is p = 1
STATEMENT_SOURCE: source/paper.txt#app-B@L3365-L3372
PROOF_SOURCE: source/paper.txt#app-B@L3365-L3372
CONTRACT_ID: C.lem.3.11.p1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K open right half-plane
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: p = 1, where P[tau^bm_z > t] ~ c t^{-p/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw15, ext:reflection-principle
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw15 | source/paper.txt#app-B@L3365-L3369 | [DW15, (1)] characterization of p
EDGE: ext:reflection-principle | source/paper.txt#app-B@L3369-L3372 | exit time of 1d BM, [MP10, Theorem 2.35]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Reduction to 1d: the exit time depends only on the first coordinate.

NODE: lem:3.11#moment-assumption
KIND: step
TITLE: The moment assumption of [DW20] holds: finite alpha-moments for some alpha > 2
STATEMENT_SOURCE: source/paper.txt#app-B@L3372-L3374
PROOF_SOURCE: source/paper.txt#app-B@L3372-L3374
CONTRACT_ID: C.lem.3.11.moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the steps of T(Z) have finite alpha-moment for some alpha > 2 (p = 1 < 2 requires alpha > 2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#p-equals-1, eq:1.9, lem:3.11#T-normalized, ext:dw20-thm2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#p-equals-1 | source/paper.txt#app-B@L3372-L3373 | p < 2
EDGE: eq:1.9 | source/paper.txt#app-B@L3373-L3374 | (2+eta)-moments
EDGE: lem:3.11#T-normalized | source/paper.txt#app-B@L3372-L3374 | steps of T(Z)
EDGE: ext:dw20-thm2 | source/paper.txt#app-B@L3372-L3373 | moment assumption of [DW20, above (2)]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.11#start-in-Kplus
KIND: step
TITLE: (1/sigma_L, 0) belongs to K+
STATEMENT_SOURCE: source/paper.txt#app-B@L3374-L3381
PROOF_SOURCE: source/paper.txt#app-B@L3374-L3381
CONTRACT_ID: C.lem.3.11.Kplus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K open right half-plane
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: x = (1/sigma_L, 0) in K+ ([DW20, above Theorem 1], [DW15, above Theorem 1])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw15, def:Weights.nu, ext:dw20-thm2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw15 | source/paper.txt#app-B@L3376-L3380 | definition of K+ via D_{R,gamma}
EDGE: def:Weights.nu | source/paper.txt#app-B@L3377-L3380 | step (1,-1) has positive probability, so T(1,-1) steps keep the walk in K
EDGE: ext:dw20-thm2 | source/paper.txt#app-B@L3374-L3376 | statement requiring x in K+
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:B.2
KIND: display
TITLE: U(x) = C V(((x+1)/sigma_L, y)), (B.2)
STATEMENT_SOURCE: source/paper.txt#app-B@L3403-L3405
PROOF_SOURCE: source/paper.txt#app-B@L3403-L3445
CONTRACT_ID: C.eq.B.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0, y in R
SOURCE_QUANTIFIERS: (x,y)
SOURCE_CONCLUSION: there is a constant C = C(Omega) > 0 with U(x) = C V(((x+1)/sigma_L, y)) for every (x,y) in Z>=0 x R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#U-eq-ladder-Wald, eq:B.6, ext:dw15
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#U-eq-ladder-Wald | source/paper.txt#app-B@L3412-L3445 | reduction to U(x) = -C E_0[L(tau-bar^x)]
EDGE: eq:B.6 | source/paper.txt#app-B@L3426-L3436 | V in terms of the exit time
EDGE: ext:dw15 | source/paper.txt#app-B@L3403-L3406 | V of [DW15, (5)]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:B.3
KIND: definition
TITLE: Exit time tau_x := inf{n >= 1 : x + L(n) <= 0}, (B.3)
STATEMENT_SOURCE: source/paper.txt#app-B@L3408-L3410
PROOF_SOURCE: -
CONTRACT_ID: C.eq.B.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=1
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: tau_x = inf{n >= 1 : x + L(n) <= 0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition.

NODE: eq:B.4
KIND: display
TITLE: V((x+1)/sigma_L, y) = -(1/sigma_L) E_0[L(tau_{x+1})], (B.4)
STATEMENT_SOURCE: source/paper.txt#app-B@L3411-L3420
PROOF_SOURCE: source/paper.txt#app-B@L3411-L3420
CONTRACT_ID: C.eq.B.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K open right half-plane
SOURCE_QUANTIFIERS: (x,y) in Z>=0 x R
SOURCE_CONCLUSION: V((x+1)/sigma_L, y) = (1/sigma_L)(x+1 - E_0[x+1+L(tau_{x+1})]) = -(1/sigma_L) E_0[L(tau_{x+1})]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw15, eq:B.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw15 | source/paper.txt#app-B@L3411-L3414 | [DW15, Section 2.4] formula for V in a half-plane
EDGE: eq:B.3 | source/paper.txt#app-B@L3414-L3418 | exit time tau_{x+1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:B.5
KIND: definition
TITLE: Exit time tau-bar^x := inf{n >= 1 : x + L(n) < 0}, (B.5)
STATEMENT_SOURCE: source/paper.txt#app-B@L3421-L3423
PROOF_SOURCE: -
CONTRACT_ID: C.eq.B.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: tau-bar^x = inf{n >= 1 : x + L(n) < 0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition (strict exit, to match the strict ladder process).

NODE: eq:B.6
KIND: display
TITLE: sigma_L V((x+1)/sigma_L, y) = -E_0[L(tau_{x+1})] = -E_0[L(tau-bar^x)], (B.6)
STATEMENT_SOURCE: source/paper.txt#app-B@L3426-L3436
PROOF_SOURCE: source/paper.txt#app-B@L3426-L3436
CONTRACT_ID: C.eq.B.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0
SOURCE_QUANTIFIERS: (x,y)
SOURCE_CONCLUSION: sigma_L V((x+1)/sigma_L, y) = -E_0[L(tau_{x+1})] = -E_0[L(tau-bar^x)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.4, eq:B.3, eq:B.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.4 | source/paper.txt#app-B@L3426-L3430 | (B.4)
EDGE: eq:B.3 | source/paper.txt#app-B@L3426-L3432 | tau_{x+1}
EDGE: eq:B.5 | source/paper.txt#app-B@L3426-L3432 | tau-bar^x: exit from (0,infinity) of x+1+L equals first time x+L < 0 on integers
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Integer-valued walk: {x+1+L(n) <= 0} = {x+L(n) < 0}.

NODE: eq:B.7
KIND: definition
TITLE: eta_x := inf{k >= 0 : H_k > x}, (B.7)
STATEMENT_SOURCE: source/paper.txt#app-B@L3439-L3441
PROOF_SOURCE: -
CONTRACT_ID: C.eq.B.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: eta_x = inf{k >= 0 : H_k > x}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: def:ladderH | source/paper.txt#app-B@L3439-L3441 | H_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition.

NODE: eq:B.8
KIND: display
TITLE: U(x) = sum_k P_0[H_k <= x] = sum_k P_0[eta_x > k] = E_0[eta_x], (B.8)
STATEMENT_SOURCE: source/paper.txt#app-B@L3442-L3447
PROOF_SOURCE: source/paper.txt#app-B@L3442-L3447
CONTRACT_ID: C.eq.B.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: U(x) = E_0[eta_x]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.U, eq:B.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.U | source/paper.txt#app-B@L3442-L3445 | (3.2)
EDGE: eq:B.7 | source/paper.txt#app-B@L3442-L3445 | {H_k <= x} = {eta_x > k} (H increasing)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.11#tau-eta
KIND: step
TITLE: tau-bar^x = T_{eta_x} and -L(tau-bar^x) = H_{eta_x}
STATEMENT_SOURCE: source/paper.txt#app-B@L3447-L3450
PROOF_SOURCE: source/paper.txt#app-B@L3447-L3450
CONTRACT_ID: C.lem.3.11.tau-eta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: tau-bar^x = T_{eta_x} and -L(tau-bar^x) = H_{eta_x}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:ladderH, eq:B.5, eq:B.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:ladderH | source/paper.txt#app-B@L3447-L3449 | ladder epochs/heights
EDGE: eq:B.5 | source/paper.txt#app-B@L3447-L3449 | tau-bar^x
EDGE: eq:B.7 | source/paper.txt#app-B@L3447-L3449 | eta_x
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "It also follows from the definitions".

NODE: eq:B.9
KIND: display
TITLE: Wald: -E_0[L(tau-bar^x)] = E_0[H_{eta_x}] = E_0[eta_x] E_0[H_1], (B.9)
STATEMENT_SOURCE: source/paper.txt#app-B@L3450-L3457
PROOF_SOURCE: source/paper.txt#app-B@L3450-L3457
CONTRACT_ID: C.eq.B.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in Z>=0; (1.9)
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: -E_0[L(tau-bar^x)] = E_0[H_{eta_x}] = E_0[eta_x] E_0[H_1]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#tau-eta, ext:fel71-wiener-hopf, ext:wald, eq:B.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#tau-eta | source/paper.txt#app-B@L3447-L3450 | tau-bar^x = T_{eta_x}
EDGE: ext:fel71-wiener-hopf | source/paper.txt#app-B@L3450-L3453 | E_0[H_1] < infinity, [Fel71, XVIII.5]
EDGE: ext:wald | source/paper.txt#app-B@L3453-L3457 | Wald's identity at eta_x (a stopping time of the ladder sequence with E[eta_x] = U(x) finite)
EDGE: eq:B.8 | source/paper.txt#app-B@L3453-L3457 | E_0[eta_x] = U(x) < infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 check: eta_x <= x+1 so the stopping time has finite mean.

NODE: lem:3.11#U-eq-ladder-Wald
KIND: step
TITLE: U(x) = -C E_0[L(tau-bar^x)] with C = 1/E_0[H_1]
STATEMENT_SOURCE: source/paper.txt#app-B@L3412-L3457
PROOF_SOURCE: source/paper.txt#app-B@L3412-L3457
CONTRACT_ID: C.lem.3.11.U-eq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9); x in Z>=0
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: U(x) = -C E_0[L(tau-bar^x)] for every x in Z>=0, with C = C(Omega) = 1/E_0[H_1] > 0, which by (B.6) is (B.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.8, eq:B.9, eq:B.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.8 | source/paper.txt#app-B@L3445-L3447 | U(x) = E_0[eta_x]
EDGE: eq:B.9 | source/paper.txt#app-B@L3453-L3457 | -E_0[L(tau-bar^x)] = E_0[eta_x] E_0[H_1]
EDGE: eq:B.6 | source/paper.txt#app-B@L3430-L3436 | "it suffices to prove U(x) = -C E_0[L(tau-bar^x)]"
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Combining this with (B.8) then yields the claim below (B.6)".

NODE: lem:3.11#law-identification
KIND: step
TITLE: The law of (1/sigma_L,0) + T(Z-hat) under P-hat_(0,0) is [DW15]'s P^(V)_(1/sigma_L,0)
STATEMENT_SOURCE: source/paper.txt#app-B@L3378-L3402
PROOF_SOURCE: source/paper.txt#app-B@L3378-L3402
CONTRACT_ID: C.lem.3.11.law-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h-transform definitions; (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: under P-hat_(0,0), the law of (1/sigma_L,0) + T(Z-hat) equals P-hat^(V)_{(1/sigma_L,0)} of [DW15, above Theorem 3]: both are h-transforms of the free walk, with U resp. V((x+1)/sigma_L, y), which agree up to the constant C by (B.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.2, def:IsQuadrantLaw, ext:dw15, ext:dw20-thm2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.2 | source/paper.txt#app-B@L3386-L3406 | U(x) = C V(((x+1)/sigma_L, y)): the harmonic functions agree up to a constant
EDGE: def:IsQuadrantLaw | source/paper.txt#app-B@L3384-L3388 | law of Z-hat as the h-transform (3.3)-(3.4) with U
EDGE: ext:dw15 | source/paper.txt#app-B@L3378-L3388 | definition of P^(V) and V [DW15, above Thm 3, (5)]; V = 0 outside K
EDGE: ext:dw20-thm2 | source/paper.txt#app-B@L3378-L3382 | [DW20, Thm 2] is stated for P^(V)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The scaling T multiplies the first coordinate by a constant, so h-transform by U on L becomes h-transform by U on T(Z)_1 (L1384-1388).

NODE: lem:3.11#start-shift
KIND: step
TITLE: The deterministic shift (1/sigma_L, 0) is negligible after n^{-1/2} scaling
STATEMENT_SOURCE: source/paper.txt#app-B@L3456-L3462
PROOF_SOURCE: source/paper.txt#app-B@L3456-L3462
CONTRACT_ID: C.lem.3.11.start-shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: n^{-1/2}((1/sigma_L,0) + T(Z-hat)([tn])) and n^{-1/2} T(Z-hat)([tn]) differ by O(n^{-1/2}) uniformly in t, so converge to the same limit
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#law-identification
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#law-identification | source/paper.txt#app-B@L3456-L3460 | the shifted law is P^(V)_x
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor observation (not an S3 finding): the paper writes "[DW20, Theorem 2] implies that under P-hat_(0,0), T(Z-hat([tn]))/sqrt n converges" dropping the starting shift x = (1/sigma_L,0) without comment (L1456-1459).

NODE: lem:3.11#apply-dw20
KIND: application
TITLE: Application of [DW20, Theorem 2]: T(Z-hat([tn]))/sqrt n -> BM conditioned to stay in the closed half-plane
STATEMENT_SOURCE: source/paper.txt#app-B@L3456-L3462
PROOF_SOURCE: source/paper.txt#app-B@L3456-L3462
CONTRACT_ID: C.lem.3.11.apply-dw20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: cone K, x = (1/sigma_L, 0) in K+; (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: under P-hat_(0,0), T(Z-hat([tn]))/sqrt n converges weakly (uniform convergence on compacts of [0,infinity)) to Brownian motion conditioned to stay in {a >= 0}, with law [DW20, (3)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw20-thm2, lem:3.11#cone-assumptions, lem:3.11#T-normalized, lem:3.11#moment-assumption, lem:3.11#start-in-Kplus, lem:3.11#law-identification, lem:3.11#start-shift
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw20-thm2 | source/paper.txt#app-B@L3456-L3462 | the invariance principle
EDGE: lem:3.11#cone-assumptions | source/paper.txt#app-B@L3353-L3355 | cone assumptions
EDGE: lem:3.11#T-normalized | source/paper.txt#app-B@L3361-L3363 | normalisation of the steps
EDGE: lem:3.11#moment-assumption | source/paper.txt#app-B@L3372-L3374 | moment assumption
EDGE: lem:3.11#start-in-Kplus | source/paper.txt#app-B@L3374-L3380 | x in K+
EDGE: lem:3.11#law-identification | source/paper.txt#app-B@L3378-L3402 | identification of P-hat with P^(V)
EDGE: lem:3.11#start-shift | source/paper.txt#app-B@L3456-L3462 | removal of the starting point
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premises of [DW20, Theorem 2] are discharged by the listed steps.

NODE: lem:3.11#limit-description
KIND: step
TITLE: The limit is (A,B), A a 3d Bessel process and B an independent standard 1d Brownian motion
STATEMENT_SOURCE: source/paper.txt#app-B@L3462-L3468
PROOF_SOURCE: source/paper.txt#app-B@L3462-L3468
CONTRACT_ID: C.lem.3.11.limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the BM conditioned to stay in the closed right half-plane equals (A,B) with A BES(3) and B an independent standard 1d BM (the setting is essentially one-dimensional)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#apply-dw20, ext:bessel3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#apply-dw20 | source/paper.txt#app-B@L3458-L3463 | the conditioned limit
EDGE: ext:bessel3 | source/paper.txt#app-B@L3466-L3469 | [RY99, p. 252]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:B.10
KIND: display
TITLE: T'(a,b) = (a, rho a + sqrt(1 - rho^2) b), (B.10)
STATEMENT_SOURCE: source/paper.txt#app-B@L3470-L3474
PROOF_SOURCE: -
CONTRACT_ID: C.eq.B.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |rho| < 1
SOURCE_QUANTIFIERS: (a,b)
SOURCE_CONCLUSION: T'(a,b) = (a, rho a + sqrt(1 - rho^2) b); T' o T(L,R) = (L/sigma_L, R/sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.1, eq:1.9#rho
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.1 | source/paper.txt#app-B@L3470-L3474 | T' inverts the decorrelation T up to the standardization
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3470-L3474 | rho
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.11#apply-T-prime
KIND: step
TITLE: Apply T' to the convergence of T(Z-hat([tn]))/sqrt n to obtain the stated limit
STATEMENT_SOURCE: source/paper.txt#app-B@L3470-L3475
PROOF_SOURCE: source/paper.txt#app-B@L3470-L3475
CONTRACT_ID: C.lem.3.11.apply-Tprime
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: n^{-1/2}(L-hat([tn])/sigma_L, R-hat([tn])/sigma_R) = T'(T(Z-hat([tn])))/sqrt n -> (A, rho A + sqrt(1 - rho^2) B) in law (continuous mapping)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#limit-description, eq:B.10, eq:B.1, def:diffusiveWalk, def:conditionedLimitPath
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#limit-description | source/paper.txt#app-B@L3466-L3474 | limit (A,B)
EDGE: eq:B.10 | source/paper.txt#app-B@L3470-L3474 | T'
EDGE: eq:B.1 | source/paper.txt#app-B@L3470-L3474 | T
EDGE: def:diffusiveWalk | source/paper.txt#app-B@L3470-L3475 | the re-scaled walk
EDGE: def:conditionedLimitPath | source/paper.txt#app-B@L3470-L3475 | the limit path
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Continuous mapping theorem for the linear map T' (uniform topology on compacts).

NODE: lem:3.11
KIND: theorem
TITLE: Invariance principle for the conditioned walk Z-hat (Lemma 3.11)
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1812-L1820
PROOF_SOURCE: source/paper.txt#app-B@L3347-L3475
CONTRACT_ID: paper.lemma_3_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step distribution nu of Z satisfies (1.9) (and (1.3): S3-P7)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: under P-hat_(0,0), {n^{-1/2}(L-hat([tn])/sigma_L, R-hat([tn])/sigma_R)}_{t >= 0} converges in law, in the topology of uniform convergence on compact subsets of [0,infinity), to (A, rho A + sqrt(1 - rho^2) B), A a 3d Bessel process, B an independent standard 1d BM; equivalently a 2d BM of correlation rho conditioned to stay in {a >= 0}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_3_11.lean
FROZEN_DECL: BipolarBusemann.lemma_3_11
FROZEN_ANCHOR_ID: thm.lemma_3_11.v1
FROZEN_ABI_SHA256: 6d56ced470ca36d7cae9e195f3f16ae61bd6031fe548c8edf2ffe83544251d41
DEPS: def:diffusiveWalk, def:conditionedLimitPath, def:IsQuadrantLaw, lem:3.11#apply-T-prime, eq:1.9#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:diffusiveWalk | source/paper.txt#lem-3.11@L1812-L1818 | the re-scaled walk
EDGE: def:conditionedLimitPath | source/paper.txt#lem-3.11@L1812-L1820 | the limit
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.11@L1812-L1814 | P-hat_(0,0)
EDGE: lem:3.11#apply-T-prime | source/paper.txt#app-B@L3470-L3475 | final conversion
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3353-L3360 |  restricted to rho restricted to < 1 (S3-P7)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root (R1). Proof at paper.txt:L1829-1837 (reduction to [DW20, Thm 2]) and App. B L3347-3477. S3-P7: needs |rho| < 1, i.e. (1.3). Not on the paper route to Prop 3.3 except through the BG25-Lemma-4.12 route of Lemma 3.12 (S3-Q3); ext:dw20-thm2 is the only external input.

NODE: def:quadA
KIND: definition
TITLE: Event A_n = {R-hat(n) <= R-hat(j) - 1 for 0 <= j <= n-1}, (3.5)
STATEMENT_SOURCE: source/paper.txt#eq-3.5@L1666-L1669
PROOF_SOURCE: -
CONTRACT_ID: paper.quadA
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: walk Z-hat
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: A_n = {R-hat(n) <= R-hat(j) - 1 for all 0 <= j <= n-1} (strict new running minimum of R-hat; whole space for n = 0)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/quadA.lean
FROZEN_DECL: BipolarBusemann.quadA
FROZEN_ANCHOR_ID: def.quadA.v1
FROZEN_ABI_SHA256: b81e3ab8719a819bbf8cbb125726a1f563cf9cab45d601b3b50f04b86bda1f36
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#eq-3.5@L1666-L1669 | walk with steps in I
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:quadB
KIND: definition
TITLE: Event B_n = {L-hat(j) >= L-hat(n) for all j >= n}, (3.5)
STATEMENT_SOURCE: source/paper.txt#eq-3.5@L1666-L1669
PROOF_SOURCE: -
CONTRACT_ID: paper.quadB
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: walk Z-hat
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: B_n = {L-hat(j) >= L-hat(n) for all j >= n}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/quadB.lean
FROZEN_DECL: BipolarBusemann.quadB
FROZEN_ANCHOR_ID: def.quadB.v1
FROZEN_ABI_SHA256: 933be65ede528dff5da08baabd416f32ff2f00b4a09cfe78a7b6ae10ddbe3903
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#eq-3.5@L1666-L1669 | walk with steps in I
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: bg25:eq4.3#Fn
KIND: definition
TITLE: F_n = A_n cap {L-hat(n) in [n^{1/2}/100, 100 n^{1/2}]}, (4.3)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2056-L2064
PROOF_SOURCE: -
CONTRACT_ID: bg25.eq4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: F_n = A_n cap {L-hat(n) in [(1/100) n^{1/2}, 100 n^{1/2}]}; in particular F_n subset A_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:quadA
ROUTES: -
ROUTE_FOR: -
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2056-L2062 | A_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: BG25 v2 numbering (4.3).

NODE: bg25:lem4.12#cond-Bn
KIND: step
TITLE: P-hat_(0,0)[B_n | F_n] >= n^{-1/2}/101 (4.4), with Lemma 3.10 (s = 0) in place of BG25 Lemma 4.10 and the factor c_U
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2066-L2092
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2066-L2092
CONTRACT_ID: bg25.lem4.12.cond-Bn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n large
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: P-hat_(0,0)[B_n | F_n] >= c n^{-1/2} for a constant c > 0 (BG25 has c = 1/101; here an extra factor c_U is lost because U(x) ~ c_U x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.3#Fn, eq:3.3#markov-property, eq:3.9, lem:3.9, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.3#Fn | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2066-L2070 | F_n
EDGE: eq:3.3#markov-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2072-L2076 | Markov property at time n: the future is P-hat_{Z-hat(n)}
EDGE: eq:3.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2076-L2084 | P-hat_z[B_n restricted to Z-hat restricted to [0,n]] = 1/U(L-hat(n)) from (3.9)
EDGE: lem:3.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2084-L2092 | 1/U(x) >= c/x for large x (extra factor c_U, paper.txt:L1846-1850)
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2066-L2070 | B_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change (a) of paper.txt:L1846-1850: s = 0 case of [BG25, Lemma 4.10] replaced by Lemma 3.10 ((3.9)); change (c): extra factor c_U when deducing the counterpart of (4.4). S3-P6: with U(x) <= x+1 no c_U is needed.

NODE: bg25:lem4.12#EN-prob
KIND: step
TITLE: There is a universal p in (0,1) with P-hat_(0,0)[E_N] >= p for N >= 100
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2092-L2118
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2092-L2118
CONTRACT_ID: bg25.lem4.12.EN-prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_N = {L-hat(n) in [n^{1/2}/100, 100 n^{1/2}] for n in [N/2,N]; min_{[0,N/2]} R-hat >= -N^{1/2}; R-hat(N) <= -2 N^{1/2}}
SOURCE_QUANTIFIERS: N >= 100
SOURCE_CONCLUSION: P-hat_(0,0)[E_N] >= p, p universal in (0,1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11, eq:1.9#rho
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2108-L2116 | replaces BG25 Lemma 4.11: the limit has positive probability within eps of every continuous f from (0,0) (support of (A, rho A + sqrt(1-rho^2) B))
EDGE: eq:1.9#rho | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2108-L2116 |  restricted to rho restricted to < 1 so that B is not degenerate (S3-P7/P8)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P8 (the literal BG25 route needs P-hat[E_N] > 0 for each N >= 100 ("decrease p for finitely many small N") and a support theorem for the limit, neither stated). Moot under route-direct.

NODE: bg25:lem4.12#EN-implies-Fn
KIND: step
TITLE: On E_N, F_n holds at >= N^{1/2} integers n in [N/2,N]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2112-L2120
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2112-L2120
CONTRACT_ID: bg25.lem4.12.EN-Fn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_N; R-hat downward skip-free (increments >= -1)
SOURCE_QUANTIFIERS: N >= 100
SOURCE_CONCLUSION: if E_N occurs there are at least N^{1/2} times n in [N/2,N] at which R-hat attains a running minimum, and F_n occurs at each
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Step, bg25:eq4.3#Fn, def:quadA
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2112-L2114 | R-hat has increments >= -1 (a = 1 iff (a,b) = (1,-1), b >= -1): downward skip-free, so each new level -k is a strict minimum time (paper change (1), L1872-1879)
EDGE: bg25:eq4.3#Fn | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2114-L2119 | F_n contains A_n and the L-hat window of E_N
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2112-L2114 | A_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:eq4.5#lower-bound
KIND: display
TITLE: p N^{1/2} <= P[E_N] N^{1/2} <= E[sum_{n=ceil(N/2)}^N 1_{F_n}] = sum P[F_n], (4.5)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2118-L2124
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2118-L2124
CONTRACT_ID: bg25.eq4.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 100
SOURCE_QUANTIFIERS: N
SOURCE_CONCLUSION: p N^{1/2} <= sum_{n=ceil(N/2)}^{N} P-hat_(0,0)[F_n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.12#EN-prob, bg25:lem4.12#EN-implies-Fn
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.12#EN-prob | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2118-L2122 | P[E_N] >= p
EDGE: bg25:lem4.12#EN-implies-Fn | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2118-L2124 | N^{1/2} indicators on E_N
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.12#dyadic-sum
KIND: step
TITLE: c <= sum_{n=ceil(N/2)}^N P[A_n cap B_n] for N >= 100; summing over N = 2^k diverges
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2124-L2140
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2124-L2140
CONTRACT_ID: bg25.lem4.12.dyadic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 100
SOURCE_QUANTIFIERS: N
SOURCE_CONCLUSION: there is c > 0 with c <= sum_{n=ceil(N/2)}^N P-hat_(0,0)[A_n cap B_n]; applying with N = 2^k and summing over k gives sum_n P[A_n cap B_n] = infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.12#cond-Bn, bg25:eq4.5#lower-bound, bg25:eq4.3#Fn
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.12#cond-Bn | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2124-L2132 | P[B_n restricted to F_n] >= c n^{-1/2}
EDGE: bg25:eq4.5#lower-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2124-L2132 | sum P[F_n] >= p N^{1/2}
EDGE: bg25:eq4.3#Fn | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2132-L2134 | F_n subset A_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Dyadic summation, routine; n = 0 term trivially contributes.

NODE: lem:3.12#route-paper
KIND: route
TITLE: Lemma 3.12 via [BG25, Lemma 4.12] with Lemmas 3.9-3.11
STATEMENT_SOURCE: source/paper.txt#lem-3.12-proof@L1846-L1851
PROOF_SOURCE: source/paper.txt#lem-3.12-proof@L1846-L1851
CONTRACT_ID: C.lem.3.12.route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sum_{n >= 0} P-hat_(0,0)[A_n cap B_n] = infinity, from the verbatim proof of BG25 Lemma 4.12 with the three replacements
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.12#dyadic-sum, lem:3.10, lem:3.11, lem:3.9
ROUTES: -
ROUTE_FOR: lem:3.12
EDGE: bg25:lem4.12#dyadic-sum | source/paper.txt#lem-3.12-proof@L1846-L1851 | the BG25 proof, with Lemma 3.10 for the s = 0 case of [BG25, Lemma 4.10], Lemma 3.11 for [BG25, Lemma 4.11], factor c_U from Lemma 3.9
EDGE: lem:3.10 | source/paper.txt#lem-3.12-proof@L1846-L1848 | replaces the s = 0 case of [BG25, Lemma 4.10]
EDGE: lem:3.11 | source/paper.txt#lem-3.12-proof@L1847-L1848 | replaces [BG25, Lemma 4.11]
EDGE: lem:3.9 | source/paper.txt#lem-3.12-proof@L1848-L1850 | extra factor c_U in the counterparts of [BG25, (4.4)]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper route (spec §3). S3-P8: needs |rho| < 1 and P[E_N] > 0 for each N >= 100.

NODE: lem:3.12#route-direct
KIND: route
TITLE: Lemma 3.12 by the direct route (exact h-transform identities, persistence bound, Doob, truncated 4th moment) (adopted re-route, ERRATA AUTO-10)
STATEMENT_SOURCE: source/paper.txt#lem-3.12@L1839-L1845
PROOF_SOURCE: review/plans/fluctuation-design.md#part-III-lemma-3.12@L121-L152
CONTRACT_ID: C.lem.3.12.route-direct
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sum_{n >= 0} P-hat_(0,0)[A_n cap B_n] = infinity, not passing through Lemma 3.11 or the BG25 support theorem
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQuadrantLaw, eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, def:quadA, def:quadB, def:Weights.nu, eq:1.9, ext:doob-lp-maximal, eq:2.10
ROUTES: -
ROUTE_FOR: lem:3.12
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.12@L1839-L1845 | law of Z-hat
EDGE: eq:3.4 | source/paper.txt#lem-3.12@L1839-L1845 | occupation/weighting identities
EDGE: eq:3.9 | source/paper.txt#lem-3.12@L1839-L1845 | P[B_n restricted to past] = 1/U(L-hat(n))
EDGE: lem:3.10 | source/paper.txt#lem-3.12@L1839-L1845 | general s
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.12@L1839-L1845 | 1/U(x) >= 1/(x+1): no c_U needed (S3-P6)
EDGE: def:quadA | source/paper.txt#lem-3.12@L1839-L1845 | A_n
EDGE: def:quadB | source/paper.txt#lem-3.12@L1839-L1845 | B_n
EDGE: def:Weights.nu | source/paper.txt#lem-3.12@L1839-L1845 | moments and non-degeneracy (1.3)-(1.5)
EDGE: eq:1.9 | source/paper.txt#lem-3.12@L1839-L1845 | zero mean, (2+eta)-moments
EDGE: ext:doob-lp-maximal | source/paper.txt#lem-3.12@L1839-L1845 | Doob inequality in the submartingale step
EDGE: eq:2.10 | source/paper.txt#lem-3.12@L1839-L1845 | oscillation of the free walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10: only the top-level inputs are modelled. No SOURCE_GAP recorded for this route. PROOF_SOURCE is the pinned re-route record (CORPUS, AUTO-16).

NODE: lem:3.12
KIND: lemma
TITLE: Divergence of sum_n P-hat_(0,0)[A_n cap B_n] (Lemma 3.12)
STATEMENT_SOURCE: source/paper.txt#lem-3.12@L1839-L1845
PROOF_SOURCE: source/paper.txt#lem-3.12-proof@L1846-L1851
CONTRACT_ID: C.lem.3.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); (1.9); A_n, B_n as in (3.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sum_{n=0}^{infinity} P-hat_(0,0)[A_n cap B_n] = infinity (3.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:3.12#route-paper, lem:3.12#route-direct
ROUTE_FOR: -
EDGE: lem:3.12#route-paper | source/paper.txt#lem-3.12-proof@L1846-L1851 | paper route via [BG25, Lemma 4.12]
EDGE: lem:3.12#route-direct | source/paper.txt#lem-3.12@L1839-L1845 | direct route (AUTO-10)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not frozen. Two routes (spec §3). Sum starts at n = 0 (term is 1). Consumer: bg25:prop4.3#expectation-infinite.

NODE: def:IsQMostGeodesic
KIND: definition
TITLE: Leftmost/rightmost XDP geodesic in the quadrant map from x to infinity (Definition 3.5)
STATEMENT_SOURCE: source/paper.txt#def-3.5@L1586-L1593
PROOF_SOURCE: -
CONTRACT_ID: paper.IsQMostGeodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m an infinite planar map with acyclic orientation; x a vertex; XDP in {LDP,SDP}
SOURCE_QUANTIFIERS: x, then p
SOURCE_CONCLUSION: p : Z>=1 -> E(m) is a directed path from x with every p|[a,b] (1 <= a <= b < infinity) a longest (LDP) or shortest (SDP) directed path between its endpoints; p is the leftmost (rightmost) one if every other XDP geodesic from x to infinity lies weakly to the right (left) of p (inside the submap right (left) of p and left (right) of the rightmost (leftmost) directed path from x)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/IsQMostGeodesic.lean
FROZEN_DECL: BipolarBusemann.IsQMostGeodesic
FROZEN_ANCHOR_ID: def.IsQMostGeodesic.v1
FROZEN_ABI_SHA256: f390d0dc488286258bd98674fbd98d529f40048e5441b288a4a42d4efd0971a7
DEPS: def:XDPKind.dist, def:HalfPlane, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#def-3.5@L1586-L1593 | LDP/SDP length of path segments
EDGE: def:HalfPlane | source/paper.txt#def-3.5@L1586-L1593 | the infinite map is the quadrant map (walk-built)
EDGE: def:3.1 | source/paper.txt#def-3.5@L1586-L1593 | quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor, instantiated at the quadrant map (the source states it for a general infinite acyclic map).

NODE: def:3.5#unique-if-exists
KIND: claim
TITLE: If the leftmost XDP geodesic from x exists it is unique; the leftmost and rightmost directed paths from x exist
STATEMENT_SOURCE: source/paper.txt#def-3.5@L1595-L1598
PROOF_SOURCE: source/paper.txt#def-3.5@L1595-L1598
CONTRACT_ID: C.def.3.5.unique
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m infinite planar map with acyclic orientation; x in V(m)
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: the leftmost XDP geodesic from x to infinity, if it exists, is unique; the leftmost and rightmost directed paths in m from x to infinity both exist; same for rightmost
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#def-3.5@L1595-L1598 | "weakly to the right" is antisymmetric on geodesics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: "It is clear" in the source; existence of directed paths to infinity requires no sink (def:3.1#no-missing-edges-source-sink) in the quadrant map. The uniqueness half is consumed by Lemma 3.6.

NODE: bg25:lem4.6#Tm-cutvertices
KIND: step
TITLE: T_m < infinity a.s.; lambda-hat_{T_m}^- is the m-th cut vertex
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2174-L2178
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2174-L2178
CONTRACT_ID: bg25.lem4.6.Tm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z-hat under P-hat_(0,0)
SOURCE_QUANTIFIERS: m in N
SOURCE_CONCLUSION: T_m finite a.s. for all m, and lambda-hat_{T_m}^- is the m-th cut vertex of M-hat
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.3, bg25:lem4.9#Tm-def, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2175-L2178 | replaces BG25 Proposition 4.3: T_m < infinity
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2174-L2175 | T_m as in Lemma 4.9
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2174-L2176 | cut vertices via A_n cap B_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change (paper.txt:L1856-1860): [BG25, Proposition 4.3] replaced by Proposition 3.3.

NODE: bg25:lem4.6#path-visits-cut
KIND: step
TITLE: Every vertex x has an infinite rightmost directed path from x, which visits a cut vertex
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2179-L2182
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2179-L2182
CONTRACT_ID: bg25.lem4.6.path-visits-cut
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x a vertex of M-hat
SOURCE_QUANTIFIERS: x in V(M-hat)
SOURCE_CONCLUSION: the infinite rightmost directed path from x in M-hat exists and visits some cut vertex; m_0 = smallest m for which it visits lambda-hat_{T_m}^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1#no-missing-edges-source-sink, def:3.2#separating, bg25:lem4.6#Tm-cutvertices
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#no-missing-edges-source-sink | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2179-L2180 | every vertex has an outgoing edge (no sink, no missing edges) so an infinite directed path exists
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2180-L2182 | a path to infinity must cross a separating cut vertex
EDGE: bg25:lem4.6#Tm-cutvertices | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2181-L2182 | cut vertices lambda-hat_{T_m}^-
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q2 (consumes the remark's "no missing edges, no sink" claims, i.e. S3-P3); the assertion "this path has to visit a cut vertex" is not argued in BG25 or the paper.

NODE: bg25:lem4.6#finite-geodesics
KIND: step
TITLE: For m >= m_0 the leftmost XDP geodesic P-hat_m from x to lambda-hat_{T_m}^- exists and is unique (Def 2.16 for BG25 Def 3.13)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2182-L2184
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2182-L2184
CONTRACT_ID: bg25.lem4.6.finite-geodesics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= m_0
SOURCE_QUANTIFIERS: m
SOURCE_CONCLUSION: the leftmost XDP geodesic P-hat_m from x to lambda-hat_{T_m}^- exists and is unique
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsLeftmostGeodesic, def:2.16#unique-extreme, bg25:lem4.6#path-visits-cut, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsLeftmostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2182-L2184 | Definition 2.16 replaces BG25 Definition 3.13 (paper.txt:L1856-1860)
EDGE: def:2.16#unique-extreme | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2182-L2184 | uniqueness of the leftmost geodesic
EDGE: bg25:lem4.6#path-visits-cut | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2181-L2183 | m_0
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2182-L2184 | the sub-map between the endpoints is a finite bipolar map (second statement)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P9 / S3 table (Definition 2.16 is meaningful only from the source to the sink of a bipolar map; here x is an arbitrary vertex, so the finite sub-map "between" x and lambda-hat_{T_m}^- must be taken as the geodesic problem in the finite stage; not spelled out).

NODE: bg25:lem4.6#consistency
KIND: step
TITLE: For m' >= m >= m_0, P-hat_{m'} visits lambda-hat_{T_m}^- and its initial portion equals P-hat_m
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2184-L2188
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2184-L2188
CONTRACT_ID: bg25.lem4.6.consistency
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m' >= m >= m_0
SOURCE_QUANTIFIERS: m, m'
SOURCE_CONCLUSION: P-hat_{m'} passes through lambda-hat_{T_m}^- (definition of a cut vertex) and the portion up to its first visit coincides with P-hat_m by uniqueness of leftmost geodesics between finite points
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.2#separating, bg25:lem4.6#finite-geodesics
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2184-L2186 | every path from x to lambda-hat_{T_m'}^- passes through the cut vertex lambda-hat_{T_m}^-
EDGE: bg25:lem4.6#finite-geodesics | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2186-L2188 | uniqueness of finite leftmost geodesics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Geodesic prefix property (a sub-path of a geodesic is a geodesic) is used silently, cf. S2-P12.

NODE: bg25:lem4.6#glue
KIND: step
TITLE: Define P-hat by coinciding with P-hat_m up to the first hit of lambda-hat_{T_m}^-: a leftmost XDP geodesic from x to infinity, unique
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2188-L2192
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2188-L2192
CONTRACT_ID: bg25.lem4.6.glue
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x vertex
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: P-hat is an infinite XDP geodesic from x (every finite sub-path is a geodesic); every other XDP geodesic from x to infinity lies weakly to its right; it is unique
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.6#consistency, def:IsQMostGeodesic, def:3.5#unique-if-exists
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.6#consistency | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2188-L2190 | P-hat_m are consistent
EDGE: def:IsQMostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2188-L2192 | Definition 3.5 geodesic and leftmost property
EDGE: def:3.5#unique-if-exists | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.6-proof@L2190-L2192 | uniqueness
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor observation (not in S3): the passage from "coincides with P-hat_m" to "every other infinite XDP geodesic lies weakly to the right of P-hat" (each other geodesic restricted to the finite stage lies right of P-hat_m, and exhaustion) is not written; BG25 only says uniqueness "since the leftmost XDP geodesic to lambda-hat_{T_m}^- is unique".

NODE: lem:3.6#rightmost-case
KIND: step
TITLE: Rightmost case: the same argument with leftmost replaced by rightmost
STATEMENT_SOURCE: source/paper.txt#lem-3.6-proof@L1858-L1860
PROOF_SOURCE: source/paper.txt#lem-3.6-proof@L1858-L1860
CONTRACT_ID: C.lem.3.6.rightmost
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x vertex
SOURCE_QUANTIFIERS: x
SOURCE_CONCLUSION: almost surely every vertex x has a unique rightmost XDP geodesic from x to infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.6#glue, def:IsRightmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.6#glue | source/paper.txt#lem-3.6-proof@L1858-L1860 | "verbatim argument still works after replacing every leftmost into rightmost"
EDGE: def:IsRightmostGeodesic | source/paper.txt#lem-3.6-proof@L1858-L1860 | finite rightmost geodesics from Definition 2.16
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split leftmost/rightmost.

NODE: lem:3.6
KIND: theorem
TITLE: Existence and uniqueness of leftmost/rightmost XDP geodesics from every vertex to infinity (Lemma 3.6)
STATEMENT_SOURCE: source/paper.txt#lem-3.6@L1599-L1603
PROOF_SOURCE: source/paper.txt#lem-3.6-proof@L1856-L1860
CONTRACT_ID: paper.lemma_3_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely; for each vertex x of M-hat
SOURCE_CONCLUSION: there is a unique leftmost XDP geodesic in M-hat from x to infinity; the same holds verbatim with rightmost
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_3_6.lean
FROZEN_DECL: BipolarBusemann.lemma_3_6
FROZEN_ANCHOR_ID: thm.lemma_3_6.v1
FROZEN_ABI_SHA256: 2cce03718e81578e87ef7bb47ad72220034514006fa10627de06dca0c3c489a2
DEPS: def:IsQMostGeodesic, prop:3.3, bg25:lem4.6#glue, lem:3.6#rightmost-case
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#lem-3.6@L1599-L1603 | geodesic notion
EDGE: prop:3.3 | source/paper.txt#lem-3.6-proof@L1856-L1857 | [BG25, Proposition 4.3] replaced by Proposition 3.3
EDGE: bg25:lem4.6#glue | source/paper.txt#lem-3.6-proof@L1856-L1858 | leftmost case, verbatim [BG25, proof of Lemma 4.6]
EDGE: lem:3.6#rightmost-case | source/paper.txt#lem-3.6-proof@L1858-L1860 | rightmost case
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Proof: [BG25, proof of Lemma 4.6] with Prop 3.3 for Prop 4.3 and Def 2.16 for BG25 Def 3.13 (L1856-1860).

NODE: def:qSideMap
KIND: definition
TITLE: Submaps M-hat^L and M-hat^R of the quadrant map to the left/right of the leftmost (rightmost) geodesic (Prop 3.7)
STATEMENT_SOURCE: source/paper.txt#prop-3.7@L1610-L1620
PROOF_SOURCE: -
CONTRACT_ID: paper.qSideMap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map; P-hat the leftmost (rightmost) XDP geodesic from lambda-hat_0^- to infinity
SOURCE_QUANTIFIERS: side in {left,right}
SOURCE_CONCLUSION: M-hat^L (resp. M-hat^R) is the submap of M-hat of vertices, edges and faces weakly to the left (right) of P-hat, including the vertices and edges of P-hat, as a rooted infinite map (LocalMap) rooted at the tail dart of the first edge of P-hat
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/qSideMap.lean
FROZEN_DECL: BipolarBusemann.qSideMap
FROZEN_ANCHOR_ID: def.qSideMap.v1
FROZEN_ABI_SHA256: 1ddbfb6551cb7597b66588d9e5a4149e2dfc8af7222a6b10899644fd496e9de5
DEPS: def:IsQMostGeodesic, def:LocalMap, def:HalfPlane
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#prop-3.7@L1610-L1615 | the geodesic P-hat
EDGE: def:LocalMap | source/paper.txt#prop-3.7@L1615-L1620 | carrier: random rooted maps up to isomorphism (S3-P11)
EDGE: def:HalfPlane | source/paper.txt#prop-3.7@L1615-L1620 | submaps of the walk-built map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (reads the objects of Lemma 4.5/Prop 3.7; `none` if undefined). Carrier fixed per S3-P11.

NODE: bg25:eq4.7
KIND: definition
TITLE: tau_k^R = min{n >= 0 : R-hat(n) = -k}, (4.7)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2211-L2216
PROOF_SOURCE: -
CONTRACT_ID: bg25.eq4.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 0; R-hat downward skip-free
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: tau_k^R = min{n in N_0 : R-hat(n) = -k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2211-L2216 | R-hat has increments >= -1, so each level -k is hit when R-hat first goes below -k+1 (well-defined, paper change (1))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (1) (L1872-1879).

NODE: prop:3.7#tauR-finite
KIND: step
TITLE: tau_k^R < infinity almost surely for all k
STATEMENT_SOURCE: source/paper.txt#prop-3.7-proof@L1872-L1882
PROOF_SOURCE: source/paper.txt#prop-3.7-proof@L1872-L1882
CONTRACT_ID: C.prop.3.7.tauR-finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant walk under P-hat_(0,0)
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: almost surely tau_k^R < infinity for every k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1#inf-R-minus-infty, def:Step, bg25:eq4.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#inf-R-minus-infty | source/paper.txt#prop-3.7-proof@L1874-L1879 | inf R-hat = -infinity
EDGE: def:Step | source/paper.txt#prop-3.7-proof@L1874-L1877 | skip-free from above: reaching below -k passes through -k
EDGE: bg25:eq4.7 | source/paper.txt#prop-3.7-proof@L1872-L1876 | tau_k^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P4 (the paper justifies finiteness by "R-hat has i.i.d. steps of zero mean and finite variance", which is false under P-hat: R-hat-steps are not i.i.d. (the hat is dropped); correct justification is the domination def:3.1#R-dominated or R-hat(T_m) <= -m at the cut times).

NODE: bg25:eq4.8
KIND: definition
TITLE: m_k = max{m : T_m <= tau_k^R} and the map M-hat(T_{m_k}), (4.8)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2236
PROOF_SOURCE: -
CONTRACT_ID: bg25.eq4.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in N_0
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: m_k = max{m in N_0 : T_m <= tau_k^R}; on {T_{m_k} > 0}, M-hat(T_{m_k}) = M-hat_{0,T_{m_k}-1} (a finite bipolar map with source lambda-hat_0^- and sink lambda-hat_{T_{m_k}}^-); on {T_{m_k} = 0} it is the single vertex
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9#Tm-def, bg25:eq4.7, prop:3.7#tauR-finite, prop:3.3, def:runSteps, def:3.8#notation
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2222 | T_m
EDGE: bg25:eq4.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2222 | tau_k^R
EDGE: prop:3.7#tauR-finite | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2222 | the maximum is over an a.s. finite set (T_m increasing, T_m <= tau_k^R < infinity)
EDGE: prop:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2222 | T_m < infinity so that m_k is determined
EDGE: def:runSteps | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2224-L2232 | KMSW image of Z-hat restricted to [0,T_{m_k}-1]
EDGE: def:3.8#notation | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2224-L2232 | M-hat_{0,n}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:eq4.8#mk-to-infinity
KIND: step
TITLE: m_k -> infinity almost surely as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2610-L2616
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2610-L2616
CONTRACT_ID: bg25.eq4.8.mk-infinity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: m_k -> infinity as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.3, prop:3.7#tauR-finite, bg25:eq4.8, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2611-L2614 | T_m < infinity for every m
EDGE: prop:3.7#tauR-finite | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2611-L2614 | tau_k^R finite
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2611-L2614 | definition of m_k
EDGE: def:Step | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2611-L2614 | tau_k^R >= k, so tau_k^R -> infinity (steps of R-hat >= -1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Hence (4.8) and tau_k^R -> infinity imply m_k -> infinity".

NODE: bg25:lem4.13#El-r
KIND: step
TITLE: The event E_{l,r}(k) = {Z-hat(T_{m_k}) = (l,-r)} equals {T_{m_k} = tau_r^R, L-hat(tau_r^R) = l} with three conditions
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2330
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2330
CONTRACT_ID: bg25.lem4.13.El-r
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in N; l, r >= 1 with r <= k
SOURCE_QUANTIFIERS: l, r
SOURCE_CONCLUSION: E_{l,r} is the event: L-hat(tau_r^R) = l; L-hat(j) >= l for j >= tau_r^R (i.e. B_{tau_r^R}, which makes tau_r^R = T_m for some m); there is no s in [r+1,k] with L-hat(n) >= L-hat(tau_s^R) for all n >= tau_s^R (so T_{m_k} = tau_r^R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.8, bg25:eq4.7, bg25:lem4.9#char, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2325 | definition of m_k
EDGE: bg25:eq4.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2325 | tau_r^R
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2310 | {T_m} subset {tau_k^R}: T_m are running minimum times
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2316-L2325 | B_{tau_r^R}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.13#markov-past-future
KIND: step
TITLE: Z-hat|[0,tau_r^R] is conditionally independent of Z-hat(.+tau_r^R)|[0,infinity) given Z-hat(tau_r^R)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2336
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2336
CONTRACT_ID: bg25.lem4.13.markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_r^R a stopping time; E_{l,r}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by the strong Markov property, on E_{l,r} the conditional law of Z-hat|[0,tau_r^R] given Z-hat(.+tau_r^R)|[0,infinity) equals its conditional law given only {L-hat(tau_r^R) = l}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-markov-walk, eq:3.3#markov-property, bg25:lem4.13#El-r
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-markov-walk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2330 | strong Markov at tau_r^R (stopping time of the walk)
EDGE: eq:3.3#markov-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2330 | Z-hat is Markov for the h-transformed law
EDGE: bg25:lem4.13#El-r | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2330 | the first item depends only on Z-hat(tau_r^R), the other two only on the future
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.13#walk-law
KIND: step
TITLE: Conditional law of Z-hat|[0,T_{m_k}]: free walk conditioned to first hit R x {R-hat(T)} at (L-hat(T), R-hat(T)) and stay in [0,infinity) x [R-hat(T),infinity)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2330-L2345
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2330-L2345
CONTRACT_ID: bg25.lem4.13.walk-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T_{m_k} > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: conditional on Z-hat(.+T_{m_k})|[0,infinity), Z-hat|[0,T_{m_k}] has the law of the walk with law Z from (0,0) conditioned to first hit R x {R-hat(T_{m_k})} at (L-hat(T_{m_k}), R-hat(T_{m_k})) and to stay in [0,infinity) x [R-hat(T_{m_k}),infinity) until that time
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.13#markov-past-future, eq:3.4, bg25:eq4.7
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.13#markov-past-future | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2330-L2336 | conditioning on the future reduces to conditioning on Z-hat(tau_r^R)
EDGE: eq:3.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2336-L2342 | (3.4): the factor U(L-hat(tau_r^R)) depends only on the endpoint, so the past is the free walk conditioned on its end
EDGE: bg25:eq4.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2336-L2342 | definition of tau_r^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 step table: past given Z-hat(tau_r) = (l,-r) is the free walk conditioned (the U-factor is a function of the endpoint only; U arbitrary).

NODE: bg25:lem4.13#boltzmann
KIND: step
TITLE: Conditional law of M-hat(T_{m_k}) is the Boltzmann Omega-weighted map with boundary lengths L-hat(T_{m_k}), -R-hat(T_{m_k}) (Lemma 2.18, Def 2.17)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2356
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2356
CONTRACT_ID: bg25.lem4.13.boltzmann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T_{m_k} > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: conditionally on Z-hat(.+T_{m_k})|[0,infinity), M-hat(T_{m_k}) is the random Omega-weighted bipolar-oriented planar map with left boundary length L-hat(T_{m_k}) and right boundary length -R-hat(T_{m_k}) (Definition 2.17)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.13#walk-law, lem:2.18, def:Weights.lawMLR, def:tauR, def:eventR
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.13#walk-law | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2346 | law of the encoding walk segment
EDGE: lem:2.18 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2350 | replaces [BG25, Lemma 3.11] (paper change (3), L1888)
EDGE: def:Weights.lawMLR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2346-L2352 | Definition 2.17 replaces [BG25, Definition 3.14] (paper change (2), L1884-1887)
EDGE: def:tauR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2350 | tau_r of Lemma 2.18 = hitting time of -r
EDGE: def:eventR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2350 | event E(r) of Lemma 2.18
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Applying Lemma 3.11 and conditioning on the left boundary length": includes passing from the law (2.16) of the right-boundary-r map to the left-length-l conditioning (cf. def:2.17#finite-mass). Positive-weight premise (AUTO-12) holds a.s. because C_{l,r} > 0 on the support.

NODE: bg25:lem4.13
KIND: lemma
TITLE: Conditional law of the past walk and of M-hat(T_{m_k}) given the future (BG25 Lemma 4.13)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2250-L2275
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2356
CONTRACT_ID: bg25.lem4.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in N; quadrant walk under P-hat_(0,0); Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229)
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: conditional on Z-hat(.+T_{m_k})|[0,infinity) (which determines Z-hat(T_{m_k})), on {T_{m_k} > 0}, the law of Z-hat|[0,T_{m_k}] is that of the walk with law Z from (0,0) conditioned to first hit R x {R-hat(T_{m_k})} at (L-hat(T_{m_k}), R-hat(T_{m_k})) and to stay in [0,infinity) x [R-hat(T_{m_k}),infinity) until then, and M-hat(T_{m_k}) is Boltzmann with boundary lengths L-hat(T_{m_k}) and -R-hat(T_{m_k}); on {T_{m_k} = 0} the walk and map are trivial
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.8, bg25:lem4.13#El-r, bg25:lem4.13#walk-law, bg25:lem4.13#boltzmann
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2250-L2256 | T_{m_k}, M-hat(T_{m_k})
EDGE: bg25:lem4.13#El-r | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2325 | decomposition of the event
EDGE: bg25:lem4.13#walk-law | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2330-L2345 | law of the past walk
EDGE: bg25:lem4.13#boltzmann | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2342-L2356 | law of the map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Spec ID bg25:lem4.13 (BG25 numbering; NOT the paper's own Lemma 4.13 of Section 4.5, slice E). Paper changes (2), (3) at L1884-1888.

NODE: bg25:eq4.9
KIND: definition
TITLE: F_k = sigma(Z-hat(.+T_{m_k})|[0,infinity), XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)), (4.9)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2371
PROOF_SOURCE: -
CONTRACT_ID: bg25.eq4.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 1
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: F_k := sigma(Z-hat(.+T_{m_k})|[0,infinity), XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)); the leftmost geodesic P-hat from the source passes through every lambda-hat_{T_m}^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.8, def:XDPKind.dist, lem:3.6, def:3.2#separating
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2371 | T_{m_k}
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2371 | XDP distance between cut vertices
EDGE: lem:3.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2360 | existence of P-hat
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2360 | P-hat passes through each cut vertex
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.14#geodesic-in-submap
KIND: step
TITLE: The portion of P-hat in M-hat(T_{m_k}) is the leftmost XDP geodesic from the source to the sink of M-hat(T_{m_k}); its length is XDP(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2381-L2400
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2381-L2400
CONTRACT_ID: bg25.lem4.14.geodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T_{m_k} > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P-hat passes through the cut vertex lambda-hat_{T_{m_k}}^-; its portion in M-hat(T_{m_k}) is the leftmost XDP geodesic from the source to the sink of M-hat(T_{m_k}), of length XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.6, def:3.2#separating, bg25:eq4.8, def:IsLeftmostGeodesic, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2383-L2390 | P-hat is the unique leftmost geodesic to infinity
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2383-L2390 | P-hat visits the cut vertex
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2383-L2390 | M-hat(T_{m_k}) is the submap between the source and lambda-hat_{T_{m_k}}^-
EDGE: def:IsLeftmostGeodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2390-L2400 | leftmost geodesic of the finite bipolar map
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2383-L2390 | M-hat(T) = M-hat_{0,T-1} is the submap between the cut vertices (second statement)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 step table (Lemma 4.14 row): restriction of the leftmost geodesic to M(T) is its leftmost geodesic by a concatenation argument that BG25 does not write.

NODE: bg25:lem4.14#apply-lem2.19
KIND: application
TITLE: Conditional independence of the two sides: Lemma 2.19 in place of [BG25, Lemma 3.15], applied to the Boltzmann map of Lemma 4.13
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408
CONTRACT_ID: bg25.lem4.14.apply
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Boltzmann map with left/right lengths; conditioning on the geodesic length
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M-hat^L(T_{m_k}) and M-hat^R(T_{m_k}) are conditionally independent given F_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19.leftmost, lem:2.19.rightmost, bg25:lem4.13, bg25:lem4.14#geodesic-in-submap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19.leftmost | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408 | leftmost case of Lemma 2.19 replaces [BG25, Lemma 3.15] (paper change (4), L1889-1890)
EDGE: lem:2.19.rightmost | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408 | rightmost case of Lemma 2.19 for the rightmost version of Prop 3.7 (L1893-1895)
EDGE: bg25:lem4.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2406 | conditional law of M-hat(T_{m_k}) given the future
EDGE: bg25:lem4.14#geodesic-in-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408 | the geodesic length is determined by F_k and restricted geodesic is the leftmost one
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The premises of Lemma 2.19 (Boltzmann law with fixed boundary lengths, positive weight AUTO-12) are discharged by bg25:lem4.13; the conditioning variables (Z-hat(.+T), geodesic length) are exactly F_k.

NODE: bg25:lem4.14
KIND: lemma
TITLE: Conditional independence of the left and right parts of M-hat(T_{m_k}) given F_k (BG25 Lemma 4.14)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2372-L2380
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2381-L2408
CONTRACT_ID: bg25.lem4.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in N; M-hat^L(T_{m_k}), M-hat^R(T_{m_k}) the submaps of M-hat(T_{m_k}) left/right of P-hat (including P-hat cap M-hat(T_{m_k})); F_k of (4.9)
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: M-hat^L(T_{m_k}) and M-hat^R(T_{m_k}) are conditionally independent given F_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.9, bg25:lem4.14#apply-lem2.19, bg25:lem4.14#geodesic-in-submap
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2372-L2380 | F_k
EDGE: bg25:lem4.14#apply-lem2.19 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2398-L2408 | non-trivial case T_{m_k} > 0
EDGE: bg25:lem4.14#geodesic-in-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2381-L2400 | identification of the geodesic piece
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: On {T_{m_k} = 0} both sides consist of the source vertex: independence is immediate.

NODE: bg25:eq4.10
KIND: display
TITLE: XDP additivity along cut vertices, (4.10)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2446
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2446
CONTRACT_ID: bg25.eq4.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K > k
SOURCE_QUANTIFIERS: K, k
SOURCE_CONCLUSION: XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_K}}^-) = XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-) + XDP_{M-hat}(lambda-hat_{T_{m_k}}^-, lambda-hat_{T_{m_K}}^-)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.6, def:3.2#separating, def:XDPKind.dist
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2441 | P-hat is a geodesic through each cut vertex
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2441 | P-hat visits lambda-hat_{T_{m_k}}^-
EDGE: def:XDPKind.dist | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2446 | XDP distance
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Additivity: geodesic through a separating vertex splits additively (S3 step table, covered by "change (4)" implicitly).

NODE: bg25:lem4.15#Zprime-determines
KIND: step
TITLE: T_{m_K} - T_{m_k} and the source of the map built from Z-hat' are determined by Z-hat' = Z-hat(.+T_{m_k})|[0,infinity)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2414-L2436
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2414-L2436
CONTRACT_ID: bg25.lem4.15.Zprime
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K > k
SOURCE_QUANTIFIERS: K, k
SOURCE_CONCLUSION: T_{m_K} - T_{m_k} = the largest n <= tau'^R_K at which A_n cap B_n of (3.5) occurs with Z-hat' in place of Z-hat, where tau'^R_K = min{n : R-hat'(n) = -K}; lambda-hat_{T_{m_k}}^- is the source of the map built from Z-hat'; so XDP(lambda-hat_{T_{m_k}}^-, lambda-hat_{T_{m_K}}^-) is Z-hat'-measurable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:quadA, def:quadB, bg25:eq4.8, bg25:lem4.9#char, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2420-L2430 | (4.2) replaced by (3.5): A_n for the shifted walk (paper change (5), L1891-1892)
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2420-L2430 | B_n of (3.5)
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2414-L2420 | T_{m_k}, T_{m_K}
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2420-L2430 | T_m are the A_n cap B_n times
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2430-L2436 | the submap between cut vertices is the KMSW image of the walk segment
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "T_{m_k} is a running-minimum time, so A_n for the original equals A_n' for the shifted walk" (S3 step table).

NODE: bg25:lem4.15#monotone
KIND: step
TITLE: F_K is contained in F_k for K > k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2452
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2452
CONTRACT_ID: bg25.lem4.15.monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K > k
SOURCE_QUANTIFIERS: K, k
SOURCE_CONCLUSION: F_K is a sub-sigma-algebra of F_k: Z-hat(.+T_{m_K})|[0,infinity) and XDP(lambda-hat_0^-, lambda-hat_{T_{m_K}}^-) are F_k-measurable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.15#Zprime-determines, bg25:eq4.10, bg25:eq4.9
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.15#Zprime-determines | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2442 | T_{m_K} - T_{m_k} and the XDP of the middle piece are Z-hat'-measurable
EDGE: bg25:eq4.10 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2440-L2448 | additivity (4.10)
EDGE: bg25:eq4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2448-L2452 | definition of F_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:eq4.11
KIND: display
TITLE: i.i.d. walk segments Z_j = (Z-hat(.+T_{j-1}) - Z-hat(T_{j-1}))|[0,T_j - T_{j-1}], (4.11)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2455-L2468
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2455-L2468
CONTRACT_ID: bg25.eq4.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: j in N
SOURCE_QUANTIFIERS: j
SOURCE_CONCLUSION: the segments (Z_j)_{j in N} are i.i.d. (by Lemma 4.9)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2455-L2462 | regeneration at each T_{j-1} gives independence and identical law
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:eq4.12
KIND: display
TITLE: Additivity of Z-hat(T_m) and XDP over the segments, (4.12)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2468-L2480
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2468-L2480
CONTRACT_ID: bg25.eq4.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in N
SOURCE_QUANTIFIERS: m
SOURCE_CONCLUSION: Z-hat(T_m) = sum_{j <= m} (Z-hat(T_j) - Z-hat(T_{j-1})) and XDP(lambda-hat_0^-, lambda-hat_{T_m}^-) = sum_{j <= m} XDP(lambda-hat_{T_{j-1}}^-, lambda-hat_{T_j}^-), each summand a function of the segment Z_j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.11, bg25:eq4.10, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2468-L2474 | segments
EDGE: bg25:eq4.10 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2474-L2480 | additivity along the cut vertices (applied to consecutive cut vertices)
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2462-L2468 | segment Z_j determines the submap between cut vertices via KMSW (second statement)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.15#tail-invariance
KIND: step
TITLE: Events in the intersection of the F_k are invariant under finite permutations of the segments (Z_j)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2480-L2500
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2480-L2500
CONTRACT_ID: bg25.lem4.15.tail-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A in intersection_k F_k
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: every event in the intersection of the F_k is invariant under finite permutations of (Z_j)_{j in N}: an F_k-measurable event is invariant under permutations of the first m_k segments (which do not change m_k, Z-hat(.+T_{m_k}), the XDP), and m_k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.12, bg25:eq4.9, bg25:eq4.8#mk-to-infinity
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2480-L2490 | values unchanged under finite permutations of the first m segments
EDGE: bg25:eq4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2488-L2492 | F_k generated by Z-hat(.+T_m) restricted to [0,infinity) and XDP with m = m_k
EDGE: bg25:eq4.8#mk-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2492-L2496 | m_k -> infinity (Prop 3.3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.15#hewitt-savage
KIND: step
TITLE: Tail triviality of cap_k F_k by Hewitt-Savage
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504
CONTRACT_ID: bg25.lem4.15.hs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i.i.d. segments
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: any event in the intersection of the F_k has probability 0 or 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hewitt-savage, bg25:eq4.11, bg25:lem4.15#tail-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hewitt-savage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504 | applied to the i.i.d. sequence (Z_j)
EDGE: bg25:eq4.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2500 | (Z_j) i.i.d.
EDGE: bg25:lem4.15#tail-invariance | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504 | invariance under finite permutations
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem4.15
KIND: lemma
TITLE: The sigma-algebras F_k decrease and have trivial intersection (BG25 Lemma 4.15)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2409-L2413
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2414-L2504
CONTRACT_ID: bg25.lem4.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F_k of (4.9)
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: F_K subset F_k whenever K > k; every event in the intersection over k >= 1 of F_k has probability 0 or 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.15#monotone, bg25:lem4.15#hewitt-savage
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.15#monotone | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2414-L2452 | monotonicity
EDGE: bg25:lem4.15#hewitt-savage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2455-L2504 | tail triviality
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (5): [BG25, (4.2)] replaced by (3.5) (L1891-1892).

NODE: bg25:prop4.7#Ms-def
KIND: definition
TITLE: The finite sets M-hat^L_s, M-hat^R_s of vertices that can reach the s-th boundary vertex by a directed path in M-hat^L (M-hat^R)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2544
PROOF_SOURCE: -
CONTRACT_ID: bg25.prop4.7.Ms
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in N
SOURCE_QUANTIFIERS: s
SOURCE_CONCLUSION: M-hat^L_s is the submap of M-hat^L of vertices joined to the s-th vertex on the left boundary of M-hat^L by a directed path in M-hat^L, with the edges and faces whose vertices are all of that type; M-hat^R_s similarly; they increase to M-hat^L, M-hat^R as s -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:qSideMap, def:3.1#boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:qSideMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2544 | M-hat^L, M-hat^R
EDGE: def:3.1#boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2536-L2544 | left/right boundary vertices
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P11: sets finite and increasing for acyclic orientations.

NODE: bg25:eq4.13#Ek
KIND: definition
TITLE: E_k(s) = {min{L-hat(T_{m_k}), -R-hat(T_{m_k})} >= s+1}, (4.13)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2554
PROOF_SOURCE: -
CONTRACT_ID: bg25.eq4.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s, k in N
SOURCE_QUANTIFIERS: s, k
SOURCE_CONCLUSION: E_k = E_k(s) := {min{L-hat(T_{m_k}), -R-hat(T_{m_k})} >= s+1}; F_k-measurable; on E_k the cut vertex lambda-hat_{T_{m_k}}^- comes after the s-th vertex on both boundaries
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.8, bg25:eq4.9
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2554 | T_{m_k}
EDGE: bg25:eq4.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2564-L2570 | E_k is F_k-measurable (Z-hat(T_{m_k}) is determined by the shifted walk)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.7#on-Ek-determined
KIND: step
TITLE: On E_k: M-hat^L_s subset M-hat^L(T_{m_k}) and is determined by it; likewise for R
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2554-L2568
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2554-L2568
CONTRACT_ID: bg25.prop4.7.determined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in N
SOURCE_QUANTIFIERS: s, k
SOURCE_CONCLUSION: on E_k, M-hat^L_s subset M-hat^L(T_{m_k}), M-hat^R_s subset M-hat^R(T_{m_k}), and M-hat^L_s (resp. M-hat^R_s) is determined by M-hat^L(T_{m_k}) (resp. M-hat^R(T_{m_k})): defining M^L_s with M^L(T_{m_k}) in place of M^L gives the same map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:prop4.7#Ms-def, bg25:eq4.13#Ek, def:3.2#separating, bg25:eq4.8
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:prop4.7#Ms-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2554-L2560 | M-hat^L_s
EDGE: bg25:eq4.13#Ek | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2554-L2560 | E_k
EDGE: def:3.2#separating | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2556-L2564 | a directed path to a vertex before the cut vertex cannot pass through it (acyclic orientation)
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2556-L2564 | M-hat(T_{m_k})
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P11: valid for acyclic orientations and general steps.

NODE: bg25:eq4.14
KIND: display
TITLE: E[X^L X^R | F_k] 1_{E_k} = E[X^L | F_k] E[X^R | F_k] 1_{E_k}, (4.14)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2590
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2590
CONTRACT_ID: bg25.eq4.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X^L, X^R bounded real random variables, a.s. measurable functions of M-hat^L_s, M-hat^R_s
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X^L X^R | F_k] 1_{E_k} = E[X^L | F_k] E[X^R | F_k] 1_{E_k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.14, bg25:prop4.7#on-Ek-determined, bg25:eq4.13#Ek
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2575 | conditional independence of the two sides given F_k
EDGE: bg25:prop4.7#on-Ek-determined | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2575 | X^L, X^R are functions of the sides of M-hat(T_{m_k}) on E_k
EDGE: bg25:eq4.13#Ek | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2570-L2575 | E_k is F_k-measurable
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.7#martingale-limit
KIND: step
TITLE: E[X^L X^R | F_k] -> E[X^L X^R] and E[X^L|F_k] -> E[X^L], E[X^R|F_k] -> E[X^R] a.s. as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598
CONTRACT_ID: bg25.prop4.7.martingale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F_k decreasing with trivial intersection
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the three conditional expectations converge a.s. to the corresponding expectations
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.15, ext:backward-martingale
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | F_k decreasing, intersection trivial
EDGE: ext:backward-martingale | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | backward martingale convergence theorem
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.7#P-Ek-to-1
KIND: step
TITLE: P[E_k(s)] -> 1 as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2622
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2622
CONTRACT_ID: bg25.prop4.7.PEk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s fixed
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: min{L-hat(T_{m_k}), -R-hat(T_{m_k})} >= m_k -> infinity a.s., hence P[E_k] -> 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem4.9#Tm-def, lem:3.8, bg25:eq4.8#mk-to-infinity, def:quadA, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606 | step at T_m is (1,-1) (A_{T_m}) and B_{T_{m-1}} holds, so L-hat(T_m) >= L-hat(T_{m-1}) + 1 and -R-hat(T_m) >= -R-hat(T_{m-1}) + 1
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606 | second statement: step (1,-1) at cut-vertex times
EDGE: bg25:eq4.8#mk-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2606-L2616 | m_k -> infinity
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2600-L2606 | strict running minimum of R-hat at T_m (A_{T_m}), replaces (4.2) by (3.5)
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2600-L2606 | B_{T_{m-1}}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses only a = 1 iff (a,b) = (1,-1) and b = -1 implies a = 1 (S3 step table).

NODE: bg25:prop4.7#finite-s-independence
KIND: step
TITLE: M-hat^L_s and M-hat^R_s are independent for each s
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2620
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2620
CONTRACT_ID: bg25.prop4.7.finite-s
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in N
SOURCE_QUANTIFIERS: s
SOURCE_CONCLUSION: E[X^L X^R] = E[X^L] E[X^R] for all bounded X^L, X^R functions of M-hat^L_s, M-hat^R_s; hence M-hat^L_s and M-hat^R_s are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq4.14, bg25:prop4.7#martingale-limit, bg25:prop4.7#P-Ek-to-1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2596 | (4.14) on E_k
EDGE: bg25:prop4.7#martingale-limit | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | k -> infinity limit in (4.14)
EDGE: bg25:prop4.7#P-Ek-to-1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2616-L2622 | 1_{E_k} -> 1 in probability
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit interchange k -> infinity in (4.14) after dividing out 1_{E_k}.

NODE: bg25:prop4.7#s-to-infinity
KIND: step
TITLE: Sending s -> infinity: M-hat^L and M-hat^R are independent
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2620-L2622
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2620-L2622
CONTRACT_ID: bg25.prop4.7.s-infty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M-hat^L_s increases to M-hat^L, M-hat^R_s to M-hat^R
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M-hat^L and M-hat^R are independent random rooted maps (LocalMap) 
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:prop4.7#finite-s-independence, bg25:prop4.7#Ms-def, def:qSideMap
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:prop4.7#finite-s-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2620-L2622 | independence at every s
EDGE: bg25:prop4.7#Ms-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2620-L2622 | monotone exhaustion by finite sets
EDGE: def:qSideMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2620-L2622 | the pair (M-hat^L, M-hat^R) as random rooted maps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P11 (one sentence fixing the carrier: independence of the pair (M-hat^L, M-hat^R) as random elements of LocalMap with the ball sigma-algebra; monotone limit of independent pairs).

NODE: prop:3.7#sides-defined
KIND: step
TITLE: Almost surely M-hat^L and M-hat^R are well-defined rooted maps
STATEMENT_SOURCE: source/paper.txt#prop-3.7@L1610-L1620
PROOF_SOURCE: source/paper.txt#prop-3.7@L1610-L1620
CONTRACT_ID: C.prop.3.7.sides-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: qSideMap left xdp true and qSideMap left xdp false are defined (isSome) a.s.: the leftmost geodesic from the source exists and the limit rooted maps exist (AUTO-14)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.6, def:qSideMap, def:3.1#no-missing-edges-source-sink, def:3.1#lambda0-right-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.6 | source/paper.txt#prop-3.7@L1610-L1612 | the leftmost/rightmost geodesic P-hat exists and is unique
EDGE: def:qSideMap | source/paper.txt#prop-3.7@L1612-L1620 | the sides as rooted maps
EDGE: def:3.1#no-missing-edges-source-sink | source/paper.txt#prop-3.7@L1612-L1620 | no missing edges so that the sides are rooted maps without flags
EDGE: def:3.1#lambda0-right-boundary | source/paper.txt#prop-3.7@L1612-L1620 | M-hat^R contains the root edge lambda-hat_0, the first edge of the right boundary (S3-P11)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: AUTO-14 strengthening (a.s. isSome conjunct); source states only "Let M^L, M^R be ...".

NODE: prop:3.7#rightmost-case
KIND: step
TITLE: Rightmost case: same argument with leftmost replaced by rightmost
STATEMENT_SOURCE: source/paper.txt#prop-3.7-proof@L1893-L1895
PROOF_SOURCE: source/paper.txt#prop-3.7-proof@L1893-L1895
CONTRACT_ID: C.prop.3.7.rightmost
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map; rightmost geodesic
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M-hat^L and M-hat^R (sides of the rightmost geodesic) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:prop4.7#s-to-infinity, lem:2.19.rightmost, def:IsRightmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:prop4.7#s-to-infinity | source/paper.txt#prop-3.7-proof@L1893-L1895 | "verbatim argument still works after replacing every leftmost into rightmost"
EDGE: lem:2.19.rightmost | source/paper.txt#prop-3.7-proof@L1893-L1895 | item (4): leftmost case of Lemma 2.19 replaced by the rightmost case
EDGE: def:IsRightmostGeodesic | source/paper.txt#prop-3.7-proof@L1893-L1895 | rightmost geodesic
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split leftmost/rightmost.

NODE: bg25:prop4.7
KIND: application
TITLE: Proof of Prop 3.7 (leftmost): [BG25, Section 4.3] with the five changes
STATEMENT_SOURCE: source/paper.txt#prop-3.7-proof@L1864-L1892
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2622
CONTRACT_ID: bg25.prop4.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M-hat^L and M-hat^R (sides of the leftmost XDP geodesic from lambda-hat_0^- to infinity) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:prop4.7#s-to-infinity, bg25:lem4.14, bg25:lem4.13, bg25:lem4.15, prop:3.7#tauR-finite, bg25:lem4.9
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:prop4.7#s-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2622 | final conclusion
EDGE: bg25:lem4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2575 | [BG25, Lemma 4.14] with change (4)
EDGE: bg25:lem4.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2570 | [BG25, Lemma 4.13] with changes (2),(3)
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | [BG25, Lemma 4.15] with change (5)
EDGE: prop:3.7#tauR-finite | source/paper.txt#prop-3.7-proof@L1872-L1882 | change (1): tau_k^R of (4.7) finite
EDGE: bg25:lem4.9 | source/paper.txt#prop-3.7-proof@L1872-L1873 | [BG25, Lemma 4.9] remains unchanged
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The five changes at paper.txt:L1872-1892: (1) tau_k^R well-defined/finite (SOURCE_GAP S3-P4); (2) Def 3.14 -> Def 2.17 (in bg25:lem4.13#boltzmann); (3) BG25 Lemma 3.11 -> Lemma 2.18 (ditto); (4) BG25 Lemma 3.15 -> Lemma 2.19 leftmost (in bg25:lem4.14#apply-lem2.19); (5) (4.2) -> (3.5) (in Lemma 4.15 and P-Ek-to-1). First sentence: all definitions of BG25 Sec 4.1 replaced by Sec 3.1.

NODE: prop:3.7
KIND: proposition
TITLE: Independence of the two sides of the leftmost (rightmost) geodesic of the quadrant map (Proposition 3.7)
STATEMENT_SOURCE: source/paper.txt#prop-3.7@L1610-L1620
PROOF_SOURCE: source/paper.txt#prop-3.7-proof@L1864-L1895
CONTRACT_ID: paper.prop_3_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0); P-hat the unique leftmost (rightmost) XDP geodesic from lambda-hat_0^- to infinity (Lemma 3.6)
SOURCE_QUANTIFIERS: XDP in {LDP,SDP}; left in {leftmost, rightmost}
SOURCE_CONCLUSION: M-hat^L and M-hat^R, the submaps weakly to the left and right of P-hat including P-hat, are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_3_7.lean
FROZEN_DECL: BipolarBusemann.prop_3_7
FROZEN_ANCHOR_ID: thm.prop_3_7.v1
FROZEN_ABI_SHA256: 1816b62462bea31bfea1d22a7175225767b298fd2820d5190fedbb3627e257c4
DEPS: def:qSideMap, prop:3.7#sides-defined, bg25:prop4.7, prop:3.7#rightmost-case
ROUTES: -
ROUTE_FOR: -
EDGE: def:qSideMap | source/paper.txt#prop-3.7@L1610-L1620 | M-hat^L, M-hat^R
EDGE: prop:3.7#sides-defined | source/paper.txt#prop-3.7@L1610-L1620 | a.s. defined (AUTO-14)
EDGE: bg25:prop4.7 | source/paper.txt#prop-3.7-proof@L1864-L1892 | leftmost case
EDGE: prop:3.7#rightmost-case | source/paper.txt#prop-3.7-proof@L1893-L1895 | rightmost case
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Independence of the pair as rooted LocalMap classes (S3-P11).

NODE: def:IsBead
KIND: definition
TITLE: Bead (Definition 3.13)
STATEMENT_SOURCE: source/paper.txt#def-3.13@L1915-L1917
PROOF_SOURCE: -
CONTRACT_ID: paper.IsBead
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a finite bipolar-oriented planar map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m is a bead if it has at least one edge and its left and right boundary paths have no common vertices other than the source and sink of m
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Geodesic/IsBead.lean
FROZEN_DECL: BipolarBusemann.IsBead
FROZEN_ANCHOR_ID: def.IsBead.v1
FROZEN_ABI_SHA256: ddb2da16b38bc3b3a0163356c83aeae87eddf704ce4ba6be6ba5d2a18d93f98d
DEPS: def:IsBipolar, def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBipolar | source/paper.txt#def-3.13@L1915-L1917 | finite bipolar-oriented planar map with source and sink
EDGE: def:2.2 | source/paper.txt#def-3.13@L1915-L1917 | left and right boundary paths of a map without missing edges
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor. The single directed edge is a bead (example, Figure 1) and the digon too.

NODE: def:firstBead
KIND: definition
TITLE: First bead D of the quadrant map (L1923-1931)
STATEMENT_SOURCE: source/paper.txt#def-3.13-firstbead@L1923-L1931
PROOF_SOURCE: -
CONTRACT_ID: paper.firstBead
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0), which a.s. has infinitely many cut vertices (Prop 3.3)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: D is the finite submap of M-hat between its unique source and the first subsequent cut vertex of the left and right boundaries in the order of these boundary paths; D is a bead
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Infinite/firstBead.lean
FROZEN_DECL: BipolarBusemann.firstBead
FROZEN_ANCHOR_ID: def.firstBead.v1
FROZEN_ABI_SHA256: c2b4e86e8c5c4cc8f819a54164af37880e73935ca90bc0d76948e6447cb56a6c
DEPS: def:CutVertex, def:3.1#boundaries, def:Mnlr, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:CutVertex | source/paper.txt#def-3.13-firstbead@L1923-L1931 | first cut vertex
EDGE: def:3.1#boundaries | source/paper.txt#def-3.13-firstbead@L1923-L1931 | boundary paths and their order
EDGE: def:Mnlr | source/paper.txt#def-3.13-firstbead@L1923-L1931 | D as a class of finite bipolar maps (isomorphism classes)
EDGE: def:3.1 | source/paper.txt#def-3.13-firstbead@L1923-L1931 | quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (`none` if no cut vertex). The existence of the first cut vertex is Prop 3.3.

NODE: def:3.13#first-bead-is-bead
KIND: claim
TITLE: The first bead D is a bead
STATEMENT_SOURCE: source/paper.txt#def-3.13-firstbead@L1928-L1931
PROOF_SOURCE: source/paper.txt#def-3.13-firstbead@L1928-L1931
CONTRACT_ID: C.def.3.13.first-bead
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: D is a bead (Definition 3.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.3, def:firstBead, def:IsBead, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3 | source/paper.txt#def-3.13-firstbead@L1923-L1927 | infinitely many cut vertices, so a first one exists
EDGE: def:firstBead | source/paper.txt#def-3.13-firstbead@L1923-L1931 | D
EDGE: def:IsBead | source/paper.txt#def-3.13-firstbead@L1928-L1931 | bead property
EDGE: lem:3.8 | source/paper.txt#def-3.13-firstbead@L1923-L1931 | D is the submap between consecutive cut vertices; no cut vertex strictly inside (minimality)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Then D is a bead by Definition 3.13": the boundary paths of D meet only at the source and the first cut vertex because a common interior vertex would be an earlier cut vertex (S3-P10(i) in spirit).

NODE: lem:3.14#T-def
KIND: step
TITLE: T := first positive time with lambda-hat_T^- a cut vertex distinct from earlier initial vertices; T < infinity
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1944-L1952
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1944-L1952
CONTRACT_ID: C.lem.3.14.T-def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: T = min{n >= 1 : lambda-hat_n^- cut vertex and lambda-hat_j^- != lambda-hat_n^- for 0 <= j <= n-1} is finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.3, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.3 | source/paper.txt#lem-3.14-proof@L1949-L1952 | infinitely many cut vertices
EDGE: lem:3.8 | source/paper.txt#lem-3.14-proof@L1949-L1952 | cut vertices correspond to times n with A_n cap B_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.14#D-from-T
KIND: step
TITLE: The first bead D is the KMSW image of Z-hat|[0,T-1]
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1949-L1960
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1949-L1960
CONTRACT_ID: C.lem.3.14.D-from-T
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: by Lemma 3.8 and minimality of T the submap of M-hat between its unique source and lambda-hat_T^- corresponds to Z-hat|[0,T-1] under the infinite KMSW procedure and is exactly the first bead D
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.14#T-def, lem:3.8, def:firstBead
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.14#T-def | source/paper.txt#lem-3.14-proof@L1949-L1952 | T
EDGE: lem:3.8 | source/paper.txt#lem-3.14-proof@L1950-L1954 | second statement: M-hat_{0,T-1} is the submap between the cut vertices
EDGE: def:firstBead | source/paper.txt#lem-3.14-proof@L1954-L1958 | identification with the first bead
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P10(i) (minimality of T is invoked but the converse "no n < T with A_n cap B_n for the bead d" is not shown here).

NODE: lem:3.14#D-implies-events
KIND: step
TITLE: {D = d} implies: (1) KMSW(Z-hat|[0,T-1]) = d; (2) Z-hat(T) - Z-hat(T-1) = (1,-1); (3) L-hat(j) >= L-hat(T) for all j >= T
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1958-L1972
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1958-L1972
CONTRACT_ID: C.lem.3.14.implies
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d a finite bead
SOURCE_QUANTIFIERS: d
SOURCE_CONCLUSION: the event {D = d} implies the three events 1, 2, 3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.14#D-from-T, lem:3.8, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.14#D-from-T | source/paper.txt#lem-3.14-proof@L1958-L1962 | D = KMSW(Z-hat restricted to [0,T-1])
EDGE: lem:3.8 | source/paper.txt#lem-3.14-proof@L1958-L1972 | step (1,-1) and B_T from the cut vertex property (second statement)
EDGE: def:quadB | source/paper.txt#lem-3.14-proof@L1968-L1972 | event 3 is B_T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:3.14#events-imply-D
KIND: step
TITLE: The three events imply {D = d}
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1973-L1980
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1973-L1980
CONTRACT_ID: C.lem.3.14.converse
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d a finite bead; events 1,2,3
SOURCE_QUANTIFIERS: d
SOURCE_CONCLUSION: events 1, 2, 3 imply {D = d}: since d has no missing edges, #upper-right boundary of d is 0 so R-hat(T-1) = min_{j <= T-1} R-hat(j) (Lemma 2.7(1), minimality of T); with 2 and 3 this gives A_T cap B_T, and Lemma 3.8 identifies D = d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, lem:3.8, def:IsBead, def:quadA, def:quadB
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-3.14-proof@L1974-L1977 | Lemma 2.7(1) for #upper-right
EDGE: lem:3.8 | source/paper.txt#lem-3.14-proof@L1977-L1980 | A_T and B_T give a cut vertex and the submap
EDGE: def:IsBead | source/paper.txt#lem-3.14-proof@L1973-L1976 | d is a bead: no cut vertex strictly inside d, so T is the first cut time
EDGE: def:quadA | source/paper.txt#lem-3.14-proof@L1976-L1980 | A_T
EDGE: def:quadB | source/paper.txt#lem-3.14-proof@L1976-L1980 | B_T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P10(i) (that no n < T has A_n cap B_n because a cut vertex strictly inside d would lie on both boundary paths of d is not written).

NODE: lem:3.14#T-edge-count
KIND: step
TITLE: Given the event E, T = #E(d)
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1980-L1983
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1980-L1983
CONTRACT_ID: C.lem.3.14.T-edges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E = {KMSW(Z-hat|[0,T-1]) = d}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: on E, T equals the number of edges #E(d) of d (each step of the KMSW procedure creates one edge)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:KState.step, def:runSteps
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#lem-3.14-proof@L1980-L1983 | Definition 2.3: each step adds exactly one edge
EDGE: def:runSteps | source/paper.txt#lem-3.14-proof@L1980-L1983 | finite KMSW image
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Makes T deterministic on E, so the Markov property at a deterministic time applies.

NODE: eq:3.12
KIND: display
TITLE: P-hat_(0,0)[D = d] = P-hat[E, step (1,-1), L-hat >= L-hat(T) after T] = P-hat[E, step] P-hat_{Z-hat(T)}[L-hat(j) >= L-hat(0), all j >= 0], (3.12)
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1983-L1992
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1983-L1992
CONTRACT_ID: C.eq.3.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d a finite bead; E the event 1
SOURCE_QUANTIFIERS: d
SOURCE_CONCLUSION: P-hat_(0,0)[D = d] = P-hat_(0,0)[E, Z-hat(T) - Z-hat(T-1) = (1,-1), L-hat(j) >= L-hat(T) for j >= T] = P-hat_(0,0)[E, Z-hat(T) - Z-hat(T-1) = (1,-1)] P-hat_{Z-hat(T)}[L-hat(j) >= L-hat(0) for all j >= 0] (typo S3-T1 corrected: second factor event is L-hat(j) >= L-hat(0), not >= 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.14#D-implies-events, lem:3.14#events-imply-D, lem:3.14#T-edge-count, eq:3.3#markov-property
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.14#D-implies-events | source/paper.txt#lem-3.14-proof@L1983-L1986 | first equality (forward)
EDGE: lem:3.14#events-imply-D | source/paper.txt#lem-3.14-proof@L1983-L1986 | first equality (converse)
EDGE: lem:3.14#T-edge-count | source/paper.txt#lem-3.14-proof@L1986-L1990 | T = #E(d) deterministic
EDGE: eq:3.3#markov-property | source/paper.txt#lem-3.14-proof@L1986-L1992 | Markov property of Z-hat at the deterministic time #E(d)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo S3-T1 (L1988): second line event "L-hat(j) >= 0" read as "L-hat(j) >= L-hat(0)".

NODE: eq:3.13
KIND: display
TITLE: RHS of (3.12) equals P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)], (3.13)
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L1993-L2005
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1993-L2005
CONTRACT_ID: C.eq.3.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U(0) = 1
SOURCE_QUANTIFIERS: d
SOURCE_CONCLUSION: P-hat_(0,0)[E, step (1,-1)] P-hat_{Z-hat(T)}[L-hat(j) >= L-hat(0), j >= 0] = (U(L(T))/U(0)) P_(0,0)[E, step (1,-1)] (1/U(L(T))) = P_(0,0)[E, step (1,-1)] (free walk probabilities)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, eq:3.12
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.4 | source/paper.txt#lem-3.14-proof@L1993-L2000 | (3.4): weighting P-hat by U(L(T))/U(0) on {L >= 0 on [0,T]}
EDGE: eq:3.9 | source/paper.txt#lem-3.14-proof@L1993-L2000 | (3.9) from Lemma 3.10: P-hat_z[L-hat >= L-hat(0) forever] = 1/U(z_1)
EDGE: lem:3.10 | source/paper.txt#lem-3.14-proof@L1993-L2000 | Lemma 3.10 (s = 0)
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.14-proof@L1996-L2000 | U(0) = 1
EDGE: eq:3.12 | source/paper.txt#lem-3.14-proof@L1993-L1996 | the right side of (3.12)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P10(ii) ((3.4) is applied to E cap {step = (1,-1)}, which needs E cap {step} subset {L(j) >= 0 for j <= T}; true since L(T-1) >= 0 for d without missing edges (Lemma 2.7(1)) and L(T) = L(T-1)+1; not stated).

NODE: eq:3.14
KIND: display
TITLE: P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)] = nu(1,-1)^{#E(d) - #F(d)} prod_F nu(1 - r_F, l_F - 1), (3.14)
STATEMENT_SOURCE: source/paper.txt#lem-3.14-proof@L2006-L2025
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L2006-L2025
CONTRACT_ID: C.eq.3.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d a finite bead; (1.8) nu
SOURCE_QUANTIFIERS: d
SOURCE_CONCLUSION: under E cap {Z(T) - Z(T-1) = (1,-1)}: #E(d) = T; every non-external face F corresponds to exactly one (1 - r_F, l_F - 1) step Z(j) - Z(j-1) with 1 <= j <= T-1; all other steps of Z|[0,T] are (1,-1) steps, #E(d) - #F(d) of them; hence the probability is nu(1,-1)^{#E(d)-#F(d)} prod_{F} nu(1 - r_F, l_F - 1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:KState.step, thm:2.5#dictionary, thm:2.5#injective, def:Weights.nu, def:1.2.facetype, lem:3.14#T-edge-count
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#lem-3.14-proof@L2007-L2015 | Definition 2.3 dictionary between faces and steps
EDGE: thm:2.5#dictionary | source/paper.txt#lem-3.14-proof@L2007-L2015 | face of type (l_F, r_F) <-> step (1 - r_F, l_F - 1)
EDGE: thm:2.5#injective | source/paper.txt#lem-3.14-proof@L2015-L2025 | uniqueness of the walk producing the bead d (S3-P10(iii))
EDGE: def:Weights.nu | source/paper.txt#lem-3.14-proof@L2020-L2025 | i.i.d. increments of law nu give the product
EDGE: def:1.2.facetype | source/paper.txt#lem-3.14-proof@L2007-L2012 | boundary lengths l_F, r_F of a face
EDGE: lem:3.14#T-edge-count | source/paper.txt#lem-3.14-proof@L2007-L2010 | #E(d) = T
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P10(iii) (uniqueness of the walk behind d: injectivity of KMSW and rigidity of d (S1-P3) not stated).

NODE: lem:3.14
KIND: theorem
TITLE: Law of the first bead of the quadrant map (Lemma 3.14)
STATEMENT_SOURCE: source/paper.txt#lem-3.14@L1932-L1943
PROOF_SOURCE: source/paper.txt#lem-3.14-proof@L1944-L2025
CONTRACT_ID: paper.lemma_3_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu the distribution in (1.8); quadrant map under P-hat_(0,0); for a non-external face F of a bipolar planar map l_F (r_F) denotes its left (right) boundary length; d a finite bead
SOURCE_QUANTIFIERS: d a finite bead
SOURCE_CONCLUSION: P-hat_(0,0)[D = d] = nu(1,-1)^{#E(d) - #F(d)} prod_{F in F(d)} nu(1 - r_F, l_F - 1) (3.11)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_3_14.lean
FROZEN_DECL: BipolarBusemann.lemma_3_14
FROZEN_ANCHOR_ID: thm.lemma_3_14.v1
FROZEN_ABI_SHA256: 96f152d042a669846f512f62f03a157de0ba78c5820fe44a4a8f2ba0b069832b
DEPS: def:firstBead, def:IsBead, def:IsQuadrantLaw, def:3.13#first-bead-is-bead, eq:3.12, eq:3.13, eq:3.14
ROUTES: -
ROUTE_FOR: -
EDGE: def:firstBead | source/paper.txt#lem-3.14@L1932-L1936 | D
EDGE: def:IsBead | source/paper.txt#lem-3.14@L1932-L1936 | finite bead d
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.14@L1932-L1936 | law P-hat_(0,0)
EDGE: def:3.13#first-bead-is-bead | source/paper.txt#lem-3.14@L1932-L1936 | D is a bead
EDGE: eq:3.12 | source/paper.txt#lem-3.14-proof@L1983-L1992 | Markov decomposition
EDGE: eq:3.13 | source/paper.txt#lem-3.14-proof@L1993-L2005 | removal of the h-transform
EDGE: eq:3.14 | source/paper.txt#lem-3.14-proof@L2006-L2025 | free-walk probability
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Proof "Combining (3.12)-(3.14) yields the conclusion." (L2025).

NODE: def:betaV
KIND: definition
TITLE: beta_n (4.1): leftmost directed path in M_{-inf,inf} from lambda_n^- to infinity
STATEMENT_SOURCE: source/paper.txt#eq-4.1@L2096-L2108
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
EDGE: def:2.9 | source/paper.txt#eq-4.1@L2096-L2108 | M_{-inf,inf} is the ambient map
EDGE: lem:2.15.left | source/paper.txt#eq-4.1@L2103-L2108 | existence of the leftmost directed path from a vertex to infinity (leftmost case of Lemma 2.15)
EDGE: prop:2.11.limit_properties | source/paper.txt#eq-4.1@L2103-L2108 | M_{-inf,inf} acyclic with no sink, so a directed path to infinity exists from lambda_n^-
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
SOURCE_CONCLUSION: the directed edges of beta_n^L (reversed) and beta_n form an infinite directed simple path on the sphere (so left/right of it make sense); beta_n and beta_n^R are not disjoint a.s. (the boundary beta_n u lambda_n u beta_n^R of M-hat_{n,inf} is not simple)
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
SOURCE_CONCLUSION: M-hat_{n,inf} has no missing edges because all missing edges of M_{n,inf} lie on beta_n^L; those remain missing in M-hat'_{n,inf}; beta_n^L and beta_n are the left and right boundary of M-hat'_{n,inf} (sharing its left boundary with M_{n,inf}); beta_n and {lambda_n} u beta_n^R are the left and right boundary of M-hat_{n,inf} (sharing its right boundary with M_{n,inf})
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1(ii) the claim that every vertex of M-hat_{n,inf} other than lambda_n^- has an outgoing edge in M_{n,inf} (interior vertices: no sink; vertices on beta_n^R: boundary edge; only beta_n^L vertices may fail and they are not in M-hat) is used silently (Remark 2.12 point).

NODE: lem:4.2#left-boundary-segment
KIND: step
TITLE: Left boundary of M_{m,inf} vs M_{n,inf}: beta_m^L[1,k] = beta_m^L minus beta_n^L consists of non-missing edges of M_{n,inf}
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2208
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2194-L2208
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
EDGE: lem:2.13.submap | source/paper.txt#lem-4.2-proof@L2204-L2207 | M_{m,inf} submap of M_{n,inf}, missing edges of M_{n,inf} lie on beta_n^L
EDGE: def:2.9 | source/paper.txt#lem-4.2-proof@L2197-L2200 | M_{n,inf} is the union of M_{n,m} and M_{m,inf}
EDGE: lem:2.15.left | source/paper.txt#lem-4.2-proof@L2201-L2203 | uniqueness of leftmost directed path
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Transcript of the sentence "the choice of k ensures beta_m(k)^- in beta_n" is garbled; read from PDF p.36 as the meeting-point statement used in the next step.

NODE: lem:4.2#meets-beta
KIND: step
TITLE: The segment beta_m^L[1,k] intersects beta_n at some point y
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2208-L2219
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2208-L2219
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
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2208-L2212 | the segment and the choice of k
EDGE: def:4.1#simple-boundary | source/paper.txt#lem-4.2-proof@L2211-L2216 | left/right of the simple path beta_n^L u beta_n (planarity/Jordan)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar topological (Jordan-type) argument; no separate lemma in the source.

NODE: lem:4.2#concatenate
KIND: step
TITLE: Concatenating beta_n from lambda_n^- to y with the part of beta_m^L[1,k] from y to x gives a directed path in M-hat_{n,inf}
STATEMENT_SOURCE: source/paper.txt#lem-4.2-proof@L2216-L2222
PROOF_SOURCE: source/paper.txt#lem-4.2-proof@L2216-L2222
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
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2216-L2218 | the intersection point y
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2218-L2220 | beta_n leftmost: the part after y stays weakly to the right
EDGE: def:hatMap | source/paper.txt#lem-4.2-proof@L2220-L2222 | the concatenation lies in M-hat_{n,inf}
EDGE: def:4.1#beta-in-Mn | source/paper.txt#lem-4.2-proof@L2220-L2222 | beta_n lies in M_{n,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
EDGE: lem:4.2#left-boundary-segment | source/paper.txt#lem-4.2-proof@L2194-L2208 | first claim: boundary segment
EDGE: lem:4.2#meets-beta | source/paper.txt#lem-4.2-proof@L2208-L2219 | first claim: meeting point y
EDGE: lem:4.2#concatenate | source/paper.txt#lem-4.2-proof@L2216-L2222 | first claim: the directed path
EDGE: lem:4.2#second-claim | source/paper.txt#lem-4.2-proof@L2229-L2236 | second claim
EDGE: def:hatMap | source/paper.txt#lem-4.2@L2185-L2187 | M-hat_{n,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.2@L2185-L2188 | M-hat'_{n,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:4.2, def:betaV, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#lem-4.2@L2185-L2188 | vertex-level reachability both ways
EDGE: def:betaV | source/paper.txt#lem-4.2-proof@L2229-L2236 | beta_n uses leftmost outgoing edges
EDGE: def:hatMap | source/paper.txt#hat-maps@L2148-L2152 | edges of M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: eq:3.1#Tk-finite, def:ladderH, eq:1.9, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.1#Tk-finite | source/paper.txt#lem-4.3-proof@L2264-L2266 | T_k a.s. finite for L
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2264-L2266 | ladder epochs T_k
EDGE: eq:1.9 | source/paper.txt#lem-4.3-proof@L2266-L2267 | zero mean and finite variance
EDGE: def:Step | source/paper.txt#lem-4.3-remark@L2254-L2260 | increments in I so R is downward skip-free
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:2.13.boundaries, lem:2.7, def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.3-proof@L2270-L2272 | beta_0^L is the increasing limit of the lower-left boundaries of M_{0,j}
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2272-L2274 | Lemma 2.7(1): #lower-left boundary of M_{0,j} is constant for T_k < j < T_{k+1}
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2272-L2275 | definition of T_{k+1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:2.7, def:2.3#case-2b, def:2.3#case-2a, def:2.3#case-1a, def:2.3#case-1b, def:ladderH
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2275-L2277 | Lemma 2.7(1) again: the lower-left count strictly increases at T_{k+1}
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.3-proof@L2276-L2278 | Case (2)(b) adds new missing vertices and the edge lambda
EDGE: def:2.3#case-2a | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (2)(a) does not increase the lower-left count
EDGE: def:2.3#case-1a | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (1)(a) does not increase it
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.3-proof@L2275-L2277 | case split: (1)(b) does not increase it
EDGE: def:ladderH | source/paper.txt#lem-4.3-proof@L2275-L2276 | T_{k+1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:2.13.boundaries, lem:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#lem-4.3-proof@L2280-L2283 | {lambda_0} u beta_0^R is the increasing limit of the lower-right boundaries of M_{0,j}
EDGE: lem:2.7 | source/paper.txt#lem-4.3-proof@L2283-L2290 | Lemma 2.7(1): #lower-right = k+1 and constant; Lemma 2.7(4): the upper-right east end is a sink
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction packaged as one node (hypothesis discharged here).

NODE: lem:4.3
KIND: lemma
TITLE: Lemma 4.3: tau_{-k} = T_k, tau_k = inf{n >= 0 : R(n) = -k}, lambda_{tau_k} = beta_0^R(k), k >= 0
STATEMENT_SOURCE: source/paper.txt#lem-4.3@L2247-L2250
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
EDGE: def:tauK | source/paper.txt#lem-4.3@L2247-L2250 | tau_k
EDGE: eq:4.2#tau-exists | source/paper.txt#lem-4.3@L2247-L2250 | tau_k exist
EDGE: def:ladderH | source/paper.txt#lem-4.3@L2247-L2250 | T_k
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.3-proof@L2266-L2268 | {lambda_i}_{0<=i<=j} = E(M_{0,j})
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:2.13.boundaries, def:betaR, def:tauK, lem:2.7, def:2.3#case-2b, lem:2.13.submap, prop:2.11.limit_properties
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13.boundaries | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): rightmost path beta^R_{tau_k} from lambda_{tau_k}^+
EDGE: def:betaR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2790-L2794 | beta^R_{tau_k}
EDGE: def:tauK | source/paper.txt#thm-1.6-changes@L2316-L2318 | change (2): (5.2) replaced by (4.2)
EDGE: lem:2.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2797-L2803 | x_k lies on the left boundary and has no incoming edges
EDGE: def:2.3#case-2b | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2797-L2800 | every non-missing edge is first added as an active edge by the KMSW procedure
EDGE: lem:2.13.submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2803-L2808 | M_{tau_k,inf} vs M_{0,inf} edges
EDGE: prop:2.11.limit_properties | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2800-L2803 | acyclic orientation: P visits x_k once
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper changes (2); (S4 step table: "lambda_{tau_k} is the rightmost out-edge of x_k"; with y >= 1 missing UR edges the cut is lambda_{tau_k} plus y edges; argument holds verbatim). The KMSW boundary identification and planarity step "reaching an edge of M_{0,tau_k-1} requires revisiting x_k or crossing beta^R" is asserted in BG25 without proof.

NODE: bg25:lem5.2#reachable-hat
KIND: step
TITLE: Every directed path from x_k lies in M-hat_{tau_k,inf} (the submap induced by vertices reachable from x_k)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2815
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2815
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (1). SOURCE_GAP: S4 step table (5.2 "M-hat induced by reachable vertices"): change (1) only says M-hat "remains"; its replacement by Lemma 4.2 is not stated at this point.

NODE: bg25:lem5.2
KIND: lemma
TITLE: BG25 Lemma 5.2 (adapted): M_{tau_k,inf} =d M_{0,inf}; M-hat_{tau_k,inf} =d quadrant map; every directed path from x_k lies in M-hat_{tau_k,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2@L2740-L2745
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2774-L2815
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
EDGE: bg25:lem5.2#reachable-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.2-proof@L2809-L2815 | directed paths inside M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (3). The step "infinitely many cut vertices lie on the common tail of the right boundary" (right boundary agrees up to finitely many edges) is stated in one sentence.

NODE: bg25:lem5.3#cut-in-all-l
KIND: step
TITLE: Each v_m is a cut vertex of M-hat_{tau_l,inf}, l in [k,k']: beta_{tau_l} cannot cross beta_{tau_k}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850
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
DEPS: def:betaV, def:hatMap, bg25:lem5.3#cut-vertices-on-common-path, def:4.1#simple-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: def:betaV | source/paper.txt#thm-1.6-changes@L2320-L2321 | change (3): (5.1) replaced by (4.1)
EDGE: def:hatMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | beta_{tau_l} is the left boundary of M-hat_{tau_l,inf}
EDGE: bg25:lem5.3#cut-vertices-on-common-path | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | the vertices v_m
EDGE: def:4.1#simple-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | left boundary is a simple curve
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper change (3). Carrier: a leftmost path in M_{-inf,inf} versus a left boundary of M-hat; in the paper M-hat includes beta_n so beta_n is literally the left boundary.

NODE: bg25:lem5.3#finite-complement
KIND: step
TITLE: For each m only finitely many vertices of M-hat_{tau_l,inf} are not disconnected from x_l when v_m is removed
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2850-L2858
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2850-L2858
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
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2850-L2853 | all paths from x_l lie in M-hat_{tau_l,inf}
EDGE: def:CutVertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2851-L2855 | cut vertex
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2851-L2855 | finite submap between the source and a cut vertex of the quadrant map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
EDGE: bg25:lem5.3#cut-in-all-l | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2846-L2850 | v_m cut vertices for all l
EDGE: bg25:lem5.3#finite-complement | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2850-L2858 | finitely many vertices escape v_m
EDGE: bg25:lem5.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.3-proof@L2829-L2831 | M-hat_{tau_k,inf} quadrant law; paths in M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: def:IsBusemann
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsBusemann | source/paper.txt#thm-1.6-changes@L2323-L2323 | change (4): (1.12) in place of (1.2); uniqueness from (1.12) with k = 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: thm:1.6#property, thm:1.6#uniqueness, def:BusemannExists, def:BusemannAlong
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2874-L2883 | existence on each [-K,K]
EDGE: thm:1.6#uniqueness | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2883-L2884 | compatibility of the X_K
EDGE: def:BusemannExists | source/paper.txt#thm-1.6-changes@L2323-L2323 | the conclusion is Busemann existence
EDGE: def:BusemannAlong | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.4-proof@L2884-L2888 | X along {x_k}, k in Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in {L,R} (left : Bool); XDP in {LDP, SDP}; k in Z; P^q_{x_k}, k in Z, the q-most XDP geodesics of Lemma 4.4
SOURCE_QUANTIFIERS: k in Z; t in Z>=1
SOURCE_CONCLUSION: theta_k^-, theta_k in Z>=0 are the smallest numbers such that P^q_{x_{k-1}}(t + theta_k^-) = P^q_{x_k}(t + theta_k) for all t in Z>=1 (4.4)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/thetaX.lean
FROZEN_DECL: BipolarBusemann.thetaX
FROZEN_ANCHOR_ID: def.thetaX.v1
FROZEN_ABI_SHA256: c1099907620275d3051d19d4292a19e022b6b407b9b2a0f0e36ce7e4ded09f5e
DEPS: lem:4.4, eq:4.4#smallest-numbers, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#eq-4.4@L2457-L2468 | the geodesics P^q_{x_k} and their coalescence
EDGE: eq:4.4#smallest-numbers | source/paper.txt#eq-4.4@L2457-L2468 | existence of the smallest pair
EDGE: def:IsQMostGeodesic | source/paper.txt#eq-4.4@L2457-L2468 | q-most geodesic
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#four-tuple | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2989-L3003 | independence and k-independence of the pieces
EDGE: lem:4.3 | source/paper.txt#lem-4.5-proof@L2447-L2448 | change (2): (5.3) replaced by Lemma 4.3 (lambda_{tau_k} = beta_0^R(k) for k >= 0)
EDGE: def:2.3#init | source/paper.txt#lem-4.5-proof@L2445-L2446 | change (1): Definition 2.3, M_{0,tau_k-1}
EDGE: def:2.9#identification | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2992-L3003 | gluing along boundaries
EDGE: def:4.1#flags-and-boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L2996-L3003 | boundaries of M-hat' and M-hat (left/right boundaries)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:4.5#four-tuple, lem:4.3, def:2.3#init, def:2.9#identification, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#four-tuple | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | independence and k-independence of the pieces
EDGE: lem:4.3 | source/paper.txt#lem-4.5-proof@L2447-L2448 | change (2)
EDGE: def:2.3#init | source/paper.txt#lem-4.5-proof@L2445-L2446 | change (1)
EDGE: def:2.9#identification | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | gluing along boundaries
EDGE: def:4.1#flags-and-boundaries | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem5.5-proof@L3004-L3010 | boundaries of M-hat', M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP, SDP}; q in {L,R}; k in Z; P^q_{x_k}, theta_k^-, theta_k as in Lemma 4.4 and (4.4)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: G^q_k is the (directed) submap of M_{0,inf} consisting of the vertices, edges and faces of M_{0,inf} lying between P^q_{x_{k-1}}[1,theta_k^-] and P^q_{x_k}[1,theta_k], including the vertices and edges on these geodesic segments (unrooted class; external face on the left of the first edge of P^q_{x_{k-1}})
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/sliceG.lean
FROZEN_DECL: BipolarBusemann.sliceG
FROZEN_ANCHOR_ID: def.sliceG.v1
FROZEN_ABI_SHA256: 59ebc76a8921833a9a5dbaafa50da2ad5f1ed99122e38e7df0f513df67518361
DEPS: def:thetaX, lem:4.4, def:M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: def:thetaX | source/paper.txt#def-4.6@L2484-L2490 | theta_k^-, theta_k
EDGE: lem:4.4 | source/paper.txt#def-4.6@L2484-L2490 | geodesics P^q
EDGE: def:M0inf | source/paper.txt#def-4.6@L2484-L2490 | ambient map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights W (asm:weights); XDP in {LDP, SDP}; q in {L,R} (left : Bool); the slices G^q_k of M_{0,inf} (Def 4.6)
SOURCE_QUANTIFIERS: XDP; q; all k in Z (family); k >= 1; k <= 0
SOURCE_CONCLUSION: almost surely all slices G^q_k, k in Z, are defined (anchor conjunct); the maps G^q_k, k in Z, are independent; the maps G^q_k, k >= 1, all have the same law as G^q_1; the maps G^q_k, k <= 0, all have the same law as G^q_0
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_4_7.lean
FROZEN_DECL: BipolarBusemann.lemma_4_7
FROZEN_ANCHOR_ID: thm.lemma_4_7.v1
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:4.2, thm:1.6, thm:1.7.iv#bead-positive
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#proof-thm-1.7-iv@L2524-L2526 | directed paths from x_0 = lambda_0^- stay in M-hat_{0,inf}
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-iv@L2526-L2527 | X is the Busemann function
EDGE: thm:1.7.iv#bead-positive | source/paper.txt#proof-thm-1.7-iv@L2522-L2524 | the event has positive probability
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
DEPS: lem:4.2, thm:1.6, thm:1.7.iv#bead-positive, thm:1.7.iv#weights-witness
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#proof-thm-1.7-iv@L2534-L2537 | all directed paths from x_0 lie in M-hat_{0,inf} (as in the previous paragraph)
EDGE: thm:1.6 | source/paper.txt#proof-thm-1.7-iv@L2537-L2540 | X(1) computed from the Busemann property
EDGE: thm:1.7.iv#bead-positive | source/paper.txt#proof-thm-1.7-iv@L2531-L2534 | D = d_i has positive probability
EDGE: thm:1.7.iv#weights-witness | source/paper.txt#proof-thm-1.7-iv@L2528-L2532 | a_i, b_i
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by D); thm:1.7.iv in slice A has DEPS thm:1.7.iv#proof. Remark 4.0: the only argument in Section 4 depending on (1.3)-(1.5).

NODE: def:4.4#barred-objects
KIND: definition
TITLE: Reflected objects: (M-bar_{-inf,inf}, lambda-bar_0) = (phi(M_{-inf,inf}), phi(lambda_0)) and the barred counterparts of x_k, beta_k, beta_k^R, M-hat_{k,inf}, tau_k
STATEMENT_SOURCE: source/paper.txt#sec-4.4-intro@L2546-L2572
PROOF_SOURCE: -
CONTRACT_ID: E.def.4_4.barred
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega* the dual weights (2.12) (satisfies (1.3)-(1.5)); (M_{-inf,inf}, lambda_0) the Omega-weighted whole-plane map; phi the reflection of Lemma 2.14
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: (M-bar_{-inf,inf}, lambda-bar_0) := (phi(M_{-inf,inf}), phi(lambda_0)) is the infinite Omega*-weighted map; the objects x-bar_k, beta-bar_k, beta-bar_k^R, (M-hat-bar_{k,inf}, lambda-bar_k), tau-bar_k, k in Z, are the objects x_k, beta_k, beta_k^R, (M-hat_{k,inf}, lambda_k), tau_k of Sections 4.1 defined in this map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.dual, claim:2.13#dual-properties, lem:2.14, def:LocalMap.mirror, def:xk, def:betaV, def:hatMap, def:tauK
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.dual | source/paper.txt#sec-4.4-intro@L2546-L2548 | the dual set of weights Omega* of (2.12)
EDGE: claim:2.13#dual-properties | source/paper.txt#sec-4.4-intro@L2546-L2549 | Omega* satisfies (1.3)-(1.5), so Section 4.1 objects exist for the Omega*-map
EDGE: lem:2.14 | source/paper.txt#sec-4.4-intro@L2548-L2551 | phi(M_{-inf,inf}) is the infinite Omega*-weighted map
EDGE: def:LocalMap.mirror | source/paper.txt#sec-4.4-intro@L2548-L2551 | phi acts on maps as the mirror
EDGE: def:xk | source/paper.txt#sec-4.4-intro@L2560-L2562 | barred counterparts of x_k
EDGE: def:betaV | source/paper.txt#sec-4.4-intro@L2562-L2564 | barred counterparts of beta_k
EDGE: def:hatMap | source/paper.txt#sec-4.4-intro@L2564-L2566 | barred counterparts of M-hat_{k,inf}
EDGE: def:tauK | source/paper.txt#sec-4.4-intro@L2566-L2568 | barred counterparts of tau_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition-level node: 'the same counterpart objects, adding a bar'. The paragraph fixing a single q for the whole subsection (L2554-2559) is a convention (coverage inv:L2554:fix-q, EXCLUDED); its consequence q <-> q-bar is arg:4.9#q-flip.

NODE: def:4.4#beta-V-identities
KIND: step
TITLE: beta_{-1}^V = beta_{tau_{-1}}, beta_0^V = beta_0, and beta_1^V := beta_{tau_1} is the leftmost directed path in M_{-inf,inf} from x_1 to infinity
STATEMENT_SOURCE: source/paper.txt#sec-4.4-betaV@L2573-L2578
PROOF_SOURCE: source/paper.txt#sec-4.4-betaV@L2573-L2578
CONTRACT_ID: E.step.4_4.betaV
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: beta_{-1}^V = beta_{tau_{-1}} and beta_0^V = beta_0; beta_1^V := beta_{tau_1} is the leftmost directed path in M_{-inf,inf} from x_1 to infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:beta0V, def:betaV, def:4.1#beta-in-Mn, def:tauK, lem:4.3, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:beta0V | source/paper.txt#sec-4.4-betaV@L2573-L2576 | beta_{-1}^V, beta_0^V of Section 1
EDGE: def:betaV | source/paper.txt#sec-4.4-betaV@L2576-L2578 | beta_n of (4.1)
EDGE: def:4.1#beta-in-Mn | source/paper.txt#sec-4.4-betaV@L2576-L2577 | beta_n is also the leftmost path in M_{n,inf}, so beta_0 = beta_0^V
EDGE: def:tauK | source/paper.txt#sec-4.4-betaV@L2576-L2578 | tau_{-1}, tau_1 of (4.2): lambda_{tau_k}^- = x_k
EDGE: lem:4.3 | source/paper.txt#sec-4.4-betaV@L2576-L2578 | tau_{-1} = T_1 and lambda_{tau_k}^- = x_k identify the starting vertices
EDGE: def:xk | source/paper.txt#sec-4.4-betaV@L2577-L2578 | x_1 = lambda_0^+, x_{-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6 (last sentence: Y_{-1} =d Y 'uses beta_{-1}^V = beta_{tau_{-1}}'): the identity is asserted ('Then we have') without proof; for k=-1 it needs that the leftmost path in M_{-inf,inf} from x_{-1} lies in M_{0,inf} (cf. def:4.1#beta-in-Mn and Lemma 4.3).

NODE: arg:4.9#paths-from-x-in-hat
KIND: step
TITLE: Argument 4.9, first sentence: for k >= 0 every directed path in M_{0,inf} starting from x_k lies in M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2597-L2599
PROOF_SOURCE: source/paper.txt#arg-4.9@L2597-L2599
CONTRACT_ID: E.step.arg4_9.paths_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely; for every k in Z>=0
SOURCE_CONCLUSION: all directed paths in M_{0,inf} starting from x_k, k >= 0, are contained (vertices and edges) in M-hat_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:4.2#edge-level, def:xk, def:1.2.lrpaths, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#arg-4.9@L2597-L2598 | 'Thanks to Lemma 4.2'
EDGE: lem:4.2#edge-level | source/paper.txt#arg-4.9@L2597-L2598 | edge-level form of Lemma 4.2 (S4-P1)
EDGE: def:xk | source/paper.txt#arg-4.9@L2597-L2598 | the vertices x_k
EDGE: def:1.2.lrpaths | source/paper.txt#arg-4.9@L2597-L2598 | x_k lies on {lambda_0} u beta_0^R, reachable from x_0 = lambda_0^- (k >= 0)
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2597-L2598 | M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1 / S4-P6(1): Lemma 4.2 is stated for vertices reachable from lambda_0^- = x_0; the extension to paths from x_k (k >= 1) needs the concatenation x_0 -> x_k along {lambda_0} u beta_0^R, and the edge-level form lem:4.2#edge-level. Neither is written.

NODE: arg:4.9#properties-of-hat
KIND: step
TITLE: Argument 4.9: for k >= 0, Theorems 1.6, 1.7 and the results of Section 4.3 are properties of M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2599-L2601
PROOF_SOURCE: source/paper.txt#arg-4.9@L2599-L2601
CONTRACT_ID: E.step.arg4_9.props_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k in Z>=0 (resp. k >= 1 for slices and increments)
SOURCE_CONCLUSION: the existence of X|[0,inf) (Thm 1.6), Thm 1.7(i)-(iv) for the increments X(k)-X(k-1), k >= 1, and Lemmas 4.4, 4.7, 4.8 restricted to k >= 0 (resp. k >= 1) are properties of the quadrant class (M-hat_{0,inf}, lambda_0) together with its right boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: arg:4.9#paths-from-x-in-hat, thm:1.6, thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv, lem:4.4, lem:4.7, lem:4.8, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: arg:4.9#paths-from-x-in-hat | source/paper.txt#arg-4.9@L2597-L2599 | XDP distances from x_k, k >= 0, are computed inside M-hat_{0,inf}
EDGE: thm:1.6 | source/paper.txt#arg-4.9@L2599-L2600 | Theorem 1.6
EDGE: thm:1.7.i | source/paper.txt#arg-4.9@L2599-L2600 | Theorem 1.7(i)
EDGE: thm:1.7.ii | source/paper.txt#arg-4.9@L2599-L2600 | Theorem 1.7(ii)
EDGE: thm:1.7.iii | source/paper.txt#arg-4.9@L2599-L2600 | Theorem 1.7(iii)
EDGE: thm:1.7.iv | source/paper.txt#arg-4.9@L2599-L2600 | Theorem 1.7(iv)
EDGE: lem:4.4 | source/paper.txt#arg-4.9@L2599-L2601 | results of the last subsection
EDGE: lem:4.7 | source/paper.txt#arg-4.9@L2599-L2601 | results of the last subsection
EDGE: lem:4.8 | source/paper.txt#arg-4.9@L2599-L2601 | results of the last subsection
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2599-L2601 | M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(2): 'can be stated as properties of M-hat_{0,inf}' is literally true only for the parts that see k >= 0 (existence of X|[0,inf), Lemma 4.4 for k >= 0, Lemmas 4.7/4.8 and Thm 1.7(i)-(iii) for k >= 1, (iv) for X(1)); Lemma 4.5 is not a property of M-hat (its M^L_{x_k} contains the part of M_{0,inf} outside M-hat).

NODE: arg:4.9#strong-markov-forward
KIND: step
TITLE: Argument 4.9: (M-hat_{tau_1,inf}, lambda_{tau_1}) has the law of (M-hat_{0,inf}, lambda_0), so the properties also hold for M-hat_{tau_1,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2601-L2604
PROOF_SOURCE: source/paper.txt#arg-4.9@L2601-L2604
CONTRACT_ID: E.step.arg4_9.sm_forward
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: (M-hat_{tau_1,inf}, lambda_{tau_1}) =d (M-hat_{0,inf}, lambda_0) as rooted classes; hence every almost sure property of the quadrant class of arg:4.9#properties-of-hat holds almost surely for M-hat_{tau_1,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#stopping-time, lem:4.3, ext:strong-markov-walk, prop:4.1#IS-3prime-shift, arg:4.9#properties-of-hat
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#stopping-time | source/paper.txt#arg-4.9@L2601-L2603 | tau_1 is an a.s. finite stopping time of Z on [0,inf)
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2601-L2603 | 'It then follows from Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#arg-4.9@L2602-L2603 | strong Markov property of Z at tau_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#arg-4.9@L2601-L2603 | M-hat_{n,inf} is the same measurable functional of the shifted walk for every n
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2599-L2603 | the properties being transferred
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(3): the transported object is the rooted quadrant class; the paper does not say that the statement is a law equality of Phi(theta_{tau_1} Z) and Phi(Z).

NODE: arg:4.9#dual-weights-version
KIND: step
TITLE: Argument 4.9: Omega* satisfies (1.3)-(1.5), so the properties hold for the reflected quadrant class M-hat-bar_{tau-bar_1,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2604-L2607
PROOF_SOURCE: source/paper.txt#arg-4.9@L2604-L2607
CONTRACT_ID: E.step.arg4_9.dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the properties of arg:4.9#properties-of-hat hold for the Omega*-quadrant class (M-hat-bar_{tau-bar_1,inf}, lambda-bar_{tau-bar_1}) with q-bar in place of q (the Omega*-map law is the image of the Omega-map law under mirror, so the geometric functional of the class agrees almost surely with the walk-built map)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim:2.13#dual-properties, def:Weights.dual, lem:2.14, def:4.4#barred-objects, arg:4.9#properties-of-hat, arg:4.9#strong-markov-forward
ROUTES: -
ROUTE_FOR: -
EDGE: claim:2.13#dual-properties | source/paper.txt#arg-4.9@L2604-L2605 | Omega* satisfies (1.3)-(1.5), nu* of (2.13)
EDGE: def:Weights.dual | source/paper.txt#arg-4.9@L2604-L2605 | dual weights
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2604-L2606 | the Omega*-map is the reflected Omega-map (law equality)
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2604-L2607 | barred objects of the Omega*-map
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2604-L2605 | properties transferred (for Omega*)
EDGE: arg:4.9#strong-markov-forward | source/paper.txt#arg-4.9@L2604-L2606 | the forward transfer for Omega*
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(4): needs Lemma 2.14 again as a law equality; the class mirror(m) has law mu_{Omega*} and the geometric functional M-hat_{tau_1,inf} of a class equals the walk-built one a.s. under mu_{Omega*}.

NODE: arg:4.9#reflection-identity
KIND: step
TITLE: Argument 4.9: phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} (as unrooted maps with boundaries)
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2607-L2609
PROOF_SOURCE: source/paper.txt#arg-4.9@L2607-L2609
CONTRACT_ID: E.step.arg4_9.refl_id
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: phi(x_1) = x-bar_1, phi(beta_1^V) = beta-bar_0^R, phi(beta_0^R) = beta-bar_1^V and phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf}; the equality is of maps with their two boundary paths, up to the re-rooting at the first edge of the other boundary (the root of M-hat_{tau_1,inf} is lambda_{tau_1} = beta_0^R(1))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.4#beta-V-identities, def:4.4#barred-objects, lem:2.14, def:LocalMap.mirror, lem:4.3, def:xk, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.4#beta-V-identities | source/paper.txt#arg-4.9@L2577-L2589 | beta_1^V = beta_{tau_1}
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2583-L2589 | barred objects
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2583-L2589 | phi(lambda_0) = lambda-bar_0 and phi exchanges leftmost and rightmost
EDGE: def:LocalMap.mirror | source/paper.txt#arg-4.9@L2583-L2589 | phi acts as mirror
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2583-L2589 | lambda_{tau_1} = beta_0^R(1): the root of M-hat_{tau_1,inf}
EDGE: def:xk | source/paper.txt#arg-4.9@L2583-L2589 | phi(x_1) = x-bar_1
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2583-L2589 | M-hat_{tau_1,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P5: phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} holds only as unrooted maps: phi reverses orientation, so phi(lambda_{tau_1}) is the first edge of the LEFT boundary of M-hat-bar while its root lambda-bar_{tau-bar_1} is the rightmost edge out of x-bar_1; a Lean statement must use the involution dagger of S4 (mirror followed by re-rooting) (IS-4), not mirror alone.

NODE: arg:4.9#IS-4
KIND: step
TITLE: IS-4 (quadrant reflection symmetry): the quadrant law is invariant under dagger (mirror and re-rooting at the other boundary), up to Omega <-> Omega*
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2605-L2612
PROOF_SOURCE: source/paper.txt#arg-4.9@L2605-L2612
CONTRACT_ID: E.step.arg4_9.IS4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: laws on LocalMap
SOURCE_CONCLUSION: (P-hat_Omega).map dagger = P-hat_{Omega*} as laws of rooted classes, where dagger(Q) := mirror(Q) re-rooted at the mirror image of the first edge of the left boundary of Q
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1, arg:4.9#strong-markov-forward, arg:4.9#reflection-identity, lem:2.14, def:Weights.dual
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1 | source/paper.txt#arg-4.9@L2605-L2606 | law of M-hat_{tau_1,inf} is the quadrant law (for Omega and for Omega*)
EDGE: arg:4.9#strong-markov-forward | source/paper.txt#arg-4.9@L2601-L2606 | H_* mu_Omega = P-hat_Omega with H = (M-hat_{tau_1,inf}, lambda_{tau_1})
EDGE: arg:4.9#reflection-identity | source/paper.txt#arg-4.9@L2607-L2609 | H(mirror m) = dagger(H(m))
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2609-L2612 | mirror_* mu_Omega = mu_{Omega*}
EDGE: def:Weights.dual | source/paper.txt#arg-4.9@L2604-L2606 | Omega*
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P5, S4-Q3 (intermediate statement IS-4, not stated in the paper): P-hat_{Omega*} = H_* mu_{Omega*} = H_*(mirror_* mu_Omega) = (H o mirror)_* mu_Omega = (dagger o H)_* mu_Omega = dagger_* P-hat_Omega. S4-Q3: orchestrator may AUTO-approve this re-routing (all frozen statements kept).

NODE: arg:4.9#reflect-dictionary
KIND: step
TITLE: Argument 4.9: dictionary between right-boundary data of M-hat-bar_{tau-bar_1,inf} and left-boundary data of M-hat_{tau_1,inf}, with q-bar <-> q
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2609-L2612
PROOF_SOURCE: source/paper.txt#arg-4.9@L2609-L2612
CONTRACT_ID: E.step.arg4_9.dictionary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: under dagger, the vertices x-bar_{1+j}, j >= 0, of the right boundary of M-hat-bar_{tau-bar_1,inf} correspond to the j-th vertex of beta_{tau_1} (the left boundary of M-hat_{tau_1,inf}); q-bar-most XDP geodesics from them correspond to q-most geodesics, slices to slices, and the reflected properties are stated for the left boundary vertices of M-hat_{tau_1,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: arg:4.9#reflection-identity, arg:4.9#IS-4, def:4.4#barred-objects, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: arg:4.9#reflection-identity | source/paper.txt#arg-4.9@L2609-L2610 | phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf}
EDGE: arg:4.9#IS-4 | source/paper.txt#arg-4.9@L2609-L2612 | reflected counterparts of the properties of the quadrant class
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2609-L2612 | barred vertices and paths
EDGE: def:IsQMostGeodesic | source/paper.txt#arg-4.9@L2609-L2612 | q-most geodesics exchanged with q-bar-most under reflection
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(6): the paper says only 'applying the reflection symmetry then gives reflected counterparts'; the object transported (left boundary path and vertices, q <-> q-bar) is not named.

NODE: arg:4.9#strong-markov-back
KIND: step
TITLE: Argument 4.9: the reflected properties hold for M-hat_{0,inf}, stated for y_k, k >= 0 (strong Markov at tau_1 again)
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2612-L2616
PROOF_SOURCE: source/paper.txt#arg-4.9@L2612-L2616
CONTRACT_ID: E.step.arg4_9.sm_back
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the reflected properties, being almost sure properties of the quadrant class and its left boundary, hold for (M-hat_{0,inf}, lambda_0) with left boundary beta_0, stated for the vertices y_k = beta_0(k), k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, ext:strong-markov-walk, prop:4.1#IS-3prime-shift, def:betaV, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2612-L2615 | 'Using Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#arg-4.9@L2612-L2615 | strong Markov property of Z at tau_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#arg-4.9@L2612-L2615 | M-hat_{n,inf} and beta_n are the same functionals of the shifted walk
EDGE: def:betaV | source/paper.txt#arg-4.9@L2612-L2616 | beta_{tau_1} <-> beta_0 under the shift
EDGE: def:yVtx | source/paper.txt#arg-4.9@L2615-L2616 | vertices y_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(7): the strong Markov transfer is now for a property of the quadrant class together with its left boundary (beta_{tau_1}), which the paper does not say.

NODE: arg:4.9#IS-5
KIND: step
TITLE: IS-5 (transport): an almost sure property of the Omega*-quadrant class transports to the corresponding property of the left boundary y_k of M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2597-L2618
PROOF_SOURCE: source/paper.txt#arg-4.9@L2597-L2618
CONTRACT_ID: E.step.arg4_9.IS5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: measurable sets E of quadrant classes
SOURCE_CONCLUSION: if E is a measurable set of quadrant classes with P-hat_{Omega*}(E) = 1 then P-hat_Omega(dagger^{-1} E) = 1; applied to the properties of Theorem 1.6, Theorem 1.7(i)-(iv), Lemmas 4.4, 4.7, 4.8 for Omega* this gives the corresponding properties of the left boundary vertices y_k, k >= 0, of M-hat_{0,inf}, with q in place of q-bar
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: arg:4.9#IS-4, arg:4.9#dual-weights-version, arg:4.9#reflect-dictionary, arg:4.9#strong-markov-back
ROUTES: -
ROUTE_FOR: -
EDGE: arg:4.9#IS-4 | source/paper.txt#arg-4.9@L2605-L2612 | dagger-invariance of the quadrant law
EDGE: arg:4.9#dual-weights-version | source/paper.txt#arg-4.9@L2604-L2607 | the properties hold a.s. for the Omega*-quadrant class
EDGE: arg:4.9#reflect-dictionary | source/paper.txt#arg-4.9@L2609-L2612 | dictionary between right and left boundary data
EDGE: arg:4.9#strong-markov-back | source/paper.txt#arg-4.9@L2612-L2616 | from M-hat_{tau_1,inf} back to M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6, S4-Q3 (intermediate statement IS-5, not stated in the paper): Argument 4.9 is a proof pattern; the clean content is IS-4 plus this transport lemma.

NODE: arg:4.9#paths-from-y-in-hat
KIND: step
TITLE: Argument 4.9, last sentence: for k >= 0 every directed path in M_{0,inf} starting from y_k lies in M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2616-L2618
PROOF_SOURCE: source/paper.txt#arg-4.9@L2616-L2618
CONTRACT_ID: E.step.arg4_9.paths_y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely; for every k in Z>=0
SOURCE_CONCLUSION: all directed paths in M_{0,inf} starting from y_k, k >= 0, are contained in M-hat_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:4.2#edge-level, def:yVtx, def:4.1#beta-in-Mn, def:hatMap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#arg-4.9@L2616-L2618 | 'we use Lemma 4.2 again'
EDGE: lem:4.2#edge-level | source/paper.txt#arg-4.9@L2616-L2618 | edge-level form
EDGE: def:yVtx | source/paper.txt#arg-4.9@L2616-L2618 | y_k are vertices of beta_0 in M-hat_{0,inf}, reachable from y_0 = x_0
EDGE: def:4.1#beta-in-Mn | source/paper.txt#arg-4.9@L2616-L2618 | beta_0 = beta_0^V lies in M-hat_{0,inf} (it is included in the definition)
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2616-L2618 | M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-P1 applies as for arg:4.9#paths-from-x-in-hat (edge-level form; y_k is reachable from x_0 along beta_0).

NODE: arg:4.9#q-flip
KIND: step
TITLE: Argument 4.9, final paragraph: q-most becomes q-bar-most after reflection; since q is arbitrary, all results of Section 4.4 hold under the q-most convention
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2619-L2622
PROOF_SOURCE: source/paper.txt#arg-4.9@L2619-L2622
CONTRACT_ID: E.step.arg4_9.qflip
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: q in {L,R}; {q-bar} = {L,R} minus {q}
SOURCE_CONCLUSION: reflection exchanges the leftmost and rightmost conventions (q -> q-bar); as q in {L,R} is arbitrary so is q-bar, hence the reflected results are again stated for an arbitrary q-most convention
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsQMostGeodesic, arg:4.9#reflection-identity
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#arg-4.9@L2619-L2622 | q-most geodesic convention
EDGE: arg:4.9#reflection-identity | source/paper.txt#arg-4.9@L2619-L2621 | reflection exchanges leftmost and rightmost
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention step; XDP kind (LDP/SDP) is preserved by reflection since directed paths and lengths are preserved.

NODE: arg:4.9
KIND: claim
TITLE: Argument 4.9 (general reflection argument): results of Sections 4.2-4.3 for k >= 0 transfer, via Lemma 4.2, strong Markov at tau_1 and the reflection of Lemma 2.14, to left-boundary data y_k of M-hat_{0,inf} and M_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2597-L2622
PROOF_SOURCE: source/paper.txt#arg-4.9-proof@L2597-L2622
CONTRACT_ID: paper.argument_4_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k in Z>=0
SOURCE_CONCLUSION: the results of Theorems 1.6, 1.7 and Section 4.3 for the right boundary vertices x_k, k >= 0, hold, under the q-most convention, for the left boundary vertices y_k, k >= 0 (reflected counterparts), as properties of M-hat_{0,inf} and then of M_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: arg:4.9#paths-from-x-in-hat, arg:4.9#IS-5, arg:4.9#paths-from-y-in-hat, arg:4.9#q-flip
ROUTES: -
ROUTE_FOR: -
EDGE: arg:4.9#paths-from-x-in-hat | source/paper.txt#arg-4.9@L2597-L2599 | first sentence
EDGE: arg:4.9#IS-5 | source/paper.txt#arg-4.9@L2599-L2616 | the transport chain (strong Markov, dual weights, reflection, strong Markov)
EDGE: arg:4.9#paths-from-y-in-hat | source/paper.txt#arg-4.9@L2616-L2618 | last sentence
EDGE: arg:4.9#q-flip | source/paper.txt#arg-4.9@L2619-L2622 | final paragraph
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof pattern, not a theorem; modelled by its steps (S4-P5, S4-P6, IS-4, IS-5). Consumed by Lemma 4.10, the proof of Prop 1.8 and Lemma 4.12. No cycle: prop:4.1#proof does not use it.

NODE: lem:4.10#unique-from-y
KIND: step
TITLE: Lemma 4.10 (first claim): a unique q-most XDP geodesic P^q_{y_k} in M_{0,inf} from y_k to infinity, for every k >= 0
STATEMENT_SOURCE: source/paper.txt#lem-4.10@L2624-L2628
PROOF_SOURCE: source/paper.txt#lem-4.10@L2624-L2628
CONTRACT_ID: E.step.lem4_10.unique
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; for each k in Z>=0 (printed Z; typo, S4-T2)
SOURCE_CONCLUSION: for every k in Z>=0 there is a unique q-most XDP geodesic P^q_{y_k} in M_{0,inf} from y_k to infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, arg:4.9, def:yVtx, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#lem-4.10@L2624-L2625 | 'Combining Lemma 4.4 ...'
EDGE: arg:4.9 | source/paper.txt#lem-4.10@L2624-L2625 | '... with Argument 4.9'
EDGE: def:yVtx | source/paper.txt#lem-4.10@L2626-L2627 | vertices y_k
EDGE: def:IsQMostGeodesic | source/paper.txt#lem-4.10@L2626-L2627 | q-most XDP geodesic
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-T2 / E-cand-4 (CONFIRMED): 'for each k in Z' is read k in Z>=0 (y_k defined for k >= 0 only).

NODE: lem:4.10#coalescence-from-y
KIND: step
TITLE: Lemma 4.10 (second claim): the geodesics P^q_{y_k}, k >= 0, coalesce
STATEMENT_SOURCE: source/paper.txt#lem-4.10@L2627-L2630
PROOF_SOURCE: source/paper.txt#lem-4.10@L2627-L2630
CONTRACT_ID: E.step.lem4_10.coalescence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; for any k, k' in Z>=0 there exist theta-bar_k, theta-bar'_{k'}
SOURCE_CONCLUSION: for any k, k' in Z>=0 there exist theta-bar_k, theta-bar'_{k'} in Z>=0 with P^q_{y_k}(t + theta-bar_k) = P^q_{y_k'}(t + theta-bar'_{k'}) for every t in Z>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, arg:4.9, def:yVtx, lem:4.10#unique-from-y
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#lem-4.10@L2624-L2625 | coalescence part of Lemma 4.4
EDGE: arg:4.9 | source/paper.txt#lem-4.10@L2624-L2625 | transport to y_k
EDGE: def:yVtx | source/paper.txt#lem-4.10@L2627-L2628 | vertices y_k
EDGE: lem:4.10#unique-from-y | source/paper.txt#lem-4.10@L2626-L2628 | the geodesics that coalesce
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Bars and primes lost in the transcript; read in the PDF (p. 42). S4-P9(i): the pair depends on (k, k').

NODE: lem:4.10
KIND: lemma
TITLE: Lemma 4.10: unique q-most XDP geodesics P^q_{y_k} from y_k, k >= 0, and they coalesce
STATEMENT_SOURCE: source/paper.txt#lem-4.10@L2626-L2630
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L2624-L2632
CONTRACT_ID: paper.lemma_4_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k, k' in Z>=0
SOURCE_CONCLUSION: almost surely, for each k in Z>=0 there is a unique q-most XDP geodesic P^q_{y_k} in M_{0,inf} from y_k to infinity; for any k, k' in Z>=0 there exist theta-bar_k, theta-bar'_{k'} in Z>=0 with P^q_{y_k}(t + theta-bar_k) = P^q_{y_k'}(t + theta-bar'_{k'}) for each t in Z>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.10#unique-from-y, lem:4.10#coalescence-from-y, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.10#unique-from-y | source/paper.txt#lem-4.10@L2624-L2628 | first claim
EDGE: lem:4.10#coalescence-from-y | source/paper.txt#lem-4.10@L2624-L2630 | second claim
EDGE: def:yVtx | source/paper.txt#lem-4.10@L2626-L2627 | vertices y_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a frozen anchor; consumed by (4.6), Def 4.11, Prop 1.8(v) and Lemma 4.12. Typo S4-T2.

NODE: prop:1.8.exists_y#proof
KIND: step
TITLE: Proof of Prop 1.8, existence of Y: Theorem 1.6 combined with Argument 4.9
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2638
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2638
CONTRACT_ID: E.proof.prop1_8.exists_y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; y_k vertices of beta_0^V
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the Busemann function Y : Z>=0 -> Z of M_{0,inf} along {y_k}_{k>=0} exists in the sense of Definition 1.5
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6, arg:4.9, def:yVtx, def:BusemannAlong, def:BusemannExists
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6 | source/paper.txt#proof-prop-1.8@L2634-L2635 | 'Combining Theorem 1.6'
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8@L2634-L2635 | 'with Argument 4.9 gives the existence of the Busemann function Y'
EDGE: def:yVtx | source/paper.txt#proof-prop-1.8@L2634-L2635 | Y is along {y_k}
EDGE: def:BusemannAlong | source/paper.txt#proof-prop-1.8@L2634-L2635 | Busemann function along a vertex sequence
EDGE: def:BusemannExists | source/paper.txt#proof-prop-1.8@L2634-L2635 | existence in the sense of Definition 1.5
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.exists_y in slice A has DEPS prop:1.8.exists_y#proof. The Busemann predicate is for M_{0,inf} (finite XDP values, AUTO-5), transported from the Omega*-quadrant data by arg:4.9.

NODE: prop:1.8.i#proof
KIND: step
TITLE: Proof of Prop 1.8(i): Theorem 1.7(i) combined with Argument 4.9
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
CONTRACT_ID: E.proof.prop1_8.i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; Y the Busemann function of M_{0,inf} along {y_k}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the increments {Y(k) - Y(k-1)}_{k>=1} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.i, arg:4.9, prop:1.8.exists_y#proof, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.i | source/paper.txt#proof-prop-1.8@L2636-L2639 | 'Combining Theorem 1.7 with Argument 4.9 further shows that Y satisfies Properties (i)-(iv)'
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8@L2636-L2639 | transport of Theorem 1.7 to y_k
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8@L2634-L2636 | Y exists
EDGE: def:yVtx | source/paper.txt#proof-prop-1.8@L2636-L2639 | Y along {y_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.i in slice A has DEPS prop:1.8.i#proof. Property (i) as printed in Prop 1.8 (S4-T3 for (ii): 'stationary' read as identically distributed, as in Thm 1.7(ii)).

NODE: prop:1.8.ii#proof
KIND: step
TITLE: Proof of Prop 1.8(ii): Theorem 1.7(ii) combined with Argument 4.9
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
CONTRACT_ID: E.proof.prop1_8.ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; Y the Busemann function of M_{0,inf} along {y_k}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the increments {Y(k) - Y(k-1)}_{k>=1} all have the same distribution
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.ii, arg:4.9, prop:1.8.exists_y#proof, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.ii | source/paper.txt#proof-prop-1.8@L2636-L2639 | 'Combining Theorem 1.7 with Argument 4.9 further shows that Y satisfies Properties (i)-(iv)'
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8@L2636-L2639 | transport of Theorem 1.7 to y_k
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8@L2634-L2636 | Y exists
EDGE: def:yVtx | source/paper.txt#proof-prop-1.8@L2636-L2639 | Y along {y_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.ii in slice A has DEPS prop:1.8.ii#proof. Property (ii) as printed in Prop 1.8 (S4-T3 for (ii): 'stationary' read as identically distributed, as in Thm 1.7(ii)).

NODE: prop:1.8.iii#proof
KIND: step
TITLE: Proof of Prop 1.8(iii): Theorem 1.7(iii) combined with Argument 4.9
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
CONTRACT_ID: E.proof.prop1_8.iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; Y the Busemann function of M_{0,inf} along {y_k}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: in the LDP case Y(k) - Y(k-1) <= -1 for all k >= 1; in the SDP case Y(k) - Y(k-1) >= -1 for all k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.iii, arg:4.9, prop:1.8.exists_y#proof, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.iii | source/paper.txt#proof-prop-1.8@L2636-L2639 | 'Combining Theorem 1.7 with Argument 4.9 further shows that Y satisfies Properties (i)-(iv)'
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8@L2636-L2639 | transport of Theorem 1.7 to y_k
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8@L2634-L2636 | Y exists
EDGE: def:yVtx | source/paper.txt#proof-prop-1.8@L2636-L2639 | Y along {y_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.iii in slice A has DEPS prop:1.8.iii#proof. Property (iii) as printed in Prop 1.8 (S4-T3 for (ii): 'stationary' read as identically distributed, as in Thm 1.7(ii)).

NODE: prop:1.8.iv#proof
KIND: step
TITLE: Proof of Prop 1.8(iv): Theorem 1.7(iv) combined with Argument 4.9
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2636-L2639
CONTRACT_ID: E.proof.prop1_8.iv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; Y the Busemann function of M_{0,inf} along {y_k}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the support of Y(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.iv, arg:4.9, prop:1.8.exists_y#proof, def:yVtx
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.iv | source/paper.txt#proof-prop-1.8@L2636-L2639 | 'Combining Theorem 1.7 with Argument 4.9 further shows that Y satisfies Properties (i)-(iv)'
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8@L2636-L2639 | transport of Theorem 1.7 to y_k
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8@L2634-L2636 | Y exists
EDGE: def:yVtx | source/paper.txt#proof-prop-1.8@L2636-L2639 | Y along {y_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.iv in slice A has DEPS prop:1.8.iv#proof. Property (iv) as printed in Prop 1.8 (S4-T3 for (ii): 'stationary' read as identically distributed, as in Thm 1.7(ii)).

NODE: prop:1.8.v#geodesics-in-hat
KIND: step
TITLE: Prop 1.8(v): the q-most geodesics P^q_{x_k}, P^q_{y_k} (k >= 0) lie in M-hat_{0,inf}, and P^q_{x_0} = P^q_{y_0}
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2640-L2643
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2640-L2643
CONTRACT_ID: E.step.prop1_8.v.in_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k in Z>=0
SOURCE_CONCLUSION: for all k >= 0 the paths P^q_{x_k} (Lemma 4.4) and P^q_{y_k} (Lemma 4.10) lie in M-hat_{0,inf}; since x_0 = y_0, P^q_{x_0} = P^q_{y_0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, lem:4.10, lem:4.2, arg:4.9#paths-from-x-in-hat, arg:4.9#paths-from-y-in-hat
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#proof-prop-1.8-v@L2640-L2641 | P^q_{x_k}
EDGE: lem:4.10 | source/paper.txt#proof-prop-1.8-v@L2640-L2641 | P^q_{y_k}
EDGE: lem:4.2 | source/paper.txt#proof-prop-1.8-v@L2641-L2642 | 'These paths all lie in M-hat_{0,inf} by Lemma 4.2'
EDGE: arg:4.9#paths-from-x-in-hat | source/paper.txt#proof-prop-1.8-v@L2641-L2642 | paths from x_k
EDGE: arg:4.9#paths-from-y-in-hat | source/paper.txt#proof-prop-1.8-v@L2641-L2642 | paths from y_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Part of the proof of Prop 1.8(v), L2640-2649.

NODE: prop:1.8.v#sides-of-P0
KIND: step
TITLE: Prop 1.8(v): P^q_{x_k}, k >= 0, lie weakly to the right and P^q_{y_k}, k >= 0, weakly to the left of P^q_{x_0} = P^q_{y_0} in M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2643-L2646
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2643-L2646
CONTRACT_ID: E.step.prop1_8.v.sides
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k in Z>=0
SOURCE_CONCLUSION: all P^q_{x_k}, k >= 0 (resp. P^q_{y_k}, k >= 0) lie weakly to the right (resp. left) of P^q_{x_0} = P^q_{y_0} in M-hat_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.v#geodesics-in-hat, lem:4.4, lem:4.10, lem:4.4#suffix-property, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.v#geodesics-in-hat | source/paper.txt#proof-prop-1.8-v@L2643-L2644 | the paths lie in M-hat_{0,inf}
EDGE: lem:4.4 | source/paper.txt#proof-prop-1.8-v@L2643-L2645 | 'uniqueness of infinite q-most XDP geodesics'
EDGE: lem:4.10 | source/paper.txt#proof-prop-1.8-v@L2643-L2645 | uniqueness for the P^q_{y_k}
EDGE: lem:4.4#suffix-property | source/paper.txt#proof-prop-1.8-v@L2643-L2645 | suffix property of q-most geodesics (S4-P9(ii))
EDGE: def:IsQMostGeodesic | source/paper.txt#proof-prop-1.8-v@L2643-L2645 | q-most geodesics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(i), S4-P9(ii): 'follows from the uniqueness of infinite q-most XDP geodesics' needs non-crossing plus the suffix property of q-most geodesics (a more-left geodesic from a vertex on P concatenated with the prefix would be a more-left geodesic from the start).

NODE: prop:1.8.v#X-determined
KIND: step
TITLE: Prop 1.8(v): Lemma 4.8 implies that X|[0,inf) is determined by P^q_{x_k}, k >= 0
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2646-L2648
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2646-L2648
CONTRACT_ID: E.step.prop1_8.v.X_det
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: X|[0,inf) is a (measurable) function of the geodesics (P^q_{x_k})_{k>=0}: X(k)-X(k-1) = theta_k - theta_k^- for k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8, thm:1.6, prop:1.8.v#geodesics-in-hat
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8 | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | (4.5): X(k) - X(k-1) = theta_k - theta_k^-
EDGE: thm:1.6 | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | X
EDGE: prop:1.8.v#geodesics-in-hat | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | P^q_{x_k}, k >= 0, in M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: theta_k, theta_k^- are functions of P^q_{x_{k-1}}, P^q_{x_k} by (4.4).

NODE: prop:1.8.v#Y-determined
KIND: step
TITLE: Prop 1.8(v): Lemma 4.8 with Argument 4.9 implies that Y is determined by P^q_{y_k}, k >= 0
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2646-L2649
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2646-L2649
CONTRACT_ID: E.step.prop1_8.v.Y_det
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: Y is a (measurable) function of the geodesics (P^q_{y_k})_{k>=0}: Y(k)-Y(k-1) = theta-bar_k - theta-bar_k^- for k >= 1 (reflected Lemma 4.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.8, arg:4.9, eq:4.6, lem:4.10, prop:1.8.exists_y#proof, prop:1.8.v#geodesics-in-hat
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.8 | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | (4.5)
EDGE: arg:4.9 | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | 'combining Lemma 4.8 with Argument 4.9'
EDGE: eq:4.6 | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | theta-bar_k, theta-bar_k^- of (4.6)
EDGE: lem:4.10 | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | the geodesics P^q_{y_k}
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8-v@L2634-L2638 | Y exists
EDGE: prop:1.8.v#geodesics-in-hat | source/paper.txt#proof-prop-1.8-v@L2646-L2648 | P^q_{y_k} in M-hat_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6 (unstated): the reflected Lemma 4.8, Y(k)-Y(k-1) = theta-bar_k - theta-bar_k^-, is never stated; only 'combining Lemma 4.8 with Argument 4.9'. Used also for Lemma 4.12.

NODE: prop:1.8.v#apply-prop-3.7
KIND: application
TITLE: Prop 1.8(v): independence of Y and X|[0,inf) from the q-most case of Proposition 3.7
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2648-L2649
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2648-L2649
CONTRACT_ID: E.app.prop1_8.v.prop37
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: X|[0,inf), a function of the part of M-hat_{0,inf} weakly right of P^q_{x_0}, and Y, a function of the part weakly left of P^q_{y_0} = P^q_{x_0}, are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.7, prop:1.8.v#sides-of-P0, prop:1.8.v#X-determined, prop:1.8.v#Y-determined
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.7 | source/paper.txt#proof-prop-1.8-v@L2648-L2649 | 'Property (v) then follows from the q-most case of Proposition 3.7'
EDGE: prop:1.8.v#sides-of-P0 | source/paper.txt#proof-prop-1.8-v@L2643-L2646 | the two families lie on the two sides of P^q_{x_0}
EDGE: prop:1.8.v#X-determined | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | X on [0,inf) determined by P^q_{x_k}
EDGE: prop:1.8.v#Y-determined | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | Y determined by P^q_{y_k}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(ii),(iii): applying Prop 3.7 needs (ii) that distances and q-most geodesics computed inside the right (resp. left) side M^R (resp. M^L) of P^q_{x_0} equal those in M-hat (a detour through the other side cannot be shorter than the segment of P^q_{x_0} it replaces) and (iii) that y_k and beta_0 are functions of M^L (the left boundary is shared). All true; (ii) is the step needing a sentence.

NODE: prop:1.8.v#proof
KIND: step
TITLE: Proof of Prop 1.8(v): Y is independent of X|[0,inf) (from Lemma 4.8, Argument 4.9 and Prop 3.7)
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-v@L2640-L2649
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-v@L2640-L2649
CONTRACT_ID: E.proof.prop1_8.v
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; Y and X Busemann functions along {y_k} and {x_k}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the Busemann function Y is independent of the Busemann function X|[0,inf) of Theorem 1.6
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.v#apply-prop-3.7, prop:1.8.exists_y#proof, thm:1.6, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.v#apply-prop-3.7 | source/paper.txt#proof-prop-1.8-v@L2648-L2649 | final application of Proposition 3.7
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8-v@L2634-L2638 | Y exists
EDGE: thm:1.6 | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | X exists
EDGE: def:xk | source/paper.txt#proof-prop-1.8-v@L2640-L2641 | the geodesics from x_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.v in slice A has DEPS prop:1.8.v#proof. The q-most case is used for both q (statement independent of q).

NODE: prop:1.8.z#hat-tau-minus-1
KIND: step
TITLE: Prop 1.8 last statement: the existence of Y and Properties (i)-(iv) hold for M-hat_{tau_{-1},inf}, stated for z_k, k >= 0
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2656
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2656
CONTRACT_ID: E.step.prop1_8.z.hat_tau
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: existence of Y and Properties (i)-(iv), which are properties of (M-hat_{0,inf}, beta_0) (Lemma 4.2 for y_k), hold for (M-hat_{tau_{-1},inf}, beta_{tau_{-1}}); in terms of the vertices z_k = beta_{tau_{-1}}(k), k >= 0, in the setting of M_{tau_{-1},inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: arg:4.9#paths-from-y-in-hat, prop:1.8.exists_y#proof, prop:1.8.i#proof, prop:1.8.ii#proof, prop:1.8.iii#proof, prop:1.8.iv#proof, lem:4.3, ext:strong-markov-walk, prop:4.1#IS-3prime-shift, def:4.4#beta-V-identities, def:zVtx
ROUTES: -
ROUTE_FOR: -
EDGE: arg:4.9#paths-from-y-in-hat | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | 'for every k >= 0 all directed paths in M_{0,inf} starting from y_k are contained in M-hat_{0,inf}': Y and (i)-(iv) are properties of M-hat_{0,inf}
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | existence of Y
EDGE: prop:1.8.i#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | property (i)
EDGE: prop:1.8.ii#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | property (ii)
EDGE: prop:1.8.iii#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | property (iii)
EDGE: prop:1.8.iv#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2652 | property (iv)
EDGE: lem:4.3 | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | 'it follows from Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | strong Markov property of Z at tau_{-1} = T_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | M-hat_{n,inf} is the same functional of the shifted walk
EDGE: def:4.4#beta-V-identities | source/paper.txt#proof-prop-1.8-last@L2654-L2656 | beta_{-1}^V = beta_{tau_{-1}}, so z_k are the vertices of beta_{tau_{-1}}
EDGE: def:zVtx | source/paper.txt#proof-prop-1.8-last@L2654-L2656 | vertices z_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6 (last sentence): strong Markov at tau_{-1} = T_1 for a property of the quadrant class together with its left boundary; the paper does not state what object is transported.

NODE: prop:1.8.z#paths-from-z
KIND: step
TITLE: Prop 1.8 last statement: for every k >= 0 all directed paths in M_{0,inf} starting from z_k lie in M-hat_{tau_{-1},inf} (adapted [BG25, Lemma 5.2])
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-last@L2656-L2661
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-last@L2656-L2661
CONTRACT_ID: E.step.prop1_8.z.paths
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely; k in Z>=0
SOURCE_CONCLUSION: for every k >= 0 all directed paths in M_{0,inf} starting from z_k are contained in M-hat_{tau_{-1},inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem5.2#reachable-hat, def:4.4#beta-V-identities, def:zVtx
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem5.2#reachable-hat | source/paper.txt#proof-prop-1.8-last@L2658-L2660 | adapted version of [BG25, Lemma 5.2] in adaptation (1) of the proof of Thm 1.6: every directed path from x_k lies in M-hat_{tau_k,inf}
EDGE: def:4.4#beta-V-identities | source/paper.txt#proof-prop-1.8-last@L2658-L2660 | z_k lie on beta_{-1}^V = beta_{tau_{-1}}, reachable from x_{-1}
EDGE: def:zVtx | source/paper.txt#proof-prop-1.8-last@L2658-L2660 | vertices z_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Concatenation x_{-1} -> z_k along beta_{-1}^V (so that a path from z_k is a path from x_{-1}) is not written (cf. S4-P1).

NODE: prop:1.8.exists_z#proof
KIND: step
TITLE: Proof of Prop 1.8, existence of Y_{-1}: Y exists for M-hat_{tau_{-1},inf} and translates back to M_{0,inf} along {z_k}
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
CONTRACT_ID: E.proof.prop1_8.exists_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}; z_k vertices of beta_{-1}^V
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the Busemann function Y_{-1} : Z>=0 -> Z of M_{0,inf} along {z_k}_{k>=0} exists in the sense of Definition 1.5
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.z#hat-tau-minus-1, prop:1.8.z#paths-from-z, def:zVtx, def:BusemannAlong, def:BusemannExists
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.z#hat-tau-minus-1 | source/paper.txt#proof-prop-1.8-last@L2650-L2656 | Y-type Busemann function exists in M-hat_{tau_{-1},inf} along z_k
EDGE: prop:1.8.z#paths-from-z | source/paper.txt#proof-prop-1.8-last@L2656-L2661 | paths from z_k stay in M-hat_{tau_{-1},inf}, so XDP distances agree
EDGE: def:zVtx | source/paper.txt#proof-prop-1.8-last@L2650-L2661 | Y_{-1} along {z_k}
EDGE: def:BusemannAlong | source/paper.txt#proof-prop-1.8-last@L2650-L2661 | Busemann function along a vertex sequence
EDGE: def:BusemannExists | source/paper.txt#proof-prop-1.8-last@L2650-L2661 | existence in the sense of Definition 1.5
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.exists_z in slice A has DEPS prop:1.8.exists_z#proof.

NODE: prop:1.8.law_z#identify
KIND: step
TITLE: Prop 1.8 last statement: Y_{-1} has the same distribution as Y (same functional of M-hat_{tau_{-1},inf} and M-hat_{0,inf} with left boundaries)
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
CONTRACT_ID: E.step.prop1_8.z.identify
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely / in law
SOURCE_CONCLUSION: Y_{-1} (Busemann function along the left boundary vertices z_k of M-hat_{tau_{-1},inf}) and Y (along the left boundary vertices y_k of M-hat_{0,inf}) are the same measurable functional of laws that agree; hence Y_{-1} =d Y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.z#hat-tau-minus-1, def:4.4#beta-V-identities, lem:4.3, ext:strong-markov-walk, prop:4.1#IS-3prime-shift, def:betaV
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.z#hat-tau-minus-1 | source/paper.txt#proof-prop-1.8-last@L2650-L2656 | properties transferred to M-hat_{tau_{-1},inf}
EDGE: def:4.4#beta-V-identities | source/paper.txt#proof-prop-1.8-last@L2654-L2656 | beta_{-1}^V = beta_{tau_{-1}}
EDGE: lem:4.3 | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | tau_{-1} = T_1 a.s. finite stopping time
EDGE: ext:strong-markov-walk | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | strong Markov at tau_{-1}
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#proof-prop-1.8-last@L2652-L2654 | M-hat_{tau_{-1},inf} has the law of M-hat_{0,inf} with left boundary
EDGE: def:betaV | source/paper.txt#proof-prop-1.8-last@L2654-L2656 | beta_n shifts with the walk
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6 (last sentence): the equality in law Y_{-1} =d Y is asserted in the statement of Prop 1.8 and used implicitly in 'these properties also hold for M-hat_{tau_{-1},inf}'; the paper never separately argues it (needs beta_{-1}^V = beta_{tau_{-1}} plus change (1) for z_k plus strong Markov at tau_{-1}).

NODE: prop:1.8.law_z#proof
KIND: step
TITLE: Proof of Prop 1.8, Y_{-1} =d Y
STATEMENT_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
PROOF_SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
CONTRACT_ID: E.proof.prop1_8.law_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely / in law
SOURCE_CONCLUSION: Y_{-1} has the same distribution as Y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.law_z#identify, prop:1.8.exists_z#proof, prop:1.8.exists_y#proof
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.law_z#identify | source/paper.txt#proof-prop-1.8-last@L2650-L2656 | equality of laws
EDGE: prop:1.8.exists_z#proof | source/paper.txt#proof-prop-1.8-last@L2650-L2661 | Y_{-1} exists
EDGE: prop:1.8.exists_y#proof | source/paper.txt#proof-prop-1.8-last@L2634-L2638 | Y exists
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:1.8.law_z in slice A has DEPS prop:1.8.law_z#proof.

NODE: eq:4.6#smallest-numbers
KIND: step
TITLE: The smallest numbers theta-bar_k^-, theta-bar_k >= 0 with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) exist
STATEMENT_SOURCE: source/paper.txt#eq-4.6@L2666-L2675
PROOF_SOURCE: source/paper.txt#eq-4.6@L2666-L2675
CONTRACT_ID: E.step.eq4_6.smallest
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}; k in Z>=1; Lemma 4.10 for y_{k-1}, y_k
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: there exist smallest theta-bar_k^-, theta-bar_k in Z>=0 with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) for all t in Z>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.10, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.10 | source/paper.txt#eq-4.6@L2675-L2675 | 'Such numbers exist by Lemma 4.10'
EDGE: def:IsQMostGeodesic | source/paper.txt#eq-4.6@L2666-L2675 | geodesics P^q
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P9(iii) (as for (4.4)): the valid pairs are {(a_0+s, b_0+s): s >= 0} (a directed path in an acyclic map has distinct vertices), so a componentwise-minimal pair exists (the number of edges to the first common vertex); Lemma 4.10 gives only existence of some pair.

NODE: eq:4.6
KIND: display
TITLE: (4.6): theta-bar_k^-, theta-bar_k the smallest numbers with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) for all t in Z>=1
STATEMENT_SOURCE: source/paper.txt#eq-4.6@L2666-L2675
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}; k in Z>=1; P^q_{y_k}, k >= 0, of Lemma 4.10
SOURCE_QUANTIFIERS: k in Z>=1; t in Z>=1
SOURCE_CONCLUSION: theta-bar_k^-, theta-bar_k in Z>=0 are the smallest numbers such that P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) for all t in Z>=1 (4.6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.6#smallest-numbers, lem:4.10, def:yVtx, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6#smallest-numbers | source/paper.txt#eq-4.6@L2666-L2675 | existence of the smallest pair
EDGE: lem:4.10 | source/paper.txt#eq-4.6@L2666-L2675 | the geodesics and their coalescence
EDGE: def:yVtx | source/paper.txt#eq-4.6@L2666-L2675 | vertices y_k
EDGE: def:IsQMostGeodesic | source/paper.txt#eq-4.6@L2666-L2675 | q-most geodesics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Counterpart of (4.4) (def:thetaX) for beta_0 and y_k.

NODE: def:sliceH
KIND: definition
TITLE: Definition 4.11: the q-most XDP geodesic slice H^q_k, k >= 1, between P^q_{y_{k-1}}[1, theta-bar_k^-] and P^q_{y_k}[1, theta-bar_k]
STATEMENT_SOURCE: source/paper.txt#def-4.11@L2676-L2680
PROOF_SOURCE: -
CONTRACT_ID: paper.sliceH
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}; k in Z>=1; (4.6)
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: H^q_k is the (directed) submap of M_{0,inf} consisting of the vertices, edges and faces lying between P^q_{y_{k-1}}[1, theta-bar_k^-] and P^q_{y_k}[1, theta-bar_k], including the vertices and edges on these geodesic segments (unrooted class; external face on the right of the first edge of P^q_{y_{k-1}}); called a q-most XDP geodesic slice
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/sliceH.lean
FROZEN_DECL: BipolarBusemann.sliceH
FROZEN_ANCHOR_ID: def.sliceH.v1
FROZEN_ABI_SHA256: b6c0b92a5b2b547da15eddc2eb402b48635af2ec9e7947ac3875279030334d18
DEPS: eq:4.6, lem:4.10, def:M0inf, def:yVtx, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6 | source/paper.txt#def-4.11@L2676-L2679 | theta-bar_k^-, theta-bar_k
EDGE: lem:4.10 | source/paper.txt#def-4.11@L2676-L2679 | geodesics P^q_{y_k}
EDGE: def:M0inf | source/paper.txt#def-4.11@L2676-L2679 | ambient map M_{0,inf}
EDGE: def:yVtx | source/paper.txt#def-4.11@L2676-L2679 | vertices y_k
EDGE: def:IsQMostGeodesic | source/paper.txt#def-4.11@L2676-L2679 | q-most geodesics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (definition). Counterpart of def:sliceG (Def 4.6). The frozen declaration is none for k = 0 (H_k defined for k >= 1). Figure 10 (the example) is an illustration only.

NODE: lem:4.12#slices-defined
KIND: step
TITLE: Lemma 4.12, anchor conjunct: almost surely all slices G^q_k, H^q_k, k >= 1, are defined
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2686-L2687
PROOF_SOURCE: source/paper.txt#lem-4.12@L2686-L2687
CONTRACT_ID: E.step.lem4_12.defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; for all k in Z>=1
SOURCE_CONCLUSION: almost surely sliceG and sliceH are defined (isSome) for every k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7#slices-defined, lem:4.10, eq:4.6, def:sliceG, def:sliceH
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#slices-defined | source/paper.txt#lem-4.12@L2688-L2688 | G^q_k defined for all k (Lemma 4.7)
EDGE: lem:4.10 | source/paper.txt#lem-4.12@L2686-L2687 | P^q_{y_k} exist a.s. for all k
EDGE: eq:4.6 | source/paper.txt#lem-4.12@L2686-L2687 | theta-bar_k^-, theta-bar_k exist a.s.
EDGE: def:sliceG | source/paper.txt#lem-4.12@L2686-L2687 | G^q_k
EDGE: def:sliceH | source/paper.txt#lem-4.12@L2686-L2687 | H^q_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-14 (AU-M1-anchors): the a.s.-defined conjunct is a strengthening of the printed statement; not argued in the paper (follows from Lemma 4.7, Lemma 4.10 and (4.6)).

NODE: lem:4.12#G-iid
KIND: step
TITLE: Lemma 4.12, first claim: the maps G^q_k, k >= 1, are i.i.d. (from Lemma 4.7)
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2688-L2688
PROOF_SOURCE: source/paper.txt#lem-4.12@L2688-L2688
CONTRACT_ID: E.step.lem4_12.G
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: the maps G^q_k, k >= 1, of Definition 4.6 are independent and identically distributed
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7, def:sliceG
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7 | source/paper.txt#lem-4.12@L2688-L2688 | 'The first claim follows from Lemma 4.7' (independence; identical laws for k >= 1)
EDGE: def:sliceG | source/paper.txt#lem-4.12@L2686-L2687 | G^q_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.12#H-iid
KIND: step
TITLE: Lemma 4.12, second claim: the maps H^q_k, k >= 1, are i.i.d. (Lemma 4.7 combined with Argument 4.9)
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2688-L2689
PROOF_SOURCE: source/paper.txt#lem-4.12@L2688-L2689
CONTRACT_ID: E.step.lem4_12.H
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: the maps H^q_k, k >= 1, of Definition 4.11 are independent and identically distributed
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7, arg:4.9, def:sliceH, lem:4.10, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7 | source/paper.txt#lem-4.12@L2688-L2689 | 'combining Lemma 4.7 with Argument 4.9'
EDGE: arg:4.9 | source/paper.txt#lem-4.12@L2688-L2689 | reflected counterpart of the slice statement
EDGE: def:sliceH | source/paper.txt#lem-4.12@L2686-L2687 | H^q_k
EDGE: lem:4.10 | source/paper.txt#lem-4.12@L2688-L2689 | geodesics P^q_{y_k} defining H^q_k
EDGE: eq:4.6 | source/paper.txt#lem-4.12@L2688-L2689 | (4.6) numbers
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6, S4-Q1: the reflected statement is for slices G of the Omega*-quadrant class (k >= 1 lie in M-hat); transporting it to H^q_k needs IS-5 applied to Lemma 4.7 for slices (class and rooting conventions, Q1), which the paper compresses to 'combining'.

NODE: lem:4.12#slices-on-sides
KIND: step
TITLE: Lemma 4.12, final claim (i): G^q_k, k >= 1 (resp. H^q_k, k >= 1) are submaps of M-hat_{0,inf} weakly right (resp. left) of P^q_{x_0} = P^q_{y_0}
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2689-L2692
PROOF_SOURCE: source/paper.txt#lem-4.12@L2689-L2692
CONTRACT_ID: E.step.lem4_12.sides
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely; k in Z>=1
SOURCE_CONCLUSION: G^q_k, k >= 1 (resp. H^q_k, k >= 1) are submaps of M-hat_{0,inf} lying weakly to the right (resp. left) of P^q_{x_0} = P^q_{y_0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.8.v#sides-of-P0, prop:1.8.v#geodesics-in-hat, def:sliceG, def:sliceH
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.v#sides-of-P0 | source/paper.txt#lem-4.12@L2689-L2691 | 'as implied by the proof of Property (v) in the proof of Proposition 1.8'
EDGE: prop:1.8.v#geodesics-in-hat | source/paper.txt#lem-4.12@L2689-L2691 | geodesics lie in M-hat_{0,inf}
EDGE: def:sliceG | source/paper.txt#lem-4.12@L2689-L2691 | G^q_k lies between geodesics from x_{k-1}, x_k
EDGE: def:sliceH | source/paper.txt#lem-4.12@L2689-L2691 | H^q_k lies between geodesics from y_{k-1}, y_k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(i): the paper cites the proof of Property (v) only as 'implied'.

NODE: lem:4.12#independence-sides
KIND: application
TITLE: Lemma 4.12, final claim (ii): independence of {G^q_k} and {H^q_k} from the q-most case of Proposition 3.7
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2691-L2692
PROOF_SOURCE: source/paper.txt#lem-4.12@L2691-L2692
CONTRACT_ID: E.app.lem4_12.prop37
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the families {G^q_k}_{k>=1} (functions of the part right of P^q_{x_0}) and {H^q_k}_{k>=1} (functions of the part left of P^q_{x_0}) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.7, lem:4.12#slices-on-sides
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.7 | source/paper.txt#lem-4.12@L2691-L2692 | 'The final claim then follows from the q-most case of Proposition 3.7'
EDGE: lem:4.12#slices-on-sides | source/paper.txt#lem-4.12@L2689-L2691 | G^q_k, H^q_k lie on opposite sides
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(ii),(iii): distances and q-most geodesics in M^R (resp. M^L) agree with those in M-hat, and y_k, beta_0 are functions of M^L; needed to see that G_k (resp. H_k) is a function of M^R (resp. M^L).

NODE: lem:4.12
KIND: theorem
TITLE: Lemma 4.12: the slices G^q_k, k >= 1, are i.i.d.; the slices H^q_k, k >= 1, are i.i.d.; the two families are independent
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2686-L2687
PROOF_SOURCE: source/paper.txt#lem-4.12-proof@L2688-L2692
CONTRACT_ID: paper.lemma_4_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights W (asm:weights); XDP in {LDP, SDP}; q in {L,R} (left : Bool); all maps coupled through the walk Z (L2039-2071)
SOURCE_QUANTIFIERS: XDP; q; k in Z>=1 (families)
SOURCE_CONCLUSION: almost surely all slices G^q_k, H^q_k, k >= 1, are defined (anchor conjunct, AUTO-14); {G^q_k}_{k>=1} are independent and identically distributed; {H^q_k}_{k>=1} are independent and identically distributed; the two families {G^q_k}_{k>=1} and {H^q_k}_{k>=1} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_4_12.lean
FROZEN_DECL: BipolarBusemann.lemma_4_12
FROZEN_ANCHOR_ID: thm.lemma_4_12.v1
FROZEN_ABI_SHA256: e7482486d9743157c1699a124100bf171f334b7db8326595ee1632c0baa5d626
DEPS: lem:4.12#slices-defined, lem:4.12#G-iid, lem:4.12#H-iid, lem:4.12#independence-sides, def:sliceG, def:sliceH, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.12#slices-defined | source/paper.txt#lem-4.12@L2686-L2687 | a.s.-defined conjunct
EDGE: lem:4.12#G-iid | source/paper.txt#lem-4.12@L2688-L2688 | first claim
EDGE: lem:4.12#H-iid | source/paper.txt#lem-4.12@L2688-L2689 | second claim
EDGE: lem:4.12#independence-sides | source/paper.txt#lem-4.12@L2689-L2692 | final claim
EDGE: def:sliceG | source/paper.txt#lem-4.12@L2686-L2687 | G^q_k of Definition 4.6
EDGE: def:sliceH | source/paper.txt#lem-4.12@L2686-L2687 | H^q_k of Definition 4.11
EDGE: asm:weights | source/paper.txt#lem-4.12@L2686-L2687 | standing assumption
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. The frozen statement is for every XDP kind and both q. Printed 'k >= 1' families; independence of the two families is as random sequences over k in Z>=1 (S4 audit section 2).

NODE: prop:4.1#stationarity-reduction
KIND: step
TITLE: Both statements of Prop 4.1 reduce to n = 0 by stationarity of Z
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2727
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2727
CONTRACT_ID: E.step.prop4_1.stationarity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); n in Z
SOURCE_QUANTIFIERS: n in Z fixed
SOURCE_CONCLUSION: the independence statement and the law statement for (M-hat_{n,inf}, lambda_n), M-hat'_{n,inf} follow from the case n = 0: they are the same measurable functionals of (Z(n+.)-Z(n))|[0,inf), whose law does not depend on n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.lawZ, prop:4.1#IS-3prime-shift, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawZ | source/paper.txt#prop-4.1-first-proof@L2725-L2727 | stationarity of the i.i.d. walk Z
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#prop-4.1-first-proof@L2725-L2727 | M-hat_{n,inf}, M-hat'_{n,inf} are functionals of the shifted walk only
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2725-L2727 | M-hat_{n,inf}
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1-first-proof@L2725-L2727 | M-hat'_{n,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Appears twice in the paper (L2725 for the first statement, L2817-2818 and L3064 for the law statement).

NODE: prop:4.1#IS-3prime-shift
KIND: step
TITLE: IS-3' (shift): M-hat_{n,inf}, M-hat'_{n,inf} are the same measurable functionals of (Z(n+.)-Z(n))|[0,inf) for every n; tau_1 is an a.s. finite stopping time
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2814-L2816
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2814-L2816
CONTRACT_ID: E.step.prop4_1.IS3prime
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: for every n, (M-hat_{n,inf}, lambda_n) = Phi_1((Z(n+.)-Z(n))|[0,inf)) and M-hat'_{n,inf} = Phi_2((Z(n+.)-Z(n))|[0,inf)) with the same measurable functionals Phi_1, Phi_2 (nothing from Z|(-inf,n] enters); tau_1 is an a.s. finite stopping time of Z|[0,inf)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:hatMap, def:hatMap_prime, def:4.1#beta-in-Mn, lem:4.3#stopping-time, lem:4.3, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | M-hat_{n,inf}
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | M-hat'_{n,inf}
EDGE: def:4.1#beta-in-Mn | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | beta_n is the leftmost path in M_{n,inf} itself (paragraph below (4.1))
EDGE: lem:4.3#stopping-time | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | tau_1 stopping time of Z on [0,inf)
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | tau_1 = inf{n : R(n) = -1} a.s. finite
EDGE: def:Weights.lawZ | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | i.i.d. walk Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P10 ('Lemma 4.3 and the strong Markov property'): the pair at tau_1 has the law of the pair at 0 only because both are the same functionals of the shifted walk and tau_1 is a.s. finite stopping time; not written. Reused by Argument 4.9 and the proof of Prop 1.8.

NODE: prop:4.1#halves-independent
KIND: step
TITLE: (M_{0,inf}, lambda_0) and (M_{-inf,0}, lambda_0) are independent (Markov property of Z), also for the dual weights Omega*
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2736
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2736
CONTRACT_ID: E.step.prop4_1.halves
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); also for Omega* (satisfies (1.3)-(1.5))
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: (M_{0,inf}, lambda_0) and (M_{-inf,0}, lambda_0), built from (Z(.)-Z(0))|[0,inf) and (Z(.)-Z(0))|(-inf,0] by the infinite KMSW procedure, are independent; the same holds for the Omega*-weighted objects
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.9, def:2.9#biinfinite-union, def:Weights.lawZ, claim:2.13#dual-properties
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.9 | source/paper.txt#prop-4.1-first-proof@L2727-L2730 | infinite KMSW procedure (M_{0,inf} from the forward walk)
EDGE: def:2.9#biinfinite-union | source/paper.txt#prop-4.1-first-proof@L2727-L2730 | M_{-inf,0} from the backward walk
EDGE: def:Weights.lawZ | source/paper.txt#prop-4.1-first-proof@L2729-L2731 | independent increments of Z (Markov property)
EDGE: claim:2.13#dual-properties | source/paper.txt#prop-4.1-first-proof@L2731-L2736 | Omega* satisfies (1.3)-(1.5), so the result also holds for the Omega*-map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Walk-side independence; its geometric reading is prop:4.1#IS-2.

NODE: prop:4.1#IS-1
KIND: step
TITLE: IS-1 (Lemma 2.14, frozen form): the image of the law of (M_{-inf,inf}, lambda_0) under the reflection is the law for Omega*
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2720-L2724
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2720-L2724
CONTRACT_ID: E.step.prop4_1.IS1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: laws on LocalMap
SOURCE_CONCLUSION: (mu_Omega).map mirror = mu_{Omega*} as laws of rooted classes (no coupling used)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.14, def:LocalMap.mirror, def:Weights.dual
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.14 | source/paper.txt#prop-4.1-first-proof@L2720-L2724 | 'we use the reflection symmetry in Lemma 2.14'
EDGE: def:LocalMap.mirror | source/paper.txt#prop-4.1-first-proof@L2720-L2724 | phi acts on classes as mirror (AUTO-4)
EDGE: def:Weights.dual | source/paper.txt#prop-4.1-first-proof@L2720-L2724 | Omega*
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-P4(a): Lemma 2.14 is used only as a law equality on rooted map classes; no coupling phi(M) = M*(Psi xi) is needed. Intermediate statement IS-1 of S4.

NODE: prop:4.1#IS-2
KIND: step
TITLE: IS-2 (two-sided splitting): the geometric halves M_{-inf,0}(m), M_{0,inf}(m) are measurable a.e. functions of the rooted class and equal the walk-built halves; hence independent under mu_{Omega*}
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2737-L2748
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2737-L2748
CONTRACT_ID: E.step.prop4_1.IS2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); any admissible weights Omega' (in particular Omega*)
SOURCE_QUANTIFIERS: almost surely; classes m in a measurable set Dom of full mu_{Omega'}-measure
SOURCE_CONCLUSION: there are a measurable Dom with mu_{Omega'}(Dom) = 1 and a measurable Spl : Dom -> LocalMap x LocalMap, Spl(m) = (M_{-inf,0}(m), M_{0,inf}(m)) (submaps weakly right/left of beta_0^L u {lambda_0} u beta_0^R, flags as in Lemma 2.13: edges on beta_0^L missing in M_{0,inf}, edges on beta_0^R missing in M_{-inf,0}), with Spl(class of M(Z)) = (M_{-inf,0}(Z|(-inf,0]), M_{0,inf}(Z|[0,inf))) a.s.; hence (M_{-inf,0}, lambda_0) and (M_{0,inf}, lambda_0) of the Omega*-map (geometric description) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#halves-independent, lem:2.13.submap, lem:2.13.boundaries, def:LocalMap, def:Weights.IsPlaneLaw
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#halves-independent | source/paper.txt#prop-4.1-first-proof@L2725-L2736 | independence for the walk-built halves
EDGE: lem:2.13.submap | source/paper.txt#prop-4.1-first-proof@L2737-L2748 | 'By Lemma 2.13': geometric description of the halves
EDGE: lem:2.13.boundaries | source/paper.txt#prop-4.1-first-proof@L2737-L2741 | beta_0^L, beta_0^R and the edge identification
EDGE: def:LocalMap | source/paper.txt#prop-4.1-first-proof@L2737-L2748 | carrier of the rooted classes
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#prop-4.1-first-proof@L2737-L2748 | law mu_{Omega'} of the whole-plane map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P4(b), S4-Q2: measurability of the geometric functionals Spl on LocalMap (a.e. limit of ball-determined maps; 'stabilisation of balls') is not addressed in the paper; Lemma 2.13 holds for Omega* by Remark 4.0 / claim:2.13#dual-properties.

NODE: prop:4.1#IS-3-equivariance
KIND: step
TITLE: IS-3 (equivariance): under the reflection, phi(lambda-bar_0) = lambda_0, phi(beta-bar_0^L) is the rightmost path from -inf to x_0, phi(beta-bar_0^R) = beta_{tau_1} (leftmost from x_1)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2749-L2757
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2749-L2757
CONTRACT_ID: E.step.prop4_1.IS3eq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: mirror exchanges leftmost and rightmost, left and right, preserves the root edge; phi(lambda-bar_0) = lambda_0, phi(beta-bar_0^L) is the rightmost directed path in M_{-inf,inf} from -inf to x_0 and phi(beta-bar_0^R) is the leftmost directed path beta_{tau_1} in M_{-inf,inf} from x_1 to infinity; M_0^L, M_0^R := the submaps weakly left / right of phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R), with edges and missing edges distributed appropriately
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:LocalMap.mirror, lem:2.14, def:betaL, def:betaR, def:betaV, def:tauK, def:xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap.mirror | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | reflection exchanges leftmost and rightmost
EDGE: lem:2.14 | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | phi(lambda-bar_0) = lambda_0
EDGE: def:betaL | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | leftmost path from -inf (barred version)
EDGE: def:betaR | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | rightmost path to infinity (barred version)
EDGE: def:betaV | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | beta_{tau_1} leftmost from lambda_{tau_1}^- = x_1
EDGE: def:tauK | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | tau_1 per (4.2)
EDGE: def:xk | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | x_0, x_1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P4(c): deterministic equivariance of mirror (leftmost <-> rightmost, left <-> right, phi(lambda_0) = lambda_0, flags) is used without statement; the phrase 'with edges and missing edges distributed appropriately' hides the flag reassignment (see prop:4.1#hatprime-measurable). Paper's Figure 11 is an illustration of the same facts (EXCLUDED).

NODE: prop:4.1#reflect-independence
KIND: step
TITLE: Under the reflection, (M_0^L, lambda_0) and (M_0^R, lambda_0) are independent
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2749-L2757
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2749-L2757
CONTRACT_ID: E.step.prop4_1.refl_indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: the two maps (M_0^L, lambda_0), (M_0^R, lambda_0) of the Omega-whole-plane map, lying weakly left and right of phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R), are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#IS-1, prop:4.1#IS-2, prop:4.1#IS-3-equivariance
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#IS-1 | source/paper.txt#prop-4.1-first-proof@L2749-L2757 | law of the Omega*-map is the reflected Omega-law
EDGE: prop:4.1#IS-2 | source/paper.txt#prop-4.1-first-proof@L2737-L2748 | independence of the geometric halves of the Omega*-map
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2749-L2757 | (M_0^L, M_0^R) are the mirrors of the halves of the Omega*-map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 4a: (M_0^L, M_0^R) = (mirror pi_1 Spl, mirror pi_2 Spl)(mirror m); mirror_* mu_Omega = mu_{Omega*} and IS-2 for Omega*.

NODE: prop:4.1#hatprime-left-boundary
KIND: step
TITLE: beta^L_{tau_1} is measurable with respect to M_0^L: it does not cross phi(beta-bar_0^L) u {lambda_0}, does not touch beta_{tau_1} in the interior, and lies weakly left of the infinite simple path phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2778
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2778
CONTRACT_ID: E.step.prop4_1.hatprime_lb
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the left boundary beta^L_{tau_1} of M-hat'_{tau_1,inf} (leftmost path in M_{-inf,inf} from -inf to lambda_{tau_1}^- = lambda_0^+ = x_1) is measurable with respect to M_0^L; its right boundary phi(beta-bar_0^R) = beta_{tau_1} consists of all the missing edges in M_0^L
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#simple-boundary, lem:2.13#no-crossing, prop:4.1#IS-3-equivariance, def:betaV, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#simple-boundary | source/paper.txt#prop-4.1-first-proof@L2772-L2774 | 'by a similar argument as the one below (4.1)': beta^L_n u beta_n simple, beta^L_n does not touch beta_n in the interior
EDGE: lem:2.13#no-crossing | source/paper.txt#prop-4.1-first-proof@L2772-L2776 | non-crossing of boundary paths
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2770-L2778 | positions of phi(beta-bar_0^L), lambda_0, phi(beta-bar_0^R)
EDGE: def:betaV | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | beta_{tau_1}
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | M-hat'_{tau_1,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Verified sound in S4-P4: beta^L_{tau_1} is weakly left of phi(beta-bar_0^L) u lambda_0 u beta_{tau_1} (leftmost path to x_1 against rightmost path to x_0 followed by lambda_0) and cannot touch beta_{tau_1} except at x_1 (acyclicity).

NODE: prop:4.1#hatprime-measurable
KIND: step
TITLE: M-hat'_{tau_1,inf} = b(M_0^L): the submap of M_0^L u beta_{tau_1} weakly left of beta^L_{tau_1} u beta_{tau_1}, with flags reassigned
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2778-L2789
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2778-L2789
CONTRACT_ID: E.step.prop4_1.hatprime_meas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: with edges and missing edges distributed appropriately, M-hat'_{tau_1,inf} is the submap of M_0^L u beta_{tau_1} lying weakly to the left of beta^L_{tau_1} u beta_{tau_1}, hence a measurable function b of M_0^L
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#hatprime-left-boundary, def:hatMap_prime, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#hatprime-left-boundary | source/paper.txt#prop-4.1-first-proof@L2770-L2778 | beta^L_{tau_1} and beta_{tau_1} measurable with respect to M_0^L
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1-first-proof@L2778-L2789 | M-hat'_{tau_1,inf}
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#prop-4.1-first-proof@L2778-L2789 | flags (AUTO-13) and boundaries of M-hat'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P4(d), S4-Q1: the flag reassignment hidden in 'distributed appropriately' (in M_0^L the edges of beta_{tau_1} are non-missing, in M-hat'_{tau_1,inf} they are missing; AUTO-13) and the measurability of the partial map b on LocalMap are not stated.

NODE: prop:4.1#hat-right-boundary
KIND: step
TITLE: lambda_{tau_1} = beta_0^R(1); the left boundary of M-hat_{tau_1,inf} is phi(beta-bar_0^R) = beta_{tau_1} and its right boundary is beta_0^R, which is measurable with respect to M_0^R
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2790-L2806
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2790-L2806
CONTRACT_ID: E.step.prop4_1.hat_rb
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: lambda_{tau_1} = beta_0^R(1); the left boundary of M-hat_{tau_1,inf} is phi(beta-bar_0^R) = beta_{tau_1} (the non-missing edges but lambda_0 on the boundary of M_0^R); its right boundary equals that of M_{tau_1,inf}, namely {lambda_{tau_1}} u (rightmost path from beta_0^R(1)^+ to infinity) = beta_0^R; beta_0^R does not cross beta_{tau_1}, does not touch {lambda_0} u phi(beta-bar_0^L) in the interior, lies weakly right of phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R); so beta_0^R is measurable with respect to M_0^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, lem:2.13.submap, def:hatMap, def:4.1#flags-and-boundaries, def:4.1#simple-boundary, lem:2.13#no-crossing, prop:4.1#IS-3-equivariance, def:betaR
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2790-L2791 | 'note that lambda_{tau_1} = beta_0^R(1) by Lemma 4.3'
EDGE: lem:2.13.submap | source/paper.txt#prop-4.1-first-proof@L2791-L2797 | right boundary of M_{tau_1,inf} is lambda_{tau_1} followed by the rightmost path
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2790-L2799 | M-hat_{tau_1,inf} and its boundaries
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#prop-4.1-first-proof@L2790-L2799 | boundaries of M-hat
EDGE: def:4.1#simple-boundary | source/paper.txt#prop-4.1-first-proof@L2799-L2803 | 'by a similar argument as the one below (4.1)'
EDGE: lem:2.13#no-crossing | source/paper.txt#prop-4.1-first-proof@L2799-L2803 | non-crossing
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2790-L2806 | positions of the reflected paths
EDGE: def:betaR | source/paper.txt#prop-4.1-first-proof@L2791-L2797 | beta_0^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Verified sound in S4-P4: beta_0^R is weakly right of beta_{tau_1} (rightmost vs leftmost from the same vertex) and meets phi(beta-bar_0^L) u {lambda_0} only at x_1.

NODE: prop:4.1#hat-measurable
KIND: step
TITLE: (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R): the submap of M_0^R minus {lambda_0} weakly left of phi(beta-bar_0^L) u {lambda_0} u beta_0^R, with no missing edges
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2806-L2810
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2806-L2810
CONTRACT_ID: E.step.prop4_1.hat_meas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: with no missing edges, M-hat_{tau_1,inf} is the submap of M_0^R minus {lambda_0} lying weakly to the left of the infinite directed simple path phi(beta-bar_0^L) u {lambda_0} u beta_0^R, and is measurable (with its root lambda_{tau_1}) with respect to M_0^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#hat-right-boundary, def:hatMap, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#hat-right-boundary | source/paper.txt#prop-4.1-first-proof@L2790-L2806 | its boundaries are measurable with respect to M_0^R
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2806-L2810 | M-hat_{tau_1,inf}, no missing edges
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#prop-4.1-first-proof@L2806-L2810 | no missing edges in M-hat
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P4(d), S4-Q2: measurability of the partial map a on LocalMap and the flag convention (no missing edges in the image) are not stated.

NODE: prop:4.1#IS-3-factorisation
KIND: step
TITLE: IS-3 (factorisation): M-hat'_{tau_1,inf} = b(M_0^L) and (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R) for fixed measurable partial maps a, b
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2758-L2769
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2758-L2769
CONTRACT_ID: E.step.prop4_1.IS3fac
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely; for classes in a measurable set of full mu_Omega-measure
SOURCE_CONCLUSION: there are fixed measurable partial maps a, b on LocalMap with M-hat'_{tau_1,inf} = b(M_0^L) and (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R) almost surely
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#hatprime-measurable, prop:4.1#hat-measurable, prop:4.1#IS-3-equivariance
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#hatprime-measurable | source/paper.txt#prop-4.1-first-proof@L2758-L2760 | 'M-hat'_{tau_1,inf} is measurable with respect to (M_0^L, lambda_0)'
EDGE: prop:4.1#hat-measurable | source/paper.txt#prop-4.1-first-proof@L2758-L2762 | '(M-hat_{tau_1,inf}, lambda_{tau_1}) is measurable with respect to (M_0^R, lambda_0)'
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2749-L2757 | definition of M_0^L, M_0^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P4(d), S4-Q2: the claim of L2758-2762 is the content of the three paragraphs L2770-2810; nothing more is needed (no coupling, no measurability of M_0^L, M_0^R with respect to the walk), but measurability of a, b on LocalMap is argued in S4 only, not in the paper.

NODE: prop:4.1#independence-at-tau1
KIND: step
TITLE: M-hat'_{tau_1,inf} and (M-hat_{tau_1,inf}, lambda_{tau_1}) are independent
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2811-L2814
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2811-L2814
CONTRACT_ID: E.step.prop4_1.indep_tau1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0 (at time tau_1)
SOURCE_CONCLUSION: M-hat'_{tau_1,inf} and (M-hat_{tau_1,inf}, lambda_{tau_1}) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#reflect-independence, prop:4.1#IS-3-factorisation
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#reflect-independence | source/paper.txt#prop-4.1-first-proof@L2749-L2757 | independence of M_0^L and M_0^R
EDGE: prop:4.1#IS-3-factorisation | source/paper.txt#prop-4.1-first-proof@L2758-L2814 | the two maps are measurable functions of M_0^L and M_0^R respectively
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Finally, the above three paragraphs prove ...' (L2811).

NODE: prop:4.1#independence-from-tau1-to-0
KIND: step
TITLE: Independence at tau_1 gives independence of (M-hat_{0,inf}, lambda_0) and M-hat'_{0,inf} (Lemma 4.3 and the strong Markov property of Z)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2814-L2816
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2814-L2816
CONTRACT_ID: E.step.prop4_1.tau1_to_0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: (M-hat_{0,inf}, lambda_0) and M-hat'_{0,inf} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#independence-at-tau1, lem:4.3, ext:strong-markov-walk, prop:4.1#IS-3prime-shift, def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#independence-at-tau1 | source/paper.txt#prop-4.1-first-proof@L2811-L2814 | independence at tau_1
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | 'The conclusion then follows from Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | strong Markov property of Z at tau_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | the pair at tau_1 has the law of the pair at 0
EDGE: def:Weights.lawZ | source/paper.txt#prop-4.1-first-proof@L2814-L2816 | walk Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P10 (see prop:4.1#IS-3prime-shift): the pair (M-hat'_{tau_1,inf}, (M-hat_{tau_1,inf}, lambda_{tau_1})) has the law of the pair at 0 because Phi_1, Phi_2 are shift functionals and tau_1 is an a.s. finite stopping time.

NODE: prop:4.1#independence-statement
KIND: step
TITLE: Proof of the first statement of Prop 4.1: (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent for each n
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2816
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2816
CONTRACT_ID: E.step.prop4_1.first
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); n in Z
SOURCE_QUANTIFIERS: n in Z fixed
SOURCE_CONCLUSION: for each n in Z, (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent random elements of LocalMap (built from Z|[n,inf))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#stationarity-reduction, prop:4.1#independence-from-tau1-to-0
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#stationarity-reduction | source/paper.txt#prop-4.1-first-proof@L2725-L2727 | reduction to n = 0
EDGE: prop:4.1#independence-from-tau1-to-0 | source/paper.txt#prop-4.1-first-proof@L2811-L2816 | the case n = 0 via the reflection at tau_1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 11 (L2705-2712) illustrates the four paths and the maps M_0^L, M_0^R; EXCLUDED as a figure (its content is in the text and in prop:4.1#IS-3-equivariance).

NODE: eq:4.7
KIND: definition
TITLE: (4.7): the stopping times N_k^L = min{n >= N_k^R + 1 : L(n) <= L(N_k^R) - 1}, N_{k+1}^R = min{n >= N_k^L + 1 : R(n) = R(N_k^L - 1) - 1}, N_1^R = 0
STATEMENT_SOURCE: source/paper.txt#lem-4.13@L2844-L2851
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: N_1^R = 0 and inductively N_k^L = min{n >= N_k^R + 1 : L(n) <= L(N_k^R) - 1}, N_{k+1}^R = min{n >= N_k^L + 1 : R(n) = R(N_k^L - 1) - 1} for all k >= 1 (stopping times of Z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawZ | source/paper.txt#lem-4.13@L2844-L2851 | stopping times of the walk Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not symmetric in L and R: <= in N_k^L (L not downward skip-free: steps in Z<=-2) and = in N_{k+1}^R (R downward skip-free, steps in Z>=-1) (L2885-2889); S4 section 3: each change relative to [BG25, (5.11)] is necessary (negative controls). The remark on the downward skip-free property of R being 'essential for the last statement' is part of this node.

NODE: lem:4.13#finite
KIND: step
TITLE: The stopping times N_k^L, N_k^R, k >= 1, are almost surely all finite
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2891-L2894
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2891-L2894
CONTRACT_ID: E.step.lem4_13.finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely; k in Z>=1
SOURCE_CONCLUSION: N_k^L, N_k^R < infinity for all k >= 1 almost surely (hence N_k -> infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:4.7, ext:strong-markov-walk
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#lem-4.13-proof@L2891-L2893 | L and R both have zero mean and finite variance by (1.9)
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2891-L2893 | the stopping times
EDGE: ext:strong-markov-walk | source/paper.txt#lem-4.13-proof@L2891-L2893 | iterating the finiteness at the successive stopping times
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 2: finiteness uses zero mean and non-degeneracy of L and R (the paper cites finite variance, more than needed); the downward skip-free property of R makes R(n) = threshold reachable.

NODE: lem:4.13#P1-step
KIND: step
TITLE: Lemma 4.13, Property 1 (case k): all edges lambda_j, N_k^R <= j <= N_k^L - 1, lie weakly right of beta_0^L u beta_0
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2958-L2971
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2958-L2971
CONTRACT_ID: E.step.lem4_13.P1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); induction hypothesis: Properties 1-4 for all n <= k-1 (local premise)
SOURCE_QUANTIFIERS: N_k^R <= j <= N_k^L - 1
SOURCE_CONCLUSION: for N_k^R <= j <= N_k^L - 1, #(lower-left boundary of M_{N_k^R,j}) = 0, so the upper-left boundary of M_{N_k^R,j} is a directed path from lambda^-_{N_k^R} (on beta_0 by Property 4 in the k-1 case) lying weakly right of beta_0^L u beta_0; its last edge lambda_j lies weakly right of beta_0^L u beta_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, def:2.2, def:M0inf, def:betaV, def:1.2.lrpaths
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-4.13-proof@L2958-L2960 | Lemma 2.7(1): sizes of the boundaries from L(j) >= L(N_k^R)
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L2958-L2962 | upper-left boundary of M_{N_k^R,j}
EDGE: def:M0inf | source/paper.txt#lem-4.13-proof@L2960-L2962 | beta_0^L is the left boundary of M_{0,inf}
EDGE: def:betaV | source/paper.txt#lem-4.13-proof@L2962-L2970 | definition of beta_0: leftmost, cannot be crossed from right to left
EDGE: def:1.2.lrpaths | source/paper.txt#lem-4.13-proof@L2960-L2970 | beta_0^L
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: One of the inductive-step pieces; the induction hypothesis is a local premise of the step, not a node.

NODE: lem:4.13#P2-step
KIND: step
TITLE: Lemma 4.13, Property 2 (case k): the upper-left boundary of M_{N_k^R,N_k^L-1} is part of beta_0
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2972-L2987
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2972-L2987
CONTRACT_ID: E.step.lem4_13.P2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); induction hypothesis (local premise)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: the upper-left boundary of M_{N_k^R,N_k^L-1} is a directed path starting from lambda^-_{N_k^R} on beta_0, of length L(N_k^L-1)-L(N_k^R)+1; since L(N_k^L) <= L(N_k^R)-1, M_{N_k^R,N_k^L} is built in Case (2)(b), adding a face F_k immediately left of it, and the path is a strict subset of the right boundary of F_k; hence it is the leftmost directed path in M_{-inf,inf} from its start to its end and thus part of beta_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P1-step, lem:2.7, def:2.3#case-2b, eq:4.7, def:betaV
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P1-step | source/paper.txt#lem-4.13-proof@L2972-L2975 | 'As we have shown in the last paragraph' the upper-left boundary is a directed path from lambda^-_{N_k^R} on beta_0
EDGE: lem:2.7 | source/paper.txt#lem-4.13-proof@L2974-L2976 | Lemma 2.7(1): the length L(N_k^L - 1) - L(N_k^R) + 1
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.13-proof@L2976-L2981 | checking the cases of Definition 2.3: Case (2)(b), face F_k added
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2976-L2977 | L(N_k^L) <= L(N_k^R) - 1
EDGE: def:betaV | source/paper.txt#lem-4.13-proof@L2981-L2987 | 'part of beta_0 by definition of beta_0'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P3: the inference 'leftmost path between its endpoints, thus part of beta_0' does not hold as written (leftmost among paths to a finite endpoint is not an initial segment of the leftmost path to infinity). True reason: every edge of the path is the leftmost outgoing edge of its tail (face F_k immediately to its left and the predecessor on the boundary of F_k is an incoming edge; for the first edge, the new lower-left missing edge created because L(N_k^L) <= L(N_k^R)-1 gives m >= 1; strictness of the inclusion is exactly m >= 1); the path starts on beta_0 (Property 4, case k-1) and beta_0 follows leftmost outgoing edges. The property is true (S4: 16 421 cases).

NODE: lem:4.13#P4-step
KIND: step
TITLE: Lemma 4.13, Property 4 (case k): R(N_{k+1}^R)-R(N_{k+1}^R-1) forced step (1,-1) and lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1} on beta_0
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2988-L3006
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2988-L3006
CONTRACT_ID: E.step.lem4_13.P4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); induction hypothesis (local premise)
SOURCE_QUANTIFIERS: k >= 1 (k = 0: lambda^-_{N_1^R} = lambda_0^-)
SOURCE_CONCLUSION: lambda^+_{N_k^L-1} in beta_0 is the east ending point of the upper-right boundary of M_{N_k^L-1,N_k^L}; for N_k^L <= j <= N_{k+1}^R - 1 the upper-right boundary M_{N_k^L-1,j} stays the same with the same east ending point; since R(N_{k+1}^R) = R(N_k^L-1)-1, M_{N_k^L-1,N_{k+1}^R} is built from M_{N_k^L-1,N_{k+1}^R-1} in Case (1)(b), so Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) (4.10), and lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1} lies on beta_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P2-step, lem:2.7, def:2.3#case-1b, eq:4.7, def:2.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L2988-L2990 | 'By the last two paragraphs, lambda^+_{N_k^L-1} in beta_0'
EDGE: lem:2.7 | source/paper.txt#lem-4.13-proof@L2990-L2997 | Lemma 2.7(1),(2): the upper-right boundary is increasing and keeps its size
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.13-proof@L2998-L3004 | checking the cases of Definition 2.3: Case (1)(b) since R(N_{k+1}^R) = R(N_k^L - 1) - 1
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2997-L3004 | R(N_{k+1}^R) = R(N_k^L - 1) - 1
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L2990-L2997 | upper-right boundary and its east ending point
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The downward skip-free property of R is used exactly in reaching 'R(n) = threshold' with a (1,-1) step (S4 section 3).

NODE: lem:4.13#P3-no-crossing
KIND: step
TITLE: Lemma 4.13, Property 3 claim: no boundary segment of M_k = M_{N_k^L-1,N_{k+1}^R-1} crosses beta_0
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L3007-L3052
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L3007-L3052
CONTRACT_ID: E.step.lem4_13.P3_nocross
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); induction hypothesis (local premise)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: no segment of the boundary of M_k crosses beta_0: it could only cross at (i) a point of beta_before minus lambda^+_{N_k^L-1}, (ii) a point of beta_after minus lambda^+_{N_k^L-1}, or (iii) at lambda^+_{N_k^L-1}; (i) is excluded since beta_before lies in M_{-inf,N_k^L-1} by Property 2 while M_k lies in M_{N_k^L-1,inf}; (ii) since beta_after lies in M_{N_{k+1}^R,inf} while M_k lies in M_{-inf,N_{k+1}^R-1} (both by Lemma 2.13); (iii) since no edge of M_k starts at lambda^+_{N_k^L-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P4-step, lem:4.13#P2-step, lem:2.13.submap, lem:2.13#no-crossing, def:2.1, def:2.2, def:IsBipolar
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L3007-L3012 | lambda^+_{N_k^L-1} is the east ending point of the upper-right boundary of M_k; lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1}
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3025-L3040 | beta_before lies in M_{-inf,N_k^L-1} (Property 2)
EDGE: lem:2.13.submap | source/paper.txt#lem-4.13-proof@L3036-L3046 | cases (i),(ii) by Lemma 2.13
EDGE: lem:2.13#no-crossing | source/paper.txt#lem-4.13-proof@L3036-L3046 | one-sidedness of M_{-inf,n} and M_{n,inf}
EDGE: def:2.1 | source/paper.txt#lem-4.13-proof@L3012-L3016 | edges of M_k do not start from the east ending point (Definitions 2.1, 2.2)
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L3012-L3016 | east ending point of the upper-right boundary
EDGE: def:IsBipolar | source/paper.txt#lem-4.13-proof@L3046-L3052 | (iii) 'by basic properties of bipolar-oriented planar maps'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case (iii) is a one-line appeal to 'basic properties of bipolar-oriented planar maps' (no named lemma); modelled via def:IsBipolar.

NODE: lem:4.13#P3-step
KIND: step
TITLE: Lemma 4.13, Property 3 (case k): all edges lambda_j, N_k^L <= j <= N_{k+1}^R - 1, lie weakly left of beta_0^L u beta_0 and are not edges of beta_0
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L3053-L3063
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L3053-L3063
CONTRACT_ID: E.step.lem4_13.P3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); induction hypothesis (local premise)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: since beta_0^L is the left boundary of M_{0,inf}, M_k lies weakly on one side of beta_0^L u beta_0, necessarily the left (existence of F_k and lambda_{N_k^L} in E(F_k)); hence lambda_j, N_k^L <= j <= N_{k+1}^R - 1, lie weakly left of beta_0^L u beta_0; they are not edges of beta_0 because any edge of beta_0 lies in M_{-inf,N_k^L-1} or in M_{N_{k+1}^R,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P3-no-crossing, lem:4.13#P2-step, lem:4.13#P4-step, def:M0inf, def:2.3#case-2b
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P3-no-crossing | source/paper.txt#lem-4.13-proof@L3053-L3055 | 'the above paragraph implies that M_k is only contained weakly in one side'
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3025-L3040 | edges of beta_0 before lambda^+_{N_k^L-1} lie in M_{-inf,N_k^L-1}
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L3009-L3012 | edges of beta_0 after lambda^+_{N_k^L-1} lie in M_{N_{k+1}^R,inf}
EDGE: def:M0inf | source/paper.txt#lem-4.13-proof@L3053-L3055 | beta_0^L is the left boundary of M_{0,inf}
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.13-proof@L3055-L3057 | the face F_k and lambda_{N_k^L} in E(F_k)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.13#induction
KIND: step
TITLE: Lemma 4.13, the four properties 1-4 hold for all k >= 0 (joint induction, base case k = 0 trivial)
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2894-L3063
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2894-L3063
CONTRACT_ID: E.step.lem4_13.induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 0; almost surely
SOURCE_CONCLUSION: for all k >= 0: (1) the edges lambda_j, N_k^R <= j <= N_k^L - 1, lie weakly right of beta_0^L u beta_0; (2) the upper-left boundary of M_{N_k^R,N_k^L-1} is part of beta_0 (with the convention that the upper-left boundary of M_{0,-1} is the vertex lambda_0^-); (3) the edges lambda_j, N_k^L <= j <= N_{k+1}^R - 1, lie weakly left of beta_0^L u beta_0 and are not edges of beta_0; (4) lambda^-_{N_1^R} = lambda_0^- (k = 0) and for k >= 1 Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) (4.10) and lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1} lies on beta_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P1-step, lem:4.13#P2-step, lem:4.13#P4-step, lem:4.13#P3-step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P1-step | source/paper.txt#lem-4.13-proof@L2958-L2971 | inductive step for Property 1
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L2972-L2987 | inductive step for Property 2
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L2988-L3006 | inductive step for Property 4
EDGE: lem:4.13#P3-step | source/paper.txt#lem-4.13-proof@L3007-L3063 | inductive step for Property 3
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction: base k = 0 'trivial since there is nothing to prove' (L2956); the step k-1 -> k is split into the four pieces in the order P1, P2, P4, P3 (each uses the previous within the same k and Property 4 of case k-1 as local premise). Printed numbering 1-4 are the paper's properties.

NODE: eq:4.10
KIND: display
TITLE: (4.10): Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for k >= 1 (Property 4)
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2916-L2921
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) (4.10); in addition lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1} on beta_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#P4-step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L2988-L3006 | established in Property 4, case k (Case (1)(b))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Same identity as (4.8) in the statement; (4.8) is deduced from (4.10) (L2954-2955).

NODE: eq:4.8
KIND: display
TITLE: (4.8): Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for all k >= 1
STATEMENT_SOURCE: source/paper.txt#lem-4.13@L2868-L2872
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for all k >= 1 (4.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.10, lem:4.13#induction
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.10 | source/paper.txt#lem-4.13@L2954-L2955 | 'The second statement of this lemma follows from Property 4'
EDGE: lem:4.13#induction | source/paper.txt#lem-4.13@L2954-L2955 | Property 4 for all k
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:4.9
KIND: definition
TITLE: (4.9): the concatenated walk Z-hat obtained by concatenating the excursions (Z - Z(0))|[0,N_1^L-1] and (Z(.+N_k^R-1) - Z(N_k^R-1))|[0,N_k^L-N_k^R], k >= 2
STATEMENT_SOURCE: source/paper.txt#lem-4.13@L2873-L2880
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 2
SOURCE_CONCLUSION: Z-hat : Z>=0 -> Z^2 is the walk starting from (0,0) obtained by concatenating the excursions (Z(.)-Z(0))|[0,N_1^L-1] and (Z(.+N_k^R-1)-Z(N_k^R-1))|[0,N_k^L-N_k^R], k >= 2 (the k-th excursion, k >= 2, begins with the forced step (1,-1) of (4.8))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.7, eq:4.8, lem:4.13#finite
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.7 | source/paper.txt#lem-4.13@L2873-L2880 | the times N_k^R, N_k^L
EDGE: eq:4.8 | source/paper.txt#lem-4.13@L2873-L2880 | the first step of each excursion k >= 2 is (1,-1)
EDGE: lem:4.13#finite | source/paper.txt#lem-4.13@L2873-L2880 | infinitely many finite excursions concatenate to a walk on Z>=0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier: walk to walk; S4 section 6: in finite indexing excursion 1 = steps 1..N_1^L-1, excursion k >= 2 = steps N_k^R..N_k^L-1; the i-th edge of the Z-hat-map is lambda_{j_i}, j_i the i-th element of S_1.

NODE: eq:4.11
KIND: display
TITLE: (4.11): S_1 = {lambda_j : N_k^R <= j <= N_k^L - 1, k >= 1} is contained in E(M-hat_{0,inf})
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2929-L2936
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: S_1 := {lambda_j : N_k^R <= j <= N_k^L - 1, k >= 1} is a subset of E(M-hat_{0,inf}) (4.11)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#induction, def:hatMap, eq:4.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#induction | source/paper.txt#lem-4.13-proof@L2929-L2934 | Property 1
EDGE: def:hatMap | source/paper.txt#lem-4.13-proof@L2929-L2934 | 'and the definition of M-hat_{0,inf}': the submap weakly right of beta_0^L u beta_0
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2929-L2934 | the index sets
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:4.12
KIND: display
TITLE: (4.12): S_2 = {lambda_j : N_k^L <= j <= N_{k+1}^R - 1, k >= 1} is contained in E(M-hat'_{0,inf} minus beta_0)
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2937-L2946
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: S_2 := {lambda_j : N_k^L <= j <= N_{k+1}^R - 1, k >= 1} is a subset of E(M-hat'_{0,inf} minus beta_0) (4.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#induction, def:hatMap_prime, eq:4.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#induction | source/paper.txt#lem-4.13-proof@L2937-L2944 | Property 3
EDGE: def:hatMap_prime | source/paper.txt#lem-4.13-proof@L2937-L2944 | 'and the definition of M-hat'_{0,inf}': the submap weakly left of beta_0^L u beta_0
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2937-L2944 | the index sets
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.13#partition-of-times
KIND: step
TITLE: S_1 u S_2 = E(M_{0,inf}) and E(M-hat_{0,inf}) u E(M-hat'_{0,inf} minus beta_0) = E(M_{0,inf}), so (4.11) and (4.12) are equalities
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2946-L2955
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2946-L2955
CONTRACT_ID: E.step.lem4_13.partition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: S_1 u S_2 = E(M_{0,inf}) by the infinite KMSW procedure (the intervals [N_k^R, N_k^L - 1] and [N_k^L, N_{k+1}^R - 1] partition Z>=0 as N_k -> infinity), and E(M-hat_{0,inf}) u E(M-hat'_{0,inf} minus beta_0) = E(M_{0,inf}) by the definitions; with S_1 in E(M-hat) and S_2 in E(M-hat' minus beta_0) this gives S_1 = E(M-hat_{0,inf}) and S_2 = E(M-hat'_{0,inf} minus beta_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#finite, eq:4.11, eq:4.12, def:2.9, def:2.11#edge-enumeration, def:hatMap, def:hatMap_prime, def:4.1#flags-and-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#finite | source/paper.txt#lem-4.13-proof@L2946-L2948 | N_k -> infinity so that the time intervals cover Z>=0
EDGE: eq:4.11 | source/paper.txt#lem-4.13-proof@L2946-L2955 | S_1 in E(M-hat)
EDGE: eq:4.12 | source/paper.txt#lem-4.13-proof@L2946-L2955 | S_2 in E(M-hat' minus beta_0)
EDGE: def:2.9 | source/paper.txt#lem-4.13-proof@L2946-L2948 | S_1 u S_2 = E(M_{0,inf}) by the infinite KMSW procedure
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.13-proof@L2946-L2948 | {lambda_j} enumerates the non-missing edges
EDGE: def:hatMap | source/paper.txt#lem-4.13-proof@L2948-L2950 | definition of M-hat_{0,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.13-proof@L2948-L2950 | definition of M-hat'_{0,inf}
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#lem-4.13-proof@L2948-L2955 | E(M-hat) and E(M-hat' minus beta_0) are disjoint (shared boundary beta_0 only)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: (new, no S4 ID) turning the two inclusions plus the union identity into equalities needs the disjointness E(M-hat_{0,inf}) cap E(M-hat'_{0,inf} minus beta_0) = empty, which holds by the definitions (the two maps share only beta_0) but is not stated.

NODE: lem:4.13#first-statement
KIND: step
TITLE: Lemma 4.13, first statement: N_k^L is the smallest n >= N_k^R + 1 with lambda_n in E(M-hat'_{0,inf}) minus beta_0, and N_{k+1}^R is the smallest n >= N_k^L + 1 with lambda_n in E(M-hat_{0,inf})
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2951-L2954
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2951-L2954
CONTRACT_ID: E.step.lem4_13.first
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: N_k^L = min{n >= N_k^R + 1 : lambda_n in E(M-hat'_{0,inf}) minus beta_0} and N_{k+1}^R = min{n >= N_k^L + 1 : lambda_n in E(M-hat_{0,inf})}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#partition-of-times, eq:4.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#partition-of-times | source/paper.txt#lem-4.13-proof@L2951-L2953 | 'This proves the first statement of this lemma': S_1 = E(M-hat), S_2 = E(M-hat' minus beta_0)
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2951-L2953 | the times N_k^L, N_{k+1}^R delimit the blocks S_1, S_2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.13#second-statement
KIND: step
TITLE: Lemma 4.13, second statement: Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1), k >= 1
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2954-L2955
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2954-L2955
CONTRACT_ID: E.step.lem4_13.second
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for all k >= 1 (4.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.8, lem:4.13#induction
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.8 | source/paper.txt#lem-4.13-proof@L2954-L2955 | the display
EDGE: lem:4.13#induction | source/paper.txt#lem-4.13-proof@L2954-L2955 | 'follows from Property 4'
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.13#built-from-Zhat
KIND: step
TITLE: Lemma 4.13, last statement: (M-hat_{0,inf}, lambda_0) is built from the concatenated walk Z-hat via the infinite KMSW procedure
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L2954-L2957
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2954-L2957
CONTRACT_ID: E.step.lem4_13.built
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: (M-hat_{0,inf}, lambda_0) equals the infinite KMSW map (Definition 2.9) of the walk Z-hat of (4.9); in particular its edges are the lambda_j, j in S_1, in this order
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#induction, lem:4.13#first-statement, lem:4.13#second-statement, eq:4.9, def:2.3#case-1b, def:2.3#case-2b, def:2.9
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#induction | source/paper.txt#lem-4.13-proof@L2954-L2957 | 'follows from Property 4'
EDGE: lem:4.13#first-statement | source/paper.txt#lem-4.13-proof@L2954-L2957 | E(M-hat_{0,inf}) = S_1: the right excursions
EDGE: lem:4.13#second-statement | source/paper.txt#lem-4.13-proof@L2954-L2957 | each excursion k >= 2 begins with the forced step (1,-1)
EDGE: eq:4.9 | source/paper.txt#lem-4.13-proof@L2954-L2957 | the walk Z-hat
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.13-proof@L2954-L2957 | 'Definitions 2.3 and 2.9': the steps in Case (1)(b) and (2)(b) carry the state across the removed left excursions
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.13-proof@L2954-L2957 | 'Definitions 2.3 and 2.9'
EDGE: def:2.9 | source/paper.txt#lem-4.13-proof@L2954-L2957 | infinite KMSW procedure
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 section 3 (BG25 Lemma 5.13 carry-over; verified numerically by the 'M-hat = KMSW(Z-hat)' rotation-system comparison on 149 385 edge identifications): the identification of the map built from Z-hat with M-hat_{0,inf} (the construction removes left excursions between forced (1,-1) steps without altering the state) is asserted from Property 4 and Defs 2.3, 2.9 only. Carrier change (map <-> walk).

NODE: lem:4.13
KIND: lemma
TITLE: Lemma 4.13: stopping times (4.7); N_k^L, N_{k+1}^R characterised as first times in E(M-hat'_{0,inf}) minus beta_0 and E(M-hat_{0,inf}); (4.8); M-hat_{0,inf} is built from the concatenated walk Z-hat of (4.9)
STATEMENT_SOURCE: source/paper.txt#lem-4.13@L2844-L2880
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L2891-L3063
CONTRACT_ID: paper.lemma_4_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: with N_1^R = 0 and (4.7), for all k in Z>=1: N_k^L is the smallest n >= N_k^R + 1 for which lambda_n in E(M-hat'_{0,inf}) minus beta_0 and N_{k+1}^R is the smallest n >= N_k^L + 1 for which lambda_n in E(M-hat_{0,inf}); Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) (4.8); and (M-hat_{0,inf}, lambda_0) is built from the walk Z-hat of (4.9) via the infinite KMSW procedure of Definition 2.9
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.7, lem:4.13#finite, lem:4.13#first-statement, lem:4.13#second-statement, eq:4.9, lem:4.13#built-from-Zhat, def:hatMap, def:hatMap_prime
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.7 | source/paper.txt#lem-4.13@L2844-L2851 | the stopping times
EDGE: lem:4.13#finite | source/paper.txt#lem-4.13@L2891-L2894 | almost sure finiteness
EDGE: lem:4.13#first-statement | source/paper.txt#lem-4.13@L2951-L2954 | first statement
EDGE: lem:4.13#second-statement | source/paper.txt#lem-4.13@L2954-L2955 | second statement (4.8)
EDGE: eq:4.9 | source/paper.txt#lem-4.13@L2873-L2880 | the concatenated walk
EDGE: lem:4.13#built-from-Zhat | source/paper.txt#lem-4.13@L2954-L2957 | last statement
EDGE: def:hatMap | source/paper.txt#lem-4.13@L2844-L2880 | M-hat_{0,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.13@L2844-L2880 | M-hat'_{0,inf}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Generalized counterpart of [BG25, Lemmas 5.12, 5.13] but some of the characterisations there do not hold in this setting (L2882-2884; S4 section 3: BG25 (5.11) has '=' for N^L and R(N_k^L)-1; negative controls show each change is necessary). The [BG25, Section 5.5] passage is attribution only (coverage EXCLUDED). Not a frozen anchor; consumed by the law statement.

NODE: prop:4.1#law-reduction
KIND: step
TITLE: Law statement, reduction: comparing with Definition 3.1 it suffices that the law of Z-hat under P equals the law P-hat_{(0,0)} of the encoding walk, i.e. that both Markov laws have the same transition function
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3064-L3074
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3064-L3074
CONTRACT_ID: E.step.prop4_1.law_red
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: since (M-hat_{0,inf}, lambda_0) is built from Z-hat (Lemma 4.13) and the quadrant map (M-hat, lambda-hat_0) from Z-hat with law P-hat_{(0,0)} (Definition 3.1), the law statement follows from: law of Z-hat under P = P-hat_{(0,0)} (both walks start at (0,0)), i.e. equal transition functions
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#built-from-Zhat, def:3.1, def:IsQuadrantLaw, eq:3.3-3.4.wd, def:2.9
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#built-from-Zhat | source/paper.txt#prop-4.1-law-proof@L3067-L3069 | 'Then Lemma 4.13 says that (M-hat_{0,inf}, lambda_0) is built from Z-hat via the infinite KMSW procedure'
EDGE: def:3.1 | source/paper.txt#prop-4.1-law-proof@L3069-L3072 | 'Comparing this to Definition 3.1'
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1-law-proof@L3069-L3074 | P-hat_{(0,0)} of (3.3), (3.4) (h-transform)
EDGE: eq:3.3-3.4.wd | source/paper.txt#prop-4.1-law-proof@L3069-L3074 | existence and uniqueness of P-hat_{(0,0)}
EDGE: def:2.9 | source/paper.txt#prop-4.1-law-proof@L3067-L3069 | infinite KMSW procedure
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: rooted map <-> encoding walk; the equality of rooted-class laws from equality of walk laws is by cylinder probabilities (AUTO-9).

NODE: prop:4.1#law-pieces-iid
KIND: step
TITLE: Law statement: Z-hat is a concatenation of i.i.d.-type pieces: strong Markov at N_k^R, N_k^L a stopping time of L alone, conditional R-steps with law nu_{R|L}, forced step (1,-1)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
CONTRACT_ID: E.step.prop4_1.law_pieces
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: under P the L-steps of Z-hat are obtained from the underlying i.i.d. nu_L steps (the kept steps and the drop steps) by replacing each first jump below the current floor by +1 (the new floor is the position after the replacement); since N_k^L depends on L alone the R-steps of an excursion are conditionally independent with law nu_{R|L} given the L-steps; the forced step (1,-1) at N_{k+1}^R has nu_{R|L}(-1 | +1) = 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#second-statement, eq:4.7, eq:4.9, lem:4.13#finite, ext:strong-markov-walk, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#second-statement | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | the forced step (4.8)
EDGE: eq:4.7 | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | N_k^L stopping time of L alone, N_{k+1}^R of R after N_k^L
EDGE: eq:4.9 | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | the concatenation Z-hat
EDGE: lem:4.13#finite | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | all N_k finite
EDGE: ext:strong-markov-walk | source/paper.txt#prop-4.1-law-proof@L3075-L3078 | pieces started at N_k^R are independent and identically distributed
EDGE: def:Weights.nu | source/paper.txt#prop-4.1-law-proof@L3075-L3078 | marginal nu_L and conditional nu_{R on L} of nu
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P7: 'adding i.i.d. steps nu_L ..., replacing its first jump below 0 by a jump of amplitude +1, and then iterating' is correct only with this reading (checked exactly): after a replaced jump the new floor is the position after the replacement. The underlying walk consists of the kept steps and the drop steps, which are i.i.d. nu_L by the strong Markov property at N_k^R and because N_k^L depends on L only; the R-steps are conditionally independent with law nu_{R|L}. None of this is written.

NODE: prop:4.1#ber93-flip-description
KIND: step
TITLE: [Ber93] route: L-hat equals a nu_L-random walk with every jump below its previous minimum replaced by +1 (the setting of [Ber93, Theorem 2.4(i)] after reversing signs)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
CONTRACT_ID: E.step.prop4_1.ber_flip
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: L-hat is obtained by running a one-dimensional random walk with i.i.d. nu_L steps and replacing every jump below its previous minimum by a jump of amplitude +1; this is the setting of [Ber93, Theorem 2.4(i)] after reversing all the signs
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13, prop:4.1#law-pieces-iid, def:Weights.nu, ext:ber93
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13 | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | 'By Lemma 4.13, starting from 0 at time 0, we obtain L-hat by ...'
EDGE: prop:4.1#law-pieces-iid | source/paper.txt#prop-4.1-law-proof@L3075-L3079 | the piece decomposition and the i.i.d. underlying steps
EDGE: def:Weights.nu | source/paper.txt#prop-4.1-law-proof@L3075-L3078 | nu_L
EDGE: ext:ber93 | source/paper.txt#prop-4.1-law-proof@L3079-L3080 | the setting of [Ber93, Theorem 2.4(i)]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P7: equivalence of the two descriptions (iterate-per-excursion versus global flip of every strict new minimum) is the Pitman-type pathwise map via the invariant v - b = p - m (position minus floor equals underlying position minus running minimum); not stated.

NODE: prop:4.1#ber93-thm24
KIND: application
TITLE: [Ber93] route: [Ber93, Thm 2.4(i)] after reversing signs: the law of L-hat under P equals P^up
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3081-L3086
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3081-L3086
CONTRACT_ID: E.app.prop4_1.ber24
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); sign reversal of [Ber93, Theorem 2.4(i)] (the arrow is also reversed)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: the law of L-hat under P equals the law P^up (the sign-reversed process of [Ber93, Theorem 2.4(i)])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ber93, prop:4.1#ber93-flip-description
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ber93 | source/paper.txt#prop-4.1-law-proof@L3084-L3086 | [Ber93, Theorem 2.4(i)] after reversing the signs
EDGE: prop:4.1#ber93-flip-description | source/paper.txt#prop-4.1-law-proof@L3075-L3084 | the premise of [Ber93, Theorem 2.4(i)]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 sections 5, 8: [Ber93] was not available offline and was not checked by the audit; the premises (i.i.d. steps, replacement of jumps below the previous minimum by +1) are exactly those established in the flip description.

NODE: eq:4.13
KIND: definition
TITLE: (4.13): h(x) = 1 + E_{(0,0)}[ sum_{j=1}^{sigma(0)-1} 1{L(j) >= -x} ], x in Z>=0, with sigma(0) = inf{k >= 1 : L(k) >= 0}
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3081-L3095
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); P_{(0,0)} the law of Z started at (0,0); sigma(0) := inf{k >= 1 : L(k) >= 0}
SOURCE_QUANTIFIERS: x in Z>=0
SOURCE_CONCLUSION: h(x) := 1 + E_{(0,0)}[ sum_{j=1}^{sigma(0)-1} 1{L(j) >= -x} ] for all x in Z>=0 (4.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.lawN | source/paper.txt#prop-4.1-law-proof@L3081-L3092 | P_{(0,0)} is the law of the walk Z from (0,0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.1#ber93-thm23
KIND: application
TITLE: [Ber93] route: [Ber93, Thm 2.3] after reversing signs: P^up is the h-transform of P_{(0,0)} by h of (4.13)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3085-L3095
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3085-L3095
CONTRACT_ID: E.app.prop4_1.ber23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); sign reversal of [Ber93, Theorem 2.3]
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: P^up is equal to the h-transform of P_{(0,0)} by the function h of (4.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ber93, eq:4.13, def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ber93 | source/paper.txt#prop-4.1-law-proof@L3085-L3087 | [Ber93, Theorem 2.3] after reversing the signs
EDGE: eq:4.13 | source/paper.txt#prop-4.1-law-proof@L3087-L3095 | the function h
EDGE: def:Weights.lawN | source/paper.txt#prop-4.1-law-proof@L3085-L3087 | P_{(0,0)}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 8: not checked ([Ber93] unavailable offline).

NODE: eq:4.14
KIND: display
TITLE: (4.14): U(x) = h(x) for x in Z>=0, by the duality lemma (reversing the steps of L)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3096-L3137
PROOF_SOURCE: -
CONTRACT_ID: paper.eq_4_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); (H,T) the strict descending ladder process of L|[0,inf) (3.1); U the renewal function (3.2); h of (4.13)
SOURCE_QUANTIFIERS: x in Z>=0
SOURCE_CONCLUSION: U(x) = sum_{k>=0} P_{(0,0)}[H_k <= x] = 1 + sum_{j>=1} P_{(0,0)}[L(j) < L(n) for all 0 <= n <= j-1, L(j) >= -x] = 1 + sum_{j>=1} P_{(0,0)}[L(n) < 0 for all 1 <= n <= j, L(j) >= -x] = 1 + E_{(0,0)}[sum_{j=1}^{sigma(0)-1} 1{L(j) >= -x}] = h(x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.13, def:Weights.U, def:ladderH, ext:fel71-duality, def:Weights.lawN
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.13 | source/paper.txt#prop-4.1-law-proof@L3135-L3137 | the right-hand side h(x)
EDGE: def:Weights.U | source/paper.txt#prop-4.1-law-proof@L3099-L3101 | 'recall the renewal function U(x) in (3.2)'
EDGE: def:ladderH | source/paper.txt#prop-4.1-law-proof@L3096-L3099 | 'recall the strict descending ladder process (H,T) of L on [0,inf)'
EDGE: ext:fel71-duality | source/paper.txt#prop-4.1-law-proof@L3099-L3101 | duality lemma, reversing the steps of L ([Fel71, p. 395, XII.2])
EDGE: def:Weights.lawN | source/paper.txt#prop-4.1-law-proof@L3099-L3137 | P_{(0,0)}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 5: (4.14) is correct; the identification of the first and last lines is the termwise reversal of steps (verified exactly for four laws), with {L(n) < 0, 1 <= n <= j} = {sigma(0) > j}.

NODE: prop:4.1#law-route-ber93
KIND: route
TITLE: Law statement, the paper's route: [Ber93, Theorems 2.3, 2.4(i)] after sign reversal plus the duality computation (4.13)-(4.14): the law of L-hat is the first-coordinate law of P-hat_{(0,0)}
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3140
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3140
CONTRACT_ID: E.route.prop4_1.ber93
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: the law of L-hat under P equals P^up = the h-transform of P_{(0,0)} by h = U, which is the marginal law of the first coordinate under P-hat_{(0,0)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#ber93-thm24, prop:4.1#ber93-thm23, eq:4.14, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: prop:4.1#law-statement
EDGE: prop:4.1#ber93-thm24 | source/paper.txt#prop-4.1-law-proof@L3081-L3086 | law of L-hat equals P^up
EDGE: prop:4.1#ber93-thm23 | source/paper.txt#prop-4.1-law-proof@L3085-L3095 | P^up is the h-transform by h
EDGE: eq:4.14 | source/paper.txt#prop-4.1-law-proof@L3096-L3140 | h = U
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1-law-proof@L3138-L3140 | the first-coordinate law of P-hat_{(0,0)} is the U-h-transform (3.3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route of the source. Depends on the external theorem [Ber93] (ext:ber93), which the audit could not read (S4-Q4, section 8).

NODE: prop:4.1#bcomb-weights
KIND: step
TITLE: B-comb route: weight bookkeeping: P[L-hat|[0,n] = p] = nu_L(p) times the sum over admissible forced-step sets S of the product of h(f_i - f_{i-1})
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
CONTRACT_ID: E.step.prop4_1.bcomb_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n in Z>=0; paths p of length n
SOURCE_CONCLUSION: pieces started at floor v are independent and identically distributed (strong Markov at N_k^R); a piece leaves from position w with probability P[a <= -(w-v)-1] = nu_1 h(w-v+1) and the forced step (1,-1) therefore has weight nu_1 h instead of nu_1; hence P[Z-hat|[0,n] = p] = nu(p) sum_S prod_i h(f_i - f_{i-1}) (S ranging over the sets of forced-step times, f_i the floors)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#law-pieces-iid, lem:4.13#second-statement, eq:4.7, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#law-pieces-iid | source/paper.txt#prop-4.1-law-proof@L3075-L3079 | pieces and floors; N_k^L depends on L alone; discarded segments contribute probability 1
EDGE: lem:4.13#second-statement | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | the forced step (1,-1) at N_{k+1}^R
EDGE: eq:4.7 | source/paper.txt#prop-4.1-law-proof@L3075-L3077 | the floors and the exit time N_k^L
EDGE: def:Weights.nu | source/paper.txt#prop-4.1-law-proof@L3075-L3078 | nu_1 = nu(1,-1) and the L-marginal
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route AUTO-10 (Prop 4.1's law statement via the B-comb/B-law identity, no [Ber93]); NOT in the paper. Modelled from S4 section 5 (a source audit, not a design plan) by its top-level inputs only. S4: needs from Lemma 4.13 exactly what the paper proves (stopping-time structure, finiteness, the forced step, the KMSW side); the R-coordinate being nu_{R|L} given L-hat is prop:4.1#law-R-coordinate. Weight bookkeeping verified exactly (S4 section 5, quadrant.py lhat).

NODE: prop:4.1#bcomb-identity
KIND: step
TITLE: B-comb route: the B-comb identity sum_S prod h(f_i - f_{i-1}) = U(l_n), hence P[L-hat|[0,n] = p] = nu_L(p) U(l_n) (the first-coordinate law of P-hat_{(0,0)} in the form (3.4))
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3140
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3140
CONTRACT_ID: E.step.prop4_1.bcomb_identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); l_n the final position of the path p
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: for upward skip-free L the admissible sets S correspond bijectively to subsets of levels (exactly one admissible time t(f) = 1 + max{t : l_t < f} per level f), so sum_S prod h(f_i - f_{i-1}) = sum_k P[H_1 + ... + H_k <= l_n] = U(l_n) with P[H = j] = h(j); consequently the path law of L-hat is nu_L(p) U(l_n), equal to the first-coordinate path law of P-hat_{(0,0)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#bcomb-weights, def:ladderH, def:Weights.U, eq:1.9, def:Weights.nu, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#bcomb-weights | source/paper.txt#prop-4.1-law-proof@L3075-L3080 | the weight formula nu(p) sum_S prod h
EDGE: def:ladderH | source/paper.txt#prop-4.1-law-proof@L3096-L3099 | ladder heights H_k
EDGE: def:Weights.U | source/paper.txt#prop-4.1-law-proof@L3099-L3101 | U(x) = sum_k P[H_k <= x]
EDGE: eq:1.9 | source/paper.txt#prop-4.1-law-proof@L3075-L3080 | zero mean (sum_j h(j) = E[a^-]/nu_1 = 1)
EDGE: def:Weights.nu | source/paper.txt#prop-4.1-law-proof@L3075-L3078 | ladder-height law P[H = j] = h(j) = P[a <= -j]/nu_1
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1-law-proof@L3138-L3140 | target: first-coordinate path law nu_L(p) U(l_n) of (3.4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route AUTO-10, not in the paper (S4 section 5: verified exactly for laws A, C, E, F with path law nu_L(p) U(l_n), max deviation 4e-19, negative control deviates by 5e-3). Same ladder-height-law input as the Lemma 3.9 re-route (slice C), which is not a prerequisite here.

NODE: prop:4.1#law-route-bcomb
KIND: route
TITLE: Law statement, adopted re-route (AUTO-10): the B-comb identity gives the path law nu_L(p) U(l_n) of L-hat, with no use of [Ber93]
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3140
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L153-L165
CONTRACT_ID: E.route.prop4_1.bcomb
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: the law of L-hat under P equals the marginal law of the first coordinate under P-hat_{(0,0)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#bcomb-identity, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: prop:4.1#law-statement
EDGE: prop:4.1#bcomb-identity | source/paper.txt#prop-4.1-law-proof@L3075-L3140 | path law of L-hat is nu_L(p) U(l_n)
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1-law-proof@L3138-L3140 | the first-coordinate path law of P-hat_{(0,0)} is nu_L(p) U(l_n) by (3.4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 / S4-Q4: re-route keeping the statement; the route is modelled only by its top-level inputs via S4 section 5. PROOF_SOURCE is the pinned re-route record (CORPUS, AUTO-16).

NODE: prop:4.1#law-R-coordinate
KIND: step
TITLE: Law statement: conditioned on the first coordinates, the steps of R-hat under P and of the second coordinate under P-hat_{(0,0)} both have the conditional law nu_{R|L} of nu
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3138-L3143
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3138-L3143
CONTRACT_ID: E.step.prop4_1.law_R
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071)
SOURCE_QUANTIFIERS: n = 0
SOURCE_CONCLUSION: given the first coordinates, the conditional law of the steps of R-hat under P and the conditional law of the steps of the second coordinate under P-hat_{(0,0)} are both the marginal law nu_{R/L} of nu on its second coordinate conditioned on the first
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#law-pieces-iid, def:IsQuadrantLaw, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#law-pieces-iid | source/paper.txt#prop-4.1-law-proof@L3138-L3141 | conditional law of R-hat steps given L-hat under P
EDGE: def:IsQuadrantLaw | source/paper.txt#prop-4.1-law-proof@L3139-L3142 | transition kernel (3.3): U(x2)/U(x1) nu(x2-x1, y2-y1)
EDGE: def:Weights.nu | source/paper.txt#prop-4.1-law-proof@L3139-L3143 | nu_{R on L}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P7 (last paragraph): the R-coordinate being nu_{R|L} given L-hat (which identifies Z-hat, not only L-hat, with P-hat_{(0,0)} in Def 3.1 (3.3)-(3.4)) is stated in one sentence; the proof that N_k^L depends on L only is in prop:4.1#law-pieces-iid.

NODE: prop:4.1#law-statement
KIND: step
TITLE: Proof of the law statement of Prop 4.1: (M-hat_{0,inf}, lambda_0) has the law of the quadrant map (M-hat, lambda-hat_0) (two routes for the first-coordinate law)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-law-proof@L3064-L3143
PROOF_SOURCE: source/paper.txt#prop-4.1-law-proof@L3064-L3143
CONTRACT_ID: E.step.prop4_1.law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); n in Z
SOURCE_QUANTIFIERS: n in Z (reduced to n = 0); r and ball class c
SOURCE_CONCLUSION: (M-hat_{n,inf}, lambda_n) has the same law as the quadrant map (M-hat, lambda-hat_0) of Definition 3.1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#stationarity-reduction, prop:4.1#law-reduction, prop:4.1#law-R-coordinate, lem:4.13
ROUTES: prop:4.1#law-route-ber93, prop:4.1#law-route-bcomb
ROUTE_FOR: -
EDGE: prop:4.1#stationarity-reduction | source/paper.txt#prop-4.1-law-proof@L3064-L3065 | 'thanks to the stationarity of Z'
EDGE: prop:4.1#law-reduction | source/paper.txt#prop-4.1-law-proof@L3064-L3074 | reduction to the transition function
EDGE: prop:4.1#law-R-coordinate | source/paper.txt#prop-4.1-law-proof@L3138-L3143 | the second coordinate
EDGE: lem:4.13 | source/paper.txt#prop-4.1-law-proof@L3065-L3068 | M-hat_{0,inf} built from Z-hat
EDGE: prop:4.1#law-route-ber93 | source/paper.txt#prop-4.1-law-proof@L3075-L3140 | paper's route: [Ber93] with (4.13)-(4.14) (law of the first coordinate)
EDGE: prop:4.1#law-route-bcomb | source/paper.txt#prop-4.1-law-proof@L3075-L3140 | adopted re-route AUTO-10: B-comb identity (law of the first coordinate)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ROUTES cover the identification of the first-coordinate law of Z-hat (the only place the two proofs differ); the reduction and the R-coordinate are common.

NODE: prop:4.1#proof
KIND: step
TITLE: Proof of Prop 4.1: independence (via the reflection at tau_1) and identification of the law of the quadrant map (via Lemma 4.13)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-proof@L2541-L3143
PROOF_SOURCE: source/paper.txt#prop-4.1-proof@L2541-L3143
CONTRACT_ID: E.proof.prop4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); n in Z
SOURCE_QUANTIFIERS: n in Z fixed
SOURCE_CONCLUSION: for each n in Z, (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent and (M-hat_{n,inf}, lambda_n) has the law of the quadrant map (M-hat, lambda-hat_0) of Definition 3.1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#independence-statement, prop:4.1#law-statement
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#independence-statement | source/paper.txt#prop-4.1-proof@L2725-L2816 | proof of the first statement
EDGE: prop:4.1#law-statement | source/paper.txt#prop-4.1-proof@L3064-L3143 | proof of the law statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (owned by E); prop:4.1 (root, slice D) has DEPS prop:4.1#proof. The proof adapts [BG25, Prop 5.1] and [BG25, Section 5.5] (attribution only, EXCLUDED; the paper says it adapts them 'to fit our much more general setting'). The a.s.-defined conjuncts of the frozen anchor (AUTO-14) are those of def:hatMap/def:hatMap_prime.

NODE: ext:ber93
KIND: external
TITLE: [Ber93, Theorems 2.3 and 2.4(i)]: replacing jumps below the previous minimum by +1 yields the h-transformed law; description of the h-transform
STATEMENT_SOURCE: external:Ber93#thm2.3-2.4
PROOF_SOURCE: external:Ber93#proof
CONTRACT_ID: ext.ber93
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a one-dimensional random walk (signs reversed relative to the paper's use)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: running a one-dimensional random walk and replacing every jump below its previous minimum by +1 yields a process whose law is the h-transform of the walk conditioned to stay non-negative (Thm 2.4(i)), with h as in Thm 2.3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L2836, L3080, L3084-3086 (inventory inv:cite:L2836:Ber93 etc.). Statement not read (S4 section 8: not available offline); content as used by the paper. Replaceable by the B-comb route.

NODE: ext:fel71-duality
KIND: external
TITLE: [Fel71, p. 395, Section XII.2]: the duality lemma (reversing the steps of a random walk)
STATEMENT_SOURCE: external:Fel71#XII.2
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-duality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a random walk with i.i.d. steps
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a random walk with i.i.d. steps, (S_1,...,S_j) and (S_j - S_{j-1}, ..., S_j - S_0) have the same law; so the event that j is a strict descending ladder epoch equals, in probability, the event that the reversed walk stays negative on [1,j]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L3100. Standard time-reversal lemma.

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **551**
* Frozen anchors: **91**
* Versioned statement contracts: **551**
* Total edges: **1761**
* Root-closure nodes: **551**
* Dependency leaves in root closure: **34**
* Assumption boundary leaves: **1**
* External boundary leaves: **26**
* Alternative routes: **16**
* Topology review queue: **551**
* Explicit source gaps: **104**
* Coverage items: **595**; excluded: **166**

### Roots

* `thm:1.6` [PROPOSED; frozen] — contract `paper.thm_1_6@1`
* `thm:1.7.i` [PROPOSED; frozen] — contract `paper.thm_1_7_i@1`
* `thm:1.7.ii` [PROPOSED; frozen] — contract `paper.thm_1_7_ii@1`
* `thm:1.7.iii` [PROPOSED; frozen] — contract `paper.thm_1_7_iii@1`
* `thm:1.7.iv` [PROPOSED; frozen] — contract `paper.thm_1_7_iv@1`
* `prop:1.8.exists_y` [PROPOSED; frozen] — contract `paper.prop_1_8_exists_y@1`
* `prop:1.8.exists_z` [PROPOSED; frozen] — contract `paper.prop_1_8_exists_z@1`
* `prop:1.8.i` [PROPOSED; frozen] — contract `paper.prop_1_8_i@1`
* `prop:1.8.ii` [PROPOSED; frozen] — contract `paper.prop_1_8_ii@1`
* `prop:1.8.iii` [PROPOSED; frozen] — contract `paper.prop_1_8_iii@1`
* `prop:1.8.iv` [PROPOSED; frozen] — contract `paper.prop_1_8_iv@1`
* `prop:1.8.v` [PROPOSED; frozen] — contract `paper.prop_1_8_v@1`
* `prop:1.8.law_z` [PROPOSED; frozen] — contract `paper.prop_1_8_law_z@1`
* `thm:2.5` [PROPOSED; frozen] — contract `paper.thm_2_5@1`
* `cor:2.6` [PROPOSED; frozen] — contract `paper.cor_2_6@1`
* `prop:2.11.exists` [PROPOSED; frozen] — contract `paper.prop_2_11_exists@1`
* `prop:2.11.limit` [PROPOSED; frozen] — contract `paper.prop_2_11_limit@1`
* `prop:2.11.limit_properties` [PROPOSED; frozen] — contract `paper.prop_2_11_limit_properties@1`
* `lem:2.13.boundaries` [PROPOSED; frozen] — contract `paper.lemma_2_13_boundaries@1`
* `lem:2.13.submap` [PROPOSED; frozen] — contract `paper.lemma_2_13_submap@1`
* `lem:2.14` [PROPOSED; frozen] — contract `paper.lemma_2_14@1`
* `lem:2.15.right` [PROPOSED; frozen] — contract `paper.lemma_2_15_right@1`
* `lem:2.15.left` [PROPOSED; frozen] — contract `paper.lemma_2_15_left@1`
* `lem:2.18` [PROPOSED; frozen] — contract `paper.lemma_2_18@1`
* `lem:2.19.leftmost` [PROPOSED; frozen] — contract `paper.lemma_2_19_leftmost@1`
* `lem:2.19.rightmost` [PROPOSED; frozen] — contract `paper.lemma_2_19_rightmost@1`
* `eq:3.3-3.4.wd` [PROPOSED; frozen] — contract `paper.exists_unique_quadrantLaw@1`
* `prop:3.3` [PROPOSED; frozen] — contract `paper.prop_3_3@1`
* `lem:3.6` [PROPOSED; frozen] — contract `paper.lemma_3_6@1`
* `prop:3.7` [PROPOSED; frozen] — contract `paper.prop_3_7@1`
* `lem:3.11` [PROPOSED; frozen] — contract `paper.lemma_3_11@1`
* `lem:3.14` [PROPOSED; frozen] — contract `paper.lemma_3_14@1`
* `prop:4.1` [PROPOSED; frozen] — contract `paper.prop_4_1@1`
* `lem:4.7` [PROPOSED; frozen] — contract `paper.lemma_4_7@1`
* `lem:4.12` [PROPOSED; frozen] — contract `paper.lemma_4_12@1`

### Topology review queue

* `arg:4.9` [PROPOSED] — Argument 4.9 (general reflection argument): results of Sections 4.2-4.3 for k >= 0 transfer, via Lemma 4.2, strong Markov at tau_1 and the reflection of Lemma 2.14, to left-boundary data y_k of M-hat_{0,inf} and M_{0,inf}
* `arg:4.9#IS-4` [PROPOSED] — IS-4 (quadrant reflection symmetry): the quadrant law is invariant under dagger (mirror and re-rooting at the other boundary), up to Omega <-> Omega*
* `arg:4.9#IS-5` [PROPOSED] — IS-5 (transport): an almost sure property of the Omega*-quadrant class transports to the corresponding property of the left boundary y_k of M-hat_{0,inf}
* `arg:4.9#dual-weights-version` [PROPOSED] — Argument 4.9: Omega* satisfies (1.3)-(1.5), so the properties hold for the reflected quadrant class M-hat-bar_{tau-bar_1,inf}
* `arg:4.9#paths-from-x-in-hat` [PROPOSED] — Argument 4.9, first sentence: for k >= 0 every directed path in M_{0,inf} starting from x_k lies in M-hat_{0,inf}
* `arg:4.9#paths-from-y-in-hat` [PROPOSED] — Argument 4.9, last sentence: for k >= 0 every directed path in M_{0,inf} starting from y_k lies in M-hat_{0,inf}
* `arg:4.9#properties-of-hat` [PROPOSED] — Argument 4.9: for k >= 0, Theorems 1.6, 1.7 and the results of Section 4.3 are properties of M-hat_{0,inf}
* `arg:4.9#q-flip` [PROPOSED] — Argument 4.9, final paragraph: q-most becomes q-bar-most after reflection; since q is arbitrary, all results of Section 4.4 hold under the q-most convention
* `arg:4.9#reflect-dictionary` [PROPOSED] — Argument 4.9: dictionary between right-boundary data of M-hat-bar_{tau-bar_1,inf} and left-boundary data of M-hat_{tau_1,inf}, with q-bar <-> q
* `arg:4.9#reflection-identity` [PROPOSED] — Argument 4.9: phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} (as unrooted maps with boundaries)
* `arg:4.9#strong-markov-back` [PROPOSED] — Argument 4.9: the reflected properties hold for M-hat_{0,inf}, stated for y_k, k >= 0 (strong Markov at tau_1 again)
* `arg:4.9#strong-markov-forward` [PROPOSED] — Argument 4.9: (M-hat_{tau_1,inf}, lambda_{tau_1}) has the law of (M-hat_{0,inf}, lambda_0), so the properties also hold for M-hat_{tau_1,inf}
* `asm:weights` [PROPOSED] — Standing assumptions (1.3)-(1.5) on the weights
* `bg25:eq4.10` [PROPOSED] — XDP additivity along cut vertices, (4.10)
* `bg25:eq4.11` [PROPOSED] — i.i.d. walk segments Z_j = (Z-hat(.+T_{j-1}) - Z-hat(T_{j-1}))|[0,T_j - T_{j-1}], (4.11)
* `bg25:eq4.12` [PROPOSED] — Additivity of Z-hat(T_m) and XDP over the segments, (4.12)
* `bg25:eq4.13#Ek` [PROPOSED] — E_k(s) = {min{L-hat(T_{m_k}), -R-hat(T_{m_k})} >= s+1}, (4.13)
* `bg25:eq4.14` [PROPOSED] — E[X^L X^R | F_k] 1_{E_k} = E[X^L | F_k] E[X^R | F_k] 1_{E_k}, (4.14)
* `bg25:eq4.3#Fn` [PROPOSED] — F_n = A_n cap {L-hat(n) in [n^{1/2}/100, 100 n^{1/2}]}, (4.3)
* `bg25:eq4.5#lower-bound` [PROPOSED] — p N^{1/2} <= P[E_N] N^{1/2} <= E[sum_{n=ceil(N/2)}^N 1_{F_n}] = sum P[F_n], (4.5)
* `bg25:eq4.7` [PROPOSED] — tau_k^R = min{n >= 0 : R-hat(n) = -k}, (4.7)
* `bg25:eq4.8` [PROPOSED] — m_k = max{m : T_m <= tau_k^R} and the map M-hat(T_{m_k}), (4.8)
* `bg25:eq4.8#mk-to-infinity` [PROPOSED] — m_k -> infinity almost surely as k -> infinity
* `bg25:eq4.9` [PROPOSED] — F_k = sigma(Z-hat(.+T_{m_k})|[0,infinity), XDP_{M-hat}(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)), (4.9)
* `bg25:lem4.12#EN-implies-Fn` [PROPOSED] — On E_N, F_n holds at >= N^{1/2} integers n in [N/2,N]
* `bg25:lem4.12#EN-prob` [PROPOSED] — There is a universal p in (0,1) with P-hat_(0,0)[E_N] >= p for N >= 100
* `bg25:lem4.12#cond-Bn` [PROPOSED] — P-hat_(0,0)[B_n | F_n] >= n^{-1/2}/101 (4.4), with Lemma 3.10 (s = 0) in place of BG25 Lemma 4.10 and the factor c_U
* `bg25:lem4.12#dyadic-sum` [PROPOSED] — c <= sum_{n=ceil(N/2)}^N P[A_n cap B_n] for N >= 100; summing over N = 2^k diverges
* `bg25:lem4.13` [PROPOSED] — Conditional law of the past walk and of M-hat(T_{m_k}) given the future (BG25 Lemma 4.13)
* `bg25:lem4.13#El-r` [PROPOSED] — The event E_{l,r}(k) = {Z-hat(T_{m_k}) = (l,-r)} equals {T_{m_k} = tau_r^R, L-hat(tau_r^R) = l} with three conditions
* `bg25:lem4.13#boltzmann` [PROPOSED] — Conditional law of M-hat(T_{m_k}) is the Boltzmann Omega-weighted map with boundary lengths L-hat(T_{m_k}), -R-hat(T_{m_k}) (Lemma 2.18, Def 2.17)
* `bg25:lem4.13#markov-past-future` [PROPOSED] — Z-hat|[0,tau_r^R] is conditionally independent of Z-hat(.+tau_r^R)|[0,infinity) given Z-hat(tau_r^R)
* `bg25:lem4.13#walk-law` [PROPOSED] — Conditional law of Z-hat|[0,T_{m_k}]: free walk conditioned to first hit R x {R-hat(T)} at (L-hat(T), R-hat(T)) and stay in [0,infinity) x [R-hat(T),infinity)
* `bg25:lem4.14` [PROPOSED] — Conditional independence of the left and right parts of M-hat(T_{m_k}) given F_k (BG25 Lemma 4.14)
* `bg25:lem4.14#apply-lem2.19` [PROPOSED] — Conditional independence of the two sides: Lemma 2.19 in place of [BG25, Lemma 3.15], applied to the Boltzmann map of Lemma 4.13
* `bg25:lem4.14#geodesic-in-submap` [PROPOSED] — The portion of P-hat in M-hat(T_{m_k}) is the leftmost XDP geodesic from the source to the sink of M-hat(T_{m_k}); its length is XDP(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)
* `bg25:lem4.15` [PROPOSED] — The sigma-algebras F_k decrease and have trivial intersection (BG25 Lemma 4.15)
* `bg25:lem4.15#Zprime-determines` [PROPOSED] — T_{m_K} - T_{m_k} and the source of the map built from Z-hat' are determined by Z-hat' = Z-hat(.+T_{m_k})|[0,infinity)
* `bg25:lem4.15#hewitt-savage` [PROPOSED] — Tail triviality of cap_k F_k by Hewitt-Savage
* `bg25:lem4.15#monotone` [PROPOSED] — F_K is contained in F_k for K > k
* `bg25:lem4.15#tail-invariance` [PROPOSED] — Events in the intersection of the F_k are invariant under finite permutations of the segments (Z_j)
* `bg25:lem4.6#Tm-cutvertices` [PROPOSED] — T_m < infinity a.s.; lambda-hat_{T_m}^- is the m-th cut vertex
* `bg25:lem4.6#consistency` [PROPOSED] — For m' >= m >= m_0, P-hat_{m'} visits lambda-hat_{T_m}^- and its initial portion equals P-hat_m
* `bg25:lem4.6#finite-geodesics` [PROPOSED] — For m >= m_0 the leftmost XDP geodesic P-hat_m from x to lambda-hat_{T_m}^- exists and is unique (Def 2.16 for BG25 Def 3.13)
* `bg25:lem4.6#glue` [PROPOSED] — Define P-hat by coinciding with P-hat_m up to the first hit of lambda-hat_{T_m}^-: a leftmost XDP geodesic from x to infinity, unique
* `bg25:lem4.6#path-visits-cut` [PROPOSED] — Every vertex x has an infinite rightmost directed path from x, which visits a cut vertex
* `bg25:lem4.9` [PROPOSED] — Renewal structure of cut-vertex times (BG25 Lemma 4.9), generalized unchanged
* `bg25:lem4.9#Tm-def` [PROPOSED] — Cut-vertex times T_m (BG25 Lemma 4.9)
* `bg25:lem4.9#char` [PROPOSED] — {T_m = n} iff A_n, exactly m earlier "good" running minima, and B_n; first two conditions depend only on Z-hat|[0,n]
* `bg25:lem4.9#regeneration` [PROPOSED] — Conditional law of the future given Z-hat|[0,n] and B_n is P-hat_(0,0) (shifted)
* `bg25:lem5.2` [PROPOSED] — BG25 Lemma 5.2 (adapted): M_{tau_k,inf} =d M_{0,inf}; M-hat_{tau_k,inf} =d quadrant map; every directed path from x_k lies in M-hat_{tau_k,inf}
* `bg25:lem5.2#law-Mtau` [PROPOSED] — Strong Markov at tau_k: M_{tau_k,inf} has the same law as M_{0,inf}
* `bg25:lem5.2#law-hat` [PROPOSED] — M-hat_{tau_k,inf} has the law of the quadrant map (BG25 Prop 5.1 replaced by Prop 4.1; UIQBOT replaced by Def 3.1)
* `bg25:lem5.2#paths-k-ge-1` [PROPOSED] — k >= 1: every directed path in M_{0,inf} from x_k lies in M_{tau_k,inf} (beta^L_{tau_k} is leftmost to x_k with no incoming edges; it disconnects M_{0,inf} minus M_{tau_k,inf} from infinity)
* `bg25:lem5.2#paths-k-le-neg1` [PROPOSED] — k <= -1: every directed path in M_{0,inf} from x_k lies in M_{tau_k,inf} (no edge of M_{0,tau_k-1} touches x_k; P cannot cross beta^R_{tau_k})
* `bg25:lem5.2#reachable-hat` [PROPOSED] — Every directed path from x_k lies in M-hat_{tau_k,inf} (the submap induced by vertices reachable from x_k)
* `bg25:lem5.2#stopping-time` [PROPOSED] — tau_k is a stopping time for Z (BG25 (5.3) replaced by Lemma 4.3)
* `bg25:lem5.3` [PROPOSED] — BG25 Lemma 5.3 (adapted): common cut vertices v_m that every long path from x_l, l in [k,k'], must visit
* `bg25:lem5.3#common-right-boundary` [PROPOSED] — Right boundaries of M-hat_{tau_l,inf}, l in [k,k'], agree up to finitely many edges: an infinite directed path beta^R_{tau_k,tau_k'} lies on all of them
* `bg25:lem5.3#cut-in-all-l` [PROPOSED] — Each v_m is a cut vertex of M-hat_{tau_l,inf}, l in [k,k']: beta_{tau_l} cannot cross beta_{tau_k}
* `bg25:lem5.3#cut-vertices-on-common-path` [PROPOSED] — Infinitely many cut vertices of M-hat_{tau_k,inf} lie on beta^R_{tau_k,tau_k'}: the ordered sequence {v_m}
* `bg25:lem5.3#finite-complement` [PROPOSED] — For each m only finitely many vertices of M-hat_{tau_l,inf} are not disconnected from x_l when v_m is removed
* `bg25:prop4.3` [PROPOSED] — Proof of Prop 3.3: [BG25, Proof of Proposition 4.3] with Lemma 3.8 for BG25 Lemma 4.8 and Lemma 3.12 for BG25 Lemma 4.12
* `bg25:prop4.3#count-identity` [PROPOSED] — #S = min{m : T_m = infinity} where S = {n : A_n and B_n}
* `bg25:prop4.3#expectation-infinite` [PROPOSED] — E[#S] = sum_n P[A_n cap B_n] = infinity by Lemma 3.12
* `bg25:prop4.3#geometric` [PROPOSED] — If P[#S < infinity] > 0 then #S is geometric with positive success probability, so E[#S] < infinity
* `bg25:prop4.7` [PROPOSED] — Proof of Prop 3.7 (leftmost): [BG25, Section 4.3] with the five changes
* `bg25:prop4.7#Ms-def` [PROPOSED] — The finite sets M-hat^L_s, M-hat^R_s of vertices that can reach the s-th boundary vertex by a directed path in M-hat^L (M-hat^R)
* `bg25:prop4.7#P-Ek-to-1` [PROPOSED] — P[E_k(s)] -> 1 as k -> infinity
* `bg25:prop4.7#finite-s-independence` [PROPOSED] — M-hat^L_s and M-hat^R_s are independent for each s
* `bg25:prop4.7#martingale-limit` [PROPOSED] — E[X^L X^R | F_k] -> E[X^L X^R] and E[X^L|F_k] -> E[X^L], E[X^R|F_k] -> E[X^R] a.s. as k -> infinity
* `bg25:prop4.7#on-Ek-determined` [PROPOSED] — On E_k: M-hat^L_s subset M-hat^L(T_{m_k}) and is determined by it; likewise for R
* `bg25:prop4.7#s-to-infinity` [PROPOSED] — Sending s -> infinity: M-hat^L and M-hat^R are independent
* `claim:1.3.right-boundary` [PROPOSED] — Right boundary {lambda_0} union beta_0^R is an infinite directed path in M_{0,infinity}
* `claim:2.13#dual-properties` [PROPOSED] — Duality is compatible with (1.8) and with the assumptions; Prop 2.11 and Lemma 2.13 hold verbatim for Omega*, nu*
* `cor:2.6` [PROPOSED] — KMSW encoding of the Omega-weighted map of fixed size
* `cor:2.6#compare-1.2` [PROPOSED] — Comparison of (2.6) with (1.2): law and normalizing constant
* `cor:2.6#face-count` [PROPOSED] — Steps (-x,y) correspond bijectively to faces of type (y+1,x+1)
* `cor:2.6#image-in-M` [PROPOSED] — The conditioned image lies in M_{n,l,r} and M_{n,l,r} is non-empty
* `def:1.2.facetype` [PROPOSED] — Left/right boundary paths and type (a,b) of a face
* `def:1.2.lrpaths` [PROPOSED] — Leftmost/rightmost directed paths; beta_0^L and beta_0^R
* `def:1.2.lrpaths#cyclic-order` [PROPOSED] — Cyclic order at a vertex: incoming group then outgoing group
* `def:1.4#geometric` [PROPOSED] — Geometric description of M_{0,infinity} inside M_{-infinity,infinity}
* `def:2.1` [PROPOSED] — Planar map with missing edges (Definition 2.1)
* `def:2.11#conventions` [PROPOSED] — Convention: the fixed bi-infinite walk Z and the maps M_{a,b}, lambda_n (L947-956)
* `def:2.11#edge-enumeration` [PROPOSED] — {lambda_n}_{a<=n<=b} enumerates all non-missing edges of M_{a,b}
* `def:2.16#unique-extreme` [PROPOSED] — Existence and uniqueness of the leftmost (rightmost) XDP geodesic source to sink
* `def:2.17#finite-mass` [PROPOSED] — C_{l,r} is finite and positive: C_{l,r} = P[E(r), L(tau_r) = l] <= C_r <= 1
* `def:2.2` [PROPOSED] — Four boundaries of a finite map with missing edges (Definition 2.2)
* `def:2.2#boundary-structure` [PROPOSED] — Boundary structure of KMSW maps
* `def:2.3#case-1a` [PROPOSED] — KMSW step (1)(a): step (1,-1) with non-empty upper-right boundary
* `def:2.3#case-1b` [PROPOSED] — KMSW step (1)(b): step (1,-1) with empty upper-right boundary
* `def:2.3#case-2a` [PROPOSED] — KMSW step (2)(a): step (-x,y) with at least x upper-left edges
* `def:2.3#case-2b` [PROPOSED] — KMSW step (2)(b): step (-x,y) with s < x upper-left edges
* `def:2.3#init` [PROPOSED] — Initial state of the KMSW procedure
* `def:2.9` [PROPOSED] — Infinite KMSW procedure (Definition 2.9)
* `def:2.9#biinfinite-union` [PROPOSED] — Whole-plane map m_{-infinity,infinity} as increasing union of the m_{n,infinity}, n <= 0
* `def:2.9#forward-union` [PROPOSED] — Increasing union m_{n,infinity} (and m_{-infinity,n}) of finite stages; missing edges become non-missing
* `def:2.9#identification` [PROPOSED] — Identification of edges of m_{n,T} with edges of m_{n',T} for n' < n (backward union)
* `def:3.1` [PROPOSED] — Quadrant map (M-hat, lambda-hat_0) (Definition 3.1)
* `def:3.1#L-to-infinity` [PROPOSED] — L-hat tends to infinity almost surely
* `def:3.1#R-dominated` [PROPOSED] — Stochastic domination of R-hat by R: nu-hat_x[b >= t] <= nu[b >= t]
* `def:3.1#boundaries` [PROPOSED] — Left and right boundary of the quadrant map
* `def:3.1#inf-R-minus-infty` [PROPOSED] — Under P-hat_(0,0): inf R-hat = -infinity and infinitely many weak running-minimum times of R-hat
* `def:3.1#lambda0-right-boundary` [PROPOSED] — lambda-hat_0 is the first edge of the right boundary of M-hat
* `def:3.1#left-boundary-infinite` [PROPOSED] — Infinitely many edges stay on the upper-left boundary; they form the left boundary of M-hat
* `def:3.1#lower-left-empty` [PROPOSED] — The lower-left boundary of M-hat_{0,j} is empty for all j
* `def:3.1#no-missing-edges-source-sink` [PROPOSED] — Almost surely M-hat has no missing edges, a unique source lambda-hat_0^-, and no sink
* `def:3.1#right-boundary-infinite` [PROPOSED] — The lower-right boundaries increase to an infinite set, the right boundary of M-hat
* `def:3.1#upper-right-empty` [PROPOSED] — At weak running-minimum times of R-hat the upper-right boundary of M-hat_{0,j} is empty
* `def:3.13#first-bead-is-bead` [PROPOSED] — The first bead D is a bead
* `def:3.2#separating` [PROPOSED] — Equivalent description: v is the source or removing v disconnects M-hat
* `def:3.5#unique-if-exists` [PROPOSED] — If the leftmost XDP geodesic from x exists it is unique; the leftmost and rightmost directed paths from x exist
* `def:3.8#notation` [PROPOSED] — Edges lambda-hat_n and sub-maps M-hat_{a,b} of the quadrant map
* `def:4.1#beta-in-Mn` [PROPOSED] — beta_n is contained in M_{n,inf}: it is also the leftmost directed path in M_{n,inf} from lambda_n^- to infinity
* `def:4.1#flags-and-boundaries` [PROPOSED] — Flags and boundaries of M-hat_{n,inf} and M-hat'_{n,inf}: M-hat has no missing edges; missing edges of M_{n,inf} stay missing in M-hat'; shared boundaries
* `def:4.1#simple-boundary` [PROPOSED] — beta_n^L and beta_n meet only at lambda_n^-: beta_n^L u beta_n is an infinite simple path
* `def:4.4#barred-objects` [PROPOSED] — Reflected objects: (M-bar_{-inf,inf}, lambda-bar_0) = (phi(M_{-inf,inf}), phi(lambda_0)) and the barred counterparts of x_k, beta_k, beta_k^R, M-hat_{k,inf}, tau_k
* `def:4.4#beta-V-identities` [PROPOSED] — beta_{-1}^V = beta_{tau_{-1}}, beta_0^V = beta_0, and beta_1^V := beta_{tau_1} is the leftmost directed path in M_{-inf,inf} from x_1 to infinity
* `def:4.5#maps` [PROPOSED] — M-ring^{L,q}_{x_k,inf}, M-ring^{R,q}_{x_k,inf}: submaps of M_{0,inf} left/right of the q-most XDP geodesic P^q_{x_k}, including P^q_{x_k}
* `def:BusemannAlong` [PROPOSED] — Busemann function of M_{0,infinity} along a vertex sequence
* `def:BusemannExists` [PROPOSED] — The Busemann function exists (Definition 1.5)
* `def:ConeWalk` [PROPOSED] — Cone walks of Theorem 2.5
* `def:CutVertex` [PROPOSED] — Cut vertex of the quadrant map (Definition 3.2)
* `def:HalfPlane` [PROPOSED] — Vertex set of the half-plane map M_{a,infinity} (Definition 2.9)
* `def:IsBead` [PROPOSED] — Bead (Definition 3.13)
* `def:IsBipolar` [PROPOSED] — Directed, acyclic, bipolar orientation (Definition 1.1)
* `def:IsBusemann` [PROPOSED] — Busemann function predicate for U : K -> Z (Definition 1.5(2), (1.11)-(1.12))
* `def:IsLeftmostGeodesic` [PROPOSED] — Leftmost XDP geodesic from the source to the sink (Definition 2.16)
* `def:IsQMostGeodesic` [PROPOSED] — Leftmost/rightmost XDP geodesic in the quadrant map from x to infinity (Definition 3.5)
* `def:IsQuadrantLaw` [PROPOSED] — h-transformed walk law P-hat_z, (3.3)-(3.4)
* `def:IsRightmostGeodesic` [PROPOSED] — Rightmost XDP geodesic from the source to the sink (Definition 2.16)
* `def:KReps` [PROPOSED] — KMSW state represents a map class
* `def:KState.step` [PROPOSED] — One step of the KMSW procedure (Definition 2.3)
* `def:LocalMap` [PROPOSED] — Space of rooted locally finite maps with the Benjamini-Schramm topology
* `def:LocalMap.mirror` [PROPOSED] — Reflection of a rooted locally finite map, ball by ball
* `def:M0inf` [PROPOSED] — The half-plane map (M_{0,infinity}, lambda_0) (Definition 1.4, walk-built)
* `def:Mnlr` [PROPOSED] — The set M_{n,l,r} of bipolar maps (Definition 1.3)
* `def:Step` [PROPOSED] — Step set I of the encoding walk, (1.6) and (2.1)
* `def:Vtx` [PROPOSED] — Vertex set of the whole-plane map M_{-infinity,infinity} (Definition 2.9)
* `def:Weights` [PROPOSED] — Weights Omega with (1.3)-(1.5)
* `def:Weights.IsPlaneLaw` [PROPOSED] — mu is the law of the walk-built rooted whole-plane map (M_{-infinity,infinity}, lambda_0)
* `def:Weights.U` [PROPOSED] — Renewal function U of the ladder heights, (3.2)
* `def:Weights.dual` [PROPOSED] — Dual set of weights Omega*, (2.12)
* `def:Weights.lawMLR` [PROPOSED] — Boltzmann Omega-weighted bipolar-oriented planar map M_{l,r} (Definition 2.17, (2.14))
* `def:Weights.lawMn` [PROPOSED] — Random Omega-weighted map M_n and its law (1.2)
* `def:Weights.lawMnRooted` [PROPOSED] — Law on LocalMap of the Omega-weighted map M_n rooted at a uniformly chosen edge
* `def:Weights.lawN` [PROPOSED] — Law of the one-sided i.i.d. walk
* `def:Weights.lawZ` [PROPOSED] — Law of the bi-infinite i.i.d. walk Z
* `def:Weights.nu` [PROPOSED] — Step distribution nu (1.7)-(1.8)
* `def:XDPKind.dist` [PROPOSED] — Longest and shortest directed path lengths LDP, SDP (Definition 1.2)
* `def:beta0V` [PROPOSED] — Leftmost directed paths beta_0^V, beta_{-1}^V and their vertices y_k, z_k
* `def:betaL` [PROPOSED] — beta_n^L(k): k-th edge, in reverse direction, of the leftmost directed path from -infinity to lambda_n^-
* `def:betaR` [PROPOSED] — beta_n^R(k): k-th edge, following the orientation, of the rightmost directed path from lambda_n^+ to infinity
* `def:betaV` [PROPOSED] — beta_n (4.1): leftmost directed path in M_{-inf,inf} from lambda_n^- to infinity
* `def:conditionedLimitPath` [PROPOSED] — Limit path (A, rho A + sqrt(1 - rho^2) B) of Lemma 3.11
* `def:coneEvent` [PROPOSED] — The cone event E(n,l,r), (2.3)
* `def:diffusiveWalk` [PROPOSED] — Re-scaled walk of Lemma 3.11
* `def:eventR` [PROPOSED] — The event E(r) = {L(n) >= 0 for all n in [0,tau_r]}, (2.15)
* `def:firstBead` [PROPOSED] — First bead D of the quadrant map (L1923-1931)
* `def:hatMap` [PROPOSED] — M-hat_{n,inf}: the submap of M_{n,inf} to the right of beta_n^L u beta_n including beta_n, rooted at lambda_n
* `def:hatMap_prime` [PROPOSED] — M-hat'_{n,inf}: the submap of M_{n,inf} to the left of beta_n^L u beta_n including beta_n (AUTO-13 flags and root)
* `def:ladderH` [PROPOSED] — Strict descending ladder process (H_k, T_k) of L, (3.1)
* `def:leftPart_opt` [PROPOSED] — M^L as a function of the map class (leftmost geodesic, Lemma 2.19)
* `def:qSideMap` [PROPOSED] — Submaps M-hat^L and M-hat^R of the quadrant map to the left/right of the leftmost (rightmost) geodesic (Prop 3.7)
* `def:quadA` [PROPOSED] — Event A_n = {R-hat(n) <= R-hat(j) - 1 for 0 <= j <= n-1}, (3.5)
* `def:quadB` [PROPOSED] — Event B_n = {L-hat(j) >= L-hat(n) for all j >= n}, (3.5)
* `def:rightPart_opt` [PROPOSED] — M^R as a function of the map class (leftmost geodesic, Lemma 2.19)
* `def:runSteps` [PROPOSED] — The KMSW procedure applied to a step sequence (Definition 2.3, m = m_n)
* `def:sliceG` [PROPOSED] — Definition 4.6: q-most XDP geodesic slice G^q_k between P^q_{x_{k-1}}[1,theta_k^-] and P^q_{x_k}[1,theta_k]
* `def:sliceH` [PROPOSED] — Definition 4.11: the q-most XDP geodesic slice H^q_k, k >= 1, between P^q_{y_{k-1}}[1, theta-bar_k^-] and P^q_{y_k}[1, theta-bar_k]
* `def:stage` [PROPOSED] — The stage m_{a,a+k} of the KMSW procedure for a two-sided step sequence (Definition 2.9)
* `def:tauK` [PROPOSED] — tau_k = inf{n >= 0 : lambda_n^- = x_k} (4.2)
* `def:tauR` [PROPOSED] — Hitting time tau_r of -r by the second coordinate R
* `def:thetaX` [PROPOSED] — theta_k, theta_k^- (4.4): smallest numbers with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k)
* `def:xk` [PROPOSED] — Boundary vertices x_k, k in Z, of M_{0,infinity}
* `def:yVtx` [PROPOSED] — Vertices y_k, k >= 0, of beta_0^V
* `def:zVtx` [PROPOSED] — Vertices z_k, k >= 0, of beta_{-1}^V
* `eq:1.9` [PROPOSED] — Mean zero and finite (2+eta)-moment of nu, (1.9)
* `eq:1.9#rho` [PROPOSED] — Correlation rho of (L,R) lies in (-1,0)
* `eq:2.10` [PROPOSED] — Oscillation of the encoding walk, (2.10)
* `eq:2.11` [PROPOSED] — Boundary limits (2.11)
* `eq:2.13` [PROPOSED] — Dual step distribution nu*, (2.13)
* `eq:2.17` [PROPOSED] — Probability of a single walk, (2.17)
* `eq:2.18` [PROPOSED] — Conditional probability of m given E(r), (2.18)
* `eq:2.19` [PROPOSED] — Size identity s(m) = s(m^L) + s(m^R) - h, (2.19)
* `eq:2.20` [PROPOSED] — Face-type identity f_{a,b}(m) = f_{a,b}(m^L) + f_{a,b}(m^R), (2.20)
* `eq:2.21` [PROPOSED] — Conditional law of M given abs(P) = h factors, (2.21)
* `eq:2.4` [PROPOSED] — Conditional probability of a map equals product of step probabilities, (2.4)
* `eq:2.5` [PROPOSED] — Product of step probabilities in terms of face counts, (2.5)
* `eq:2.6` [PROPOSED] — Conditional law in terms of face counts, (2.6)
* `eq:3.1#Tk-finite` [PROPOSED] — The ladder epochs T_k are almost surely finite
* `eq:3.12` [PROPOSED] — P-hat_(0,0)[D = d] = P-hat[E, step (1,-1), L-hat >= L-hat(T) after T] = P-hat[E, step] P-hat_{Z-hat(T)}[L-hat(j) >= L-hat(0), all j >= 0], (3.12)
* `eq:3.13` [PROPOSED] — RHS of (3.12) equals P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)], (3.13)
* `eq:3.14` [PROPOSED] — P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)] = nu(1,-1)^{#E(d) - #F(d)} prod_F nu(1 - r_F, l_F - 1), (3.14)
* `eq:3.2#U-basic` [PROPOSED] — Elementary bounds U(0) = 1 and 1 <= U(x) <= floor(x) + 1; U nondecreasing
* `eq:3.3#existence` [PROPOSED] — Existence of the law on step sequences from the consistent prefix masses
* `eq:3.3#kernel-stochastic` [PROPOSED] — The kernel p-hat of (3.3) is stochastic: U is harmonic for L killed on entering the negative half-line
* `eq:3.3#markov-property` [PROPOSED] — Markov property of Z-hat at deterministic times
* `eq:3.3#uniqueness` [PROPOSED] — Uniqueness of the law with prescribed prefix masses
* `eq:3.3-3.4.wd` [PROPOSED] — The conditioned law P-hat_z exists and is unique, (3.3)-(3.4)
* `eq:3.4` [PROPOSED] — Prefix weighting by U(L(n))/U(x) 1{L >= 0 on [0,n]}, (3.4)
* `eq:3.6` [PROPOSED] — Renewal limit (U(x) - U(x-t))/t -> 1/E_0[H_1] for multiples t of the span of H_1, (3.6)
* `eq:3.7` [PROPOSED] — Linear growth U(x)/x -> 1/E_0[H_1], (3.7)
* `eq:3.9` [PROPOSED] — The case s = 0: P-hat_(x,y)[L-hat(j) >= x forever] = 1/U(x), (3.9)
* `eq:4.10` [PROPOSED] — (4.10): Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for k >= 1 (Property 4)
* `eq:4.11` [PROPOSED] — (4.11): S_1 = {lambda_j : N_k^R <= j <= N_k^L - 1, k >= 1} is contained in E(M-hat_{0,inf})
* `eq:4.12` [PROPOSED] — (4.12): S_2 = {lambda_j : N_k^L <= j <= N_{k+1}^R - 1, k >= 1} is contained in E(M-hat'_{0,inf} minus beta_0)
* `eq:4.13` [PROPOSED] — (4.13): h(x) = 1 + E_{(0,0)}[ sum_{j=1}^{sigma(0)-1} 1{L(j) >= -x} ], x in Z>=0, with sigma(0) = inf{k >= 1 : L(k) >= 0}
* `eq:4.14` [PROPOSED] — (4.14): U(x) = h(x) for x in Z>=0, by the duality lemma (reversing the steps of L)
* `eq:4.2#tau-exists` [PROPOSED] — tau_k exists (is finite) for all k in Z, since every x_k has an outgoing edge in M_{0,inf}
* `eq:4.4#smallest-numbers` [PROPOSED] — The smallest numbers theta_k^-, theta_k >= 0 with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k) exist
* `eq:4.6` [PROPOSED] — (4.6): theta-bar_k^-, theta-bar_k the smallest numbers with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) for all t in Z>=1
* `eq:4.6#smallest-numbers` [PROPOSED] — The smallest numbers theta-bar_k^-, theta-bar_k >= 0 with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) exist
* `eq:4.7` [PROPOSED] — (4.7): the stopping times N_k^L = min{n >= N_k^R + 1 : L(n) <= L(N_k^R) - 1}, N_{k+1}^R = min{n >= N_k^L + 1 : R(n) = R(N_k^L - 1) - 1}, N_1^R = 0
* `eq:4.8` [PROPOSED] — (4.8): Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1) for all k >= 1
* `eq:4.9` [PROPOSED] — (4.9): the concatenated walk Z-hat obtained by concatenating the excursions (Z - Z(0))|[0,N_1^L-1] and (Z(.+N_k^R-1) - Z(N_k^R-1))|[0,N_k^L-N_k^R], k >= 2
* `eq:A.1` [PROPOSED] — One-sided walk S(n) = X(1)+...+X(n), (A.1)
* `eq:A.10` [PROPOSED] — Rosenthal maximal inequality, (A.10)
* `eq:A.10#route-mz-doob` [PROPOSED] — (A.10) (in the weaker form E max <= C i^{(2+eta)/2}) from Marcinkiewicz-Zygmund and Doob
* `eq:A.10#route-ros70` [PROPOSED] — (A.10) from Rosenthal [Ros70]
* `eq:A.11` [PROPOSED] — Maximal tail bound P[max abs(S_1(j)) >= 2[i^alpha]] <= ..., (A.11)
* `eq:A.12` [PROPOSED] — Exponent inequalities, (A.12)
* `eq:A.13` [PROPOSED] — P[max abs(S_1(j)) >= 2[i^alpha]] = o(1/i), (A.13)
* `eq:A.14` [PROPOSED] — P[max abs(S_2(j)) >= 2[i^alpha]] = o(1/i), (A.14)
* `eq:A.15` [PROPOSED] — The shifted conditioned walk Z-bar^{n_k}, (A.15)
* `eq:A.2` [PROPOSED] — Exit time tau_x of the walk from the open cone K, (A.2)
* `eq:A.3` [PROPOSED] — Reachable set D_n(x), (A.3)
* `eq:A.4` [PROPOSED] — (l,1) lies in D_n((1,r)) for all n = m + kd, (A.4)
* `eq:A.5` [PROPOSED] — P[(1,r)+S(n) = (l,1), tau_(1,r) > n] >= c1 exp(-c2 n^alpha), (A.5)
* `eq:A.6` [PROPOSED] — Choice of the constants l, r, m, d (and N), (A.6)
* `eq:A.7` [PROPOSED] — Step count of part 2, (A.7)
* `eq:A.8` [PROPOSED] — Landing point z of part 2, (A.8)
* `eq:A.9` [PROPOSED] — Step count of part 4, (A.9)
* `eq:B.1` [PROPOSED] — Linear transformation T(a,b) = (a/sigma_L, (b/sigma_R - rho a/sigma_L)/sqrt(1 - rho^2)), (B.1)
* `eq:B.10` [PROPOSED] — T'(a,b) = (a, rho a + sqrt(1 - rho^2) b), (B.10)
* `eq:B.2` [PROPOSED] — U(x) = C V(((x+1)/sigma_L, y)), (B.2)
* `eq:B.3` [PROPOSED] — Exit time tau_x := inf{n >= 1 : x + L(n) <= 0}, (B.3)
* `eq:B.4` [PROPOSED] — V((x+1)/sigma_L, y) = -(1/sigma_L) E_0[L(tau_{x+1})], (B.4)
* `eq:B.5` [PROPOSED] — Exit time tau-bar^x := inf{n >= 1 : x + L(n) < 0}, (B.5)
* `eq:B.6` [PROPOSED] — sigma_L V((x+1)/sigma_L, y) = -E_0[L(tau_{x+1})] = -E_0[L(tau-bar^x)], (B.6)
* `eq:B.7` [PROPOSED] — eta_x := inf{k >= 0 : H_k > x}, (B.7)
* `eq:B.8` [PROPOSED] — U(x) = sum_k P_0[H_k <= x] = sum_k P_0[eta_x > k] = E_0[eta_x], (B.8)
* `eq:B.9` [PROPOSED] — Wald: -E_0[L(tau-bar^x)] = E_0[H_{eta_x}] = E_0[eta_x] E_0[H_1], (B.9)
* `ext:backward-martingale` [PROPOSED] — Backward (reverse) martingale convergence theorem
* `ext:bd94-conditioned` [PROPOSED] — Conditioning a random walk to stay non-negative is an h-transform ([BD94, Theorem 1], Section 2)
* `ext:ber93` [PROPOSED] — [Ber93, Theorems 2.3 and 2.4(i)]: replacing jumps below the previous minimum by +1 yields the h-transformed law; description of the h-transform
* `ext:bessel3` [PROPOSED] — 3d Bessel process; BM conditioned to stay positive ([RY99, p. 252])
* `ext:bg25-def3.8` [PROPOSED] — [BG25, Definition 3.8]: Benjamini-Schramm local topology for directed planar maps
* `ext:cc08-lemma4.1` [PROPOSED] — [CC08, Lemma 4.1] (= Lemma 3.10): killed-at-negative h-transform lower-bound identity
* `ext:doob-lp-maximal` [PROPOSED] — Doob L^p maximal inequality
* `ext:dw15` [PROPOSED] — Cone exponent and harmonic function facts of [DW15] used in Appendix B
* `ext:dw20-thm2` [PROPOSED] — Invariance principle for random walks conditioned to stay in a cone ([DW20, Theorem 2])
* `ext:dz10-ldp` [PROPOSED] — [DZ10, Corollary 6.5.10 and Theorem 6.5.12]: LDP for empirical measures of Markov chains
* `ext:fel71-duality` [PROPOSED] — [Fel71, p. 395, Section XII.2]: the duality lemma (reversing the steps of a random walk)
* `ext:fel71-renewal` [PROPOSED] — Blackwell renewal theorem ([Fel71, p. 360, XI.1])
* `ext:fel71-wiener-hopf` [PROPOSED] — E[H_1] < infinity for mean-zero finite-variance walks ([Fel71, p. 612, XVIII.5 Theorem 1])
* `ext:ghs20-lem3.13` [PROPOSED] — [GHS20, Lemma 3.13]: the ball around the root edge is determined by a window of the walk
* `ext:ghs20-prop3.16` [PROPOSED] — [GHS20, Proposition 3.16]: local limit of uniform bipolar-oriented maps
* `ext:hewitt-savage` [PROPOSED] — Hewitt-Savage 0-1 law
* `ext:hoeffding` [PROPOSED] — Hoeffding inequality (bounded independent summands)
* `ext:kmsw19-bijection` [PROPOSED] — KMSW bijection [KMSW19, Theorem 2]
* `ext:kmsw19-cyclic-order` [PROPOSED] — [KMSW19, Section 1.2] cyclic order of edges at a vertex of a finite bipolar map
* `ext:marcinkiewicz-zygmund` [PROPOSED] — Marcinkiewicz-Zygmund inequality
* `ext:reflection-principle` [PROPOSED] — Reflection principle for Brownian motion ([MP10, Theorem 2.35])
* `ext:ros70` [PROPOSED] — [Ros70, p. 279]: Rosenthal (maximal) inequality
* `ext:rw-oscillation` [PROPOSED] — Oscillation of a non-degenerate mean-zero real random walk
* `ext:sto67-llt` [PROPOSED] — [Sto67, Corollary 1]: local limit theorem for lattice random walks
* `ext:strong-markov-walk` [PROPOSED] — Strong Markov property of the i.i.d. walk at stopping times
* `ext:wald` [PROPOSED] — Wald's identity
* `lem:2.13#edge-identification` [PROPOSED] — Edges of the lower-left boundaries of M_{n,j} are identified with those of the upper-left boundaries of M_{-j',n}, and similarly upper-right with lower-right, except lambda_n
* `lem:2.13#exhaustion` [PROPOSED] — M_{-infinity,n} union M_{n,infinity} = M_{-infinity,infinity} and each edge other than lambda_n is in exactly one of the two submaps
* `lem:2.13#left-contradiction` [PROPOSED] — Corner argument: e is the leftmost incoming edge of beta_n^L(k)^-
* `lem:2.13#left-induction` [PROPOSED] — Induction: beta_n^L(k) lies in {lambda_n} union the lower-left boundary of M_{n,j} for all large j
* `lem:2.13#monotone-sequences` [PROPOSED] — The four boundary sequences are increasing and (non-)contain lambda_n
* `lem:2.13#no-crossing` [PROPOSED] — Boundary segments of M_{n,j} do not cross beta_n^L union lambda_n union beta_n^R; M_{n,infinity} lies weakly to the left (M_{-infinity,n} to the right)
* `lem:2.13#right-contradiction` [PROPOSED] — Corner argument: e is the rightmost outgoing edge of beta_n^R(k)^+
* `lem:2.13#right-induction` [PROPOSED] — Induction: beta_n^R(k) lies in {lambda_n} union the upper-right boundary of M_{-j,n} for all large j
* `lem:2.13#simple-path` [PROPOSED] — beta_n^L, lambda_n, beta_n^R form an infinite directed simple path of M_{-infinity,infinity}
* `lem:2.13.boundaries` [PROPOSED] — Lemma 2.13, first part: monotone boundary sequences and (2.11)
* `lem:2.13.submap` [PROPOSED] — Lemma 2.13, second part: M_{n,infinity} and M_{-infinity,n} are the submaps weakly left / right of the path beta_n^L union lambda_n union beta_n^R
* `lem:2.14` [PROPOSED] — Lemma 2.14: the reflection of the infinite Omega-weighted map is the infinite Omega*-weighted map
* `lem:2.14#choose-sequence` [PROPOSED] — Choose l, r, {n_k} and constants from Proposition 2.11 with properties (1) and (2)
* `lem:2.14#finite-reflection` [PROPOSED] — Reflection of finite maps: M_{n,l,r} and M_{n,r,l} correspond, face types (a,b) become (b,a), C_{n,l,r} = C*_{n,r,l}
* `lem:2.14#mirror-continuous` [PROPOSED] — The reflection acts continuously on rooted maps in the BS topology and the laws transport
* `lem:2.14#probability-transfer` [PROPOSED] — P_nu[E(n_k,l,r)] = P_{nu*}[E(n_k,r,l)] for all k
* `lem:2.14#uniqueness-conclusion` [PROPOSED] — Uniqueness of the local limit under Omega* identifies the mirror image of the law
* `lem:2.15#boundary-is-path` [PROPOSED] — The non-missing edges on the boundary of M_{i,infinity} form {lambda_i} union P_x^R
* `lem:2.15#finite-difference` [PROPOSED] — M_{i,infinity} = M_{j,infinity} union M_{i,j-1} for i < j, so the boundary edge sets differ by finitely many edges
* `lem:2.15#merge` [PROPOSED] — Two rightmost paths whose edge sets differ finitely merge
* `lem:2.15#mirror-paths` [PROPOSED] — The reflection maps rightmost directed paths of the Omega*-map to leftmost directed paths of M_{-infinity,infinity}
* `lem:2.15#vertex-representatives` [PROPOSED] — Every vertex x is lambda_i^+ and y is lambda_j^+ for some i, j
* `lem:2.15.left` [PROPOSED] — Lemma 2.15, leftmost case: leftmost directed paths from any two vertices merge
* `lem:2.15.right` [PROPOSED] — Lemma 2.15, rightmost case: rightmost directed paths from any two vertices merge
* `lem:2.18` [PROPOSED] — Lemma 2.18: law of the KMSW image of the walk conditioned on E(r)
* `lem:2.18#bijection-both-ways` [PROPOSED] — Theorem 2.5 in both directions: every m in M_r arises from a walk satisfying E(r), and every such walk gives such an m
* `lem:2.18#length-size` [PROPOSED] — The length of the walk equals s(m) - 1 for the associated map m
* `lem:2.18#tau-finite` [PROPOSED] — tau_r < infinity almost surely and C_r = P[E(r)] lies in (0,1)
* `lem:2.18#walk-set-equality` [PROPOSED] — Walks Z restricted to [0,tau_r-1] satisfying E(r) are exactly the walks satisfying E(n,l,r), n, l >= 1, followed by a (1,-1) step
* `lem:2.19#Phi` [PROPOSED] — The gluing map Phi : M^L_{l,h} x M^R_{h,r} -> M^h_{l,r} and the cutting map Phi^{-1}: a bijection
* `lem:2.19#classes` [PROPOSED] — The map classes M^L_{l,h}, M^R_{h,r}, M^h_{l,r}
* `lem:2.19#cut-pieces-in-classes` [PROPOSED] — Cutting m in M^h_{l,r} along its leftmost XDP geodesic gives m^L in M^L_{l,h} and m^R in M^R_{h,r}
* `lem:2.19#factorization` [PROPOSED] — The conditional law (2.21) is a constant times a function of m^L times a function of m^R, hence M^L and M^R are conditionally independent given abs(P) = h
* `lem:2.19#geodesic-prefix` [PROPOSED] — Prefix property of geodesics: XDP(s,v) = i and XDP(v,t) = h - i for v at position i on a geodesic
* `lem:2.19#glue-in-class` [PROPOSED] — Gluing m^L in M^L_{l,h} and m^R in M^R_{h,r} gives a map in M^h_{l,r} whose leftmost XDP geodesic is the glue line
* `lem:2.19#parts-defined` [PROPOSED] — The leftmost XDP geodesic, M^L, M^R and its length are almost surely defined (isSome)
* `lem:2.19#rightmost-mirror` [PROPOSED] — Reflection exchanges leftmost and rightmost XDP geodesics and Omega with Omega*; the rightmost case follows from the leftmost case for Omega*
* `lem:2.19.leftmost` [PROPOSED] — Lemma 2.19, leftmost case: M^L and M^R are conditionally independent given abs(P)
* `lem:2.19.rightmost` [PROPOSED] — Lemma 2.19, rightmost case: the same result with P the rightmost XDP geodesic
* `lem:2.7` [PROPOSED] — Properties of the KMSW procedure (boundary sizes and monotonicity)
* `lem:2.7#induction-a` [PROPOSED] — Property (3) by induction on a
* `lem:2.7#induction-b` [PROPOSED] — Properties (1), (2), (4) by induction on b
* `lem:2.8` [PROPOSED] — Coincidence of endpoints of active edges
* `lem:2.8#criterion` [PROPOSED] — Endpoint criterion (2.9)
* `lem:2.8#reduction` [PROPOSED] — Reduction to s = 0, t = n by restricting the walk to [s,t]
* `lem:3.10` [PROPOSED] — Lemma 3.10 ([CC08, Lemma 4.1]): P-hat_(x,y)[L-hat >= x - s forever] = U(s)/U(x)
* `lem:3.11` [PROPOSED] — Invariance principle for the conditioned walk Z-hat (Lemma 3.11)
* `lem:3.11#T-normalized` [PROPOSED] — T(Z) has i.i.d. steps of zero mean and identity covariance
* `lem:3.11#U-eq-ladder-Wald` [PROPOSED] — U(x) = -C E_0[L(tau-bar^x)] with C = 1/E_0[H_1]
* `lem:3.11#apply-T-prime` [PROPOSED] — Apply T' to the convergence of T(Z-hat([tn]))/sqrt n to obtain the stated limit
* `lem:3.11#apply-dw20` [PROPOSED] — Application of [DW20, Theorem 2]: T(Z-hat([tn]))/sqrt n -> BM conditioned to stay in the closed half-plane
* `lem:3.11#cone-assumptions` [PROPOSED] — K = {a > 0} satisfies the two assumptions of [DW20, below (2)]
* `lem:3.11#law-identification` [PROPOSED] — The law of (1/sigma_L,0) + T(Z-hat) under P-hat_(0,0) is [DW15]'s P^(V)_(1/sigma_L,0)
* `lem:3.11#limit-description` [PROPOSED] — The limit is (A,B), A a 3d Bessel process and B an independent standard 1d Brownian motion
* `lem:3.11#moment-assumption` [PROPOSED] — The moment assumption of [DW20] holds: finite alpha-moments for some alpha > 2
* `lem:3.11#p-equals-1` [PROPOSED] — The cone exponent of the half-plane is p = 1
* `lem:3.11#start-in-Kplus` [PROPOSED] — (1/sigma_L, 0) belongs to K+
* `lem:3.11#start-shift` [PROPOSED] — The deterministic shift (1/sigma_L, 0) is negligible after n^{-1/2} scaling
* `lem:3.11#tau-eta` [PROPOSED] — tau-bar^x = T_{eta_x} and -L(tau-bar^x) = H_{eta_x}
* `lem:3.12` [PROPOSED] — Divergence of sum_n P-hat_(0,0)[A_n cap B_n] (Lemma 3.12)
* `lem:3.12#route-direct` [PROPOSED] — Lemma 3.12 by the direct route (exact h-transform identities, persistence bound, Doob, truncated 4th moment) (adopted re-route, ERRATA AUTO-10)
* `lem:3.12#route-paper` [PROPOSED] — Lemma 3.12 via [BG25, Lemma 4.12] with Lemmas 3.9-3.11
* `lem:3.14` [PROPOSED] — Law of the first bead of the quadrant map (Lemma 3.14)
* `lem:3.14#D-from-T` [PROPOSED] — The first bead D is the KMSW image of Z-hat|[0,T-1]
* `lem:3.14#D-implies-events` [PROPOSED] — {D = d} implies: (1) KMSW(Z-hat|[0,T-1]) = d; (2) Z-hat(T) - Z-hat(T-1) = (1,-1); (3) L-hat(j) >= L-hat(T) for all j >= T
* `lem:3.14#T-def` [PROPOSED] — T := first positive time with lambda-hat_T^- a cut vertex distinct from earlier initial vertices; T < infinity
* `lem:3.14#T-edge-count` [PROPOSED] — Given the event E, T = #E(d)
* `lem:3.14#events-imply-D` [PROPOSED] — The three events imply {D = d}
* `lem:3.6` [PROPOSED] — Existence and uniqueness of leftmost/rightmost XDP geodesics from every vertex to infinity (Lemma 3.6)
* `lem:3.6#rightmost-case` [PROPOSED] — Rightmost case: the same argument with leftmost replaced by rightmost
* `lem:3.8` [PROPOSED] — Cut vertices iff A_n and B_n (Lemma 3.8)
* `lem:3.8#bwd-case1b` [PROPOSED] — A_n implies Case (1)(b) at step n, lambda_n^- is a sink of M-hat_{0,n-1} distinct from earlier initial vertices
* `lem:3.8#bwd-disconnect` [PROPOSED] — B_n and Case (1)(b) imply lambda_n^- separates M-hat into M-hat_{0,n-1} and M-hat_{n,infinity}
* `lem:3.8#fwd-An` [PROPOSED] — Property 1 implies A_n
* `lem:3.8#fwd-Bn` [PROPOSED] — Property 1 implies B_n
* `lem:3.8#fwd-step` [PROPOSED] — If lambda-hat_n^- is a cut vertex distinct from earlier initial vertices then the step at n is (1,-1)
* `lem:3.8#second` [PROPOSED] — Second statement: step (1,-1) and M-hat_{0,n-1} is the submap between cut vertices lambda-hat_0^- and lambda-hat_n^-
* `lem:3.9` [PROPOSED] — U grows asymptotically linearly: U(x)/x -> c_U in (0,infinity) (Lemma 3.9)
* `lem:3.9#EH1-finite` [PROPOSED] — E_0[H_1] < infinity (Wiener-Hopf)
* `lem:3.9#route-ladder-law` [PROPOSED] — Lemma 3.9 via the exact ladder law and Wald (adopted re-route, ERRATA AUTO-10)
* `lem:3.9#route-paper` [PROPOSED] — Lemma 3.9 via Wiener-Hopf and the renewal theorem (the paper proof)
* `lem:4.10` [PROPOSED] — Lemma 4.10: unique q-most XDP geodesics P^q_{y_k} from y_k, k >= 0, and they coalesce
* `lem:4.10#coalescence-from-y` [PROPOSED] — Lemma 4.10 (second claim): the geodesics P^q_{y_k}, k >= 0, coalesce
* `lem:4.10#unique-from-y` [PROPOSED] — Lemma 4.10 (first claim): a unique q-most XDP geodesic P^q_{y_k} in M_{0,inf} from y_k to infinity, for every k >= 0
* `lem:4.12` [PROPOSED] — Lemma 4.12: the slices G^q_k, k >= 1, are i.i.d.; the slices H^q_k, k >= 1, are i.i.d.; the two families are independent
* `lem:4.12#G-iid` [PROPOSED] — Lemma 4.12, first claim: the maps G^q_k, k >= 1, are i.i.d. (from Lemma 4.7)
* `lem:4.12#H-iid` [PROPOSED] — Lemma 4.12, second claim: the maps H^q_k, k >= 1, are i.i.d. (Lemma 4.7 combined with Argument 4.9)
* `lem:4.12#independence-sides` [PROPOSED] — Lemma 4.12, final claim (ii): independence of {G^q_k} and {H^q_k} from the q-most case of Proposition 3.7
* `lem:4.12#slices-defined` [PROPOSED] — Lemma 4.12, anchor conjunct: almost surely all slices G^q_k, H^q_k, k >= 1, are defined
* `lem:4.12#slices-on-sides` [PROPOSED] — Lemma 4.12, final claim (i): G^q_k, k >= 1 (resp. H^q_k, k >= 1) are submaps of M-hat_{0,inf} weakly right (resp. left) of P^q_{x_0} = P^q_{y_0}
* `lem:4.13` [PROPOSED] — Lemma 4.13: stopping times (4.7); N_k^L, N_{k+1}^R characterised as first times in E(M-hat'_{0,inf}) minus beta_0 and E(M-hat_{0,inf}); (4.8); M-hat_{0,inf} is built from the concatenated walk Z-hat of (4.9)
* `lem:4.13#P1-step` [PROPOSED] — Lemma 4.13, Property 1 (case k): all edges lambda_j, N_k^R <= j <= N_k^L - 1, lie weakly right of beta_0^L u beta_0
* `lem:4.13#P2-step` [PROPOSED] — Lemma 4.13, Property 2 (case k): the upper-left boundary of M_{N_k^R,N_k^L-1} is part of beta_0
* `lem:4.13#P3-no-crossing` [PROPOSED] — Lemma 4.13, Property 3 claim: no boundary segment of M_k = M_{N_k^L-1,N_{k+1}^R-1} crosses beta_0
* `lem:4.13#P3-step` [PROPOSED] — Lemma 4.13, Property 3 (case k): all edges lambda_j, N_k^L <= j <= N_{k+1}^R - 1, lie weakly left of beta_0^L u beta_0 and are not edges of beta_0
* `lem:4.13#P4-step` [PROPOSED] — Lemma 4.13, Property 4 (case k): R(N_{k+1}^R)-R(N_{k+1}^R-1) forced step (1,-1) and lambda^-_{N_{k+1}^R} = lambda^+_{N_k^L-1} on beta_0
* `lem:4.13#built-from-Zhat` [PROPOSED] — Lemma 4.13, last statement: (M-hat_{0,inf}, lambda_0) is built from the concatenated walk Z-hat via the infinite KMSW procedure
* `lem:4.13#finite` [PROPOSED] — The stopping times N_k^L, N_k^R, k >= 1, are almost surely all finite
* `lem:4.13#first-statement` [PROPOSED] — Lemma 4.13, first statement: N_k^L is the smallest n >= N_k^R + 1 with lambda_n in E(M-hat'_{0,inf}) minus beta_0, and N_{k+1}^R is the smallest n >= N_k^L + 1 with lambda_n in E(M-hat_{0,inf})
* `lem:4.13#induction` [PROPOSED] — Lemma 4.13, the four properties 1-4 hold for all k >= 0 (joint induction, base case k = 0 trivial)
* `lem:4.13#partition-of-times` [PROPOSED] — S_1 u S_2 = E(M_{0,inf}) and E(M-hat_{0,inf}) u E(M-hat'_{0,inf} minus beta_0) = E(M_{0,inf}), so (4.11) and (4.12) are equalities
* `lem:4.13#second-statement` [PROPOSED] — Lemma 4.13, second statement: Z(N_{k+1}^R) - Z(N_{k+1}^R - 1) = (1,-1), k >= 1
* `lem:4.2` [PROPOSED] — Lemma 4.2: vertices of M-hat_{n,inf} are reachable from lambda_n^- inside M-hat_{n,inf}; vertices of M-hat' off beta_n are unreachable in M_{-inf,inf}
* `lem:4.2#bg25-equivalence` [PROPOSED] — M-hat_{n,inf} (geometric) equals the BG25 definition: the submap of M_{n,inf} induced by vertices reachable from lambda_n^-
* `lem:4.2#concatenate` [PROPOSED] — Concatenating beta_n from lambda_n^- to y with the part of beta_m^L[1,k] from y to x gives a directed path in M-hat_{n,inf}
* `lem:4.2#edge-level` [PROPOSED] — Edge-level form of Lemma 4.2: E(M-hat_{n,inf}) = {lambda_j, j >= n : lambda_j^- reachable from lambda_n^-}
* `lem:4.2#left-boundary-segment` [PROPOSED] — Left boundary of M_{m,inf} vs M_{n,inf}: beta_m^L[1,k] = beta_m^L minus beta_n^L consists of non-missing edges of M_{n,inf}
* `lem:4.2#meets-beta` [PROPOSED] — The segment beta_m^L[1,k] intersects beta_n at some point y
* `lem:4.2#second-claim` [PROPOSED] — No directed path in M_{-inf,inf} from lambda_n^- to a vertex of M-hat'_{n,inf} not on beta_n (contradiction via the last intersection with beta_n)
* `lem:4.2#vertex-is-tail` [PROPOSED] — Every vertex x != lambda_n^- of M-hat_{n,inf} is the tail lambda_m^- of some edge lambda_m, m > n
* `lem:4.3` [PROPOSED] — Lemma 4.3: tau_{-k} = T_k, tau_k = inf{n >= 0 : R(n) = -k}, lambda_{tau_k} = beta_0^R(k), k >= 0
* `lem:4.3#finite` [PROPOSED] — The times T_k and inf{n : R(n) = -k}, k >= 0, are a.s. finite; R is downward skip-free
* `lem:4.3#left-case-2b` [PROPOSED] — Left induction, new vertex: at time T_{k+1} the construction is in Case (2)(b) of Definition 2.3 and adds x_{-k-1} as lambda_{T_{k+1}}^-
* `lem:4.3#left-induction` [PROPOSED] — Induction for tau_{-k} = T_k (stronger: T_k is the first time x_{-k} is a vertex of M_{0,tau_{-k}})
* `lem:4.3#left-not-yet` [PROPOSED] — Left induction, no new vertex: x_{-k-1} is not a vertex of M_{0,j} for j < T_{k+1}
* `lem:4.3#right-case-1b` [PROPOSED] — Right induction, new edge: at time eta_{k+1} the construction is in Case (1)(b) and adds lambda_{eta_{k+1}} = beta_0^R(k+1) from x_{k+1} to x_{k+2}
* `lem:4.3#right-induction` [PROPOSED] — Induction for tau_k = eta_k and lambda_{tau_k} = beta_0^R(k), k >= 0
* `lem:4.3#right-sink` [PROPOSED] — Right induction, sink: for eta_k <= j < eta_{k+1}, x_{k+1} is the east end of both boundaries of M_{0,j} and is a sink of M_{0,j}
* `lem:4.3#stopping-time` [PROPOSED] — tau_k, k in Z, are stopping times of Z|[0,inf) (T_k, and the hitting times of -k by R)
* `lem:4.4` [PROPOSED] — Lemma 4.4 ([BG25, Lemma 5.4]): unique q-most XDP geodesics P^q_{x_k} from x_k to infinity in M_{0,inf}, and they coalesce
* `lem:4.4#coalescence` [PROPOSED] — Coalescence: there exist theta_k, theta_k' in Z>=0 with P^q_{x_k}(t+theta_k) = P^q_{x_k'}(t+theta_k') for all t >= 1
* `lem:4.4#suffix-property` [PROPOSED] — Suffix property: after the first common vertex the q-most geodesics coincide (a suffix of the q-most geodesic from x is the q-most geodesic from any vertex on it)
* `lem:4.4#unique-in-M0inf` [PROPOSED] — The geodesic of M-hat_{tau_k,inf} is the unique q-most XDP geodesic from x_k in M_{0,inf} (all directed paths from x_k lie in M-hat)
* `lem:4.4#unique-in-hat` [PROPOSED] — Unique q-most XDP geodesic from x_k to infinity in M-hat_{tau_k,inf} (BG25 Lemma 4.6 replaced by the q-most case of Lemma 3.6)
* `lem:4.4#visit-cut-vertices` [PROPOSED] — Both P^q_{x_k} and P^q_{x_k'} visit v_m for every m (Lemma 5.3 applied to w_j = path vertices)
* `lem:4.5` [PROPOSED] — Lemma 4.5 ([BG25, Lemma 5.5]): M-ring^{L,q}_{x_k,inf} and M-ring^{R,q}_{x_k,inf} are independent; M-ring^R_{x_k} =d M-ring^R_{x_0} (k >= 0), M-ring^L_{x_k} =d M-ring^L_{x_0} (k <= 0)
* `lem:4.5#case-k-ge-0` [PROPOSED] — k >= 0: M-ring^R_{x_k} = M-hat^R_{tau_k}; M-ring^L_{x_k} is obtained by gluing M_{0,tau_k-1}, M-hat^L_{tau_k}, M-hat'_{tau_k} along boundaries
* `lem:4.5#case-k-le-0` [PROPOSED] — k <= 0: M-ring^L_{x_k} is the gluing of M-hat'_{tau_k} and M-hat^L_{tau_k}; M-ring^R_{x_k} is obtained from M_{0,tau_k} and M-hat^R_{tau_k}
* `lem:4.5#four-tuple` [PROPOSED] — Four-tuple (M_{0,tau_k}, M-hat^{L,q}_{tau_k,inf}, M-hat^{R,q}_{tau_k,inf}, M-hat'_{tau_k,inf}) is independent; laws of the last three do not depend on k
* `lem:4.5#pair-independence` [PROPOSED] — (M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) are independent with joint law not depending on k
* `lem:4.5#past-future-independence` [PROPOSED] — M_{0,tau_k} and M_{tau_k,inf} are independent (strong Markov at tau_k; BG25 Definition 3.3 replaced by Definition 2.3)
* `lem:4.5#triple-independence` [PROPOSED] — (M_{0,tau_k}, M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) is independent
* `lem:4.7` [PROPOSED] — Lemma 4.7 ([BG25, Lemma 5.6]): the q-most XDP geodesic slices G^q_k are independent; G^q_k, k >= 1 identically distributed; G^q_k, k <= 0 identically distributed
* `lem:4.7#determined-by-sides` [PROPOSED] — {G_j}_{j<=k} is a.s. determined by M-ring^{L,q}_{x_k} and {G_j}_{j>=k+1} by M-ring^{R,q}_{x_k} (q-most geodesics do not cross)
* `lem:4.7#independence` [PROPOSED] — Independence of the whole family {G^q_k}_{k in Z}
* `lem:4.7#slices-defined` [PROPOSED] — Almost surely all slices G^q_k, k in Z, are defined
* `lem:4.7#stationarity` [PROPOSED] — Identical laws: G_k, k >= 1, all have the same law and G_k, k <= 0, all have the same law (G_k is determined by M-ring^L_{x_k} and by M-ring^R_{x_{k-1}} through a k-independent functional)
* `lem:4.8` [PROPOSED] — Lemma 4.8 ([BG25, Lemma 5.7]): X(k) - X(k-1) = theta_k - theta_k^- for all k in Z (4.5)
* `lem:4.8#additivity` [PROPOSED] — XDP(x_k,w_j) = XDP(x_k,w_0) + XDP(w_0,w_j), and the same with x_{k-1}, since the paths are XDP geodesics
* `lem:4.8#common-vertex` [PROPOSED] — Choice of the common vertex w_0 and the common tail {w_j}_{j in N} of P^q_{x_k} and P^q_{x_{k-1}}
* `lem:4.8#difference` [PROPOSED] — XDP(x_k,w_j) - XDP(x_{k-1},w_j) = XDP(x_k,w_0) - XDP(x_{k-1},w_0) = theta_k - theta_k^-
* `lem:A.1` [PROPOSED] — Lemma A.1: constants l, r, m, d and the sub-exponential lower bound
* `lem:A.1#A5-assembly` [PROPOSED] — Combine the five parts: P[(1,r)+S(n) = (l,1), tau > n] >= c1 exp(-c2 n^alpha) for large n = m + kd
* `lem:A.1#bundles` [PROPOSED] — Existence of a1 > b1, b2 > a2 with positive weights; the bundles A and B
* `lem:A.1#cheap-parts` [PROPOSED] — Steps 1, 2, 4, 5 complete with probability at least C1 exp(-C2 [n^alpha])
* `lem:A.1#cone-containment` [PROPOSED] — The prescribed paths never leave Z^2_{>=1}
* `lem:A.1#connector-path` [PROPOSED] — A deterministic path of length O(abs(x)) from z + x to z with probability at least exp(-C abs(x))
* `lem:A.1#distance-to-boundary` [PROPOSED] — The landing point z is at distance at least [n^alpha] m/4 >= 2[n^alpha] from the boundary of Z^2_{>=1}
* `lem:A.1#exit-only-in-3` [PROPOSED] — If steps 1-5 complete, the walk can exit Z^2_{>=1} only during step 3
* `lem:A.1#exit-prob` [PROPOSED] — The probability of exiting Z^2_{>=1} during step 3 is o(n^{-1})
* `lem:A.1#loop-padding` [PROPOSED] — Pad the length mismatch with loops (2) after fixing the residues mod the period
* `lem:A.1#part3-lower` [PROPOSED] — Step 3 (the return to z in n - m - [n^alpha]d steps) has probability at least C n^{-1}
* `lem:A.1#path-A4` [PROPOSED] — A path of exactly n = m + kd steps from (1,r) to (l,1) inside Z^2_{>=1}, for every k >= 0
* `lem:A.1#path-A5` [PROPOSED] — The five-part path of length n = m + kd with [n^alpha] unit loops cheaply and k - [n^alpha] loops at the landing point z
* `lem:A.1#pigeonhole-mass` [PROPOSED] — Some x with abs(x) <= K sqrt(i) has P[S(i) = x] >= c/i
* `lem:A.1#route-pigeonhole` [PROPOSED] — Part 3 lower bound by pigeonhole plus deterministic connector (AUTO-11 re-route)
* `lem:A.1#route-sto67` [PROPOSED] — Part 3 lower bound via [Sto67, Corollary 1] (paper route)
* `lem:A.1#small-n` [PROPOSED] — The finitely many small n are absorbed into c1 using (A.4)
* `lem:A.1#sublattice-period` [PROPOSED] — Lattice and period bookkeeping for the local limit theorem
* `prop:1.8.exists_y` [PROPOSED] — Existence of the Busemann function Y along {y_k}
* `prop:1.8.exists_y#proof` [PROPOSED] — Proof of Prop 1.8, existence of Y: Theorem 1.6 combined with Argument 4.9
* `prop:1.8.exists_z` [PROPOSED] — Existence of the Busemann function Y_{-1} along {z_k}
* `prop:1.8.exists_z#proof` [PROPOSED] — Proof of Prop 1.8, existence of Y_{-1}: Y exists for M-hat_{tau_{-1},inf} and translates back to M_{0,inf} along {z_k}
* `prop:1.8.i` [PROPOSED] — Independent increments of Y
* `prop:1.8.i#proof` [PROPOSED] — Proof of Prop 1.8(i): Theorem 1.7(i) combined with Argument 4.9
* `prop:1.8.ii` [PROPOSED] — Stationary increments of Y
* `prop:1.8.ii#proof` [PROPOSED] — Proof of Prop 1.8(ii): Theorem 1.7(ii) combined with Argument 4.9
* `prop:1.8.iii` [PROPOSED] — Bounds on the increments of Y
* `prop:1.8.iii#proof` [PROPOSED] — Proof of Prop 1.8(iii): Theorem 1.7(iii) combined with Argument 4.9
* `prop:1.8.iv` [PROPOSED] — Non-trivial support of Y(1)
* `prop:1.8.iv#proof` [PROPOSED] — Proof of Prop 1.8(iv): Theorem 1.7(iv) combined with Argument 4.9
* `prop:1.8.law_z` [PROPOSED] — Y_{-1} has the law of Y
* `prop:1.8.law_z#identify` [PROPOSED] — Prop 1.8 last statement: Y_{-1} has the same distribution as Y (same functional of M-hat_{tau_{-1},inf} and M-hat_{0,inf} with left boundaries)
* `prop:1.8.law_z#proof` [PROPOSED] — Proof of Prop 1.8, Y_{-1} =d Y
* `prop:1.8.v` [PROPOSED] — Independence of Y and X restricted to [0,infinity)
* `prop:1.8.v#X-determined` [PROPOSED] — Prop 1.8(v): Lemma 4.8 implies that X|[0,inf) is determined by P^q_{x_k}, k >= 0
* `prop:1.8.v#Y-determined` [PROPOSED] — Prop 1.8(v): Lemma 4.8 with Argument 4.9 implies that Y is determined by P^q_{y_k}, k >= 0
* `prop:1.8.v#apply-prop-3.7` [PROPOSED] — Prop 1.8(v): independence of Y and X|[0,inf) from the q-most case of Proposition 3.7
* `prop:1.8.v#geodesics-in-hat` [PROPOSED] — Prop 1.8(v): the q-most geodesics P^q_{x_k}, P^q_{y_k} (k >= 0) lie in M-hat_{0,inf}, and P^q_{x_0} = P^q_{y_0}
* `prop:1.8.v#proof` [PROPOSED] — Proof of Prop 1.8(v): Y is independent of X|[0,inf) (from Lemma 4.8, Argument 4.9 and Prop 3.7)
* `prop:1.8.v#sides-of-P0` [PROPOSED] — Prop 1.8(v): P^q_{x_k}, k >= 0, lie weakly to the right and P^q_{y_k}, k >= 0, weakly to the left of P^q_{x_0} = P^q_{y_0} in M-hat_{0,inf}
* `prop:1.8.z#hat-tau-minus-1` [PROPOSED] — Prop 1.8 last statement: the existence of Y and Properties (i)-(iv) hold for M-hat_{tau_{-1},inf}, stated for z_k, k >= 0
* `prop:1.8.z#paths-from-z` [PROPOSED] — Prop 1.8 last statement: for every k >= 0 all directed paths in M_{0,inf} starting from z_k lie in M-hat_{tau_{-1},inf} (adapted [BG25, Lemma 5.2])
* `prop:2.11#acyclic` [PROPOSED] — M_{-infinity,infinity} has an acyclic orientation
* `prop:2.11#conditioned-window-law` [PROPOSED] — Conditioning on E(n_k,l,r) (probability at least c1 exp(-c2 n^alpha)) preserves the window law up to o(1); uniform shift gives the expected block empirical measure
* `prop:2.11#exists-identification` [PROPOSED] — The event {(1,r)+S(n) = (l,1), tau_(1,r) > n} equals E(n+1,l,r)
* `prop:2.11#finite-degree` [PROPOSED] — Every vertex of M_{-infinity,infinity} has finite degree
* `prop:2.11#ghs-coordinate-exchange` [PROPOSED] — GHS20 coordinate convention is the swap of the two coordinates of the encoding walk
* `prop:2.11#hoeffding-blocks` [PROPOSED] — Shift-averaged block empirical measures concentrate (Hoeffding) on a truncated alphabet
* `prop:2.11#interior-ball-window` [PROPOSED] — For every r, the window Z restricted to [-N,N] determines the ball B(r) of the infinite map with probability tending to 1
* `prop:2.11#limit-law` [PROPOSED] — The limit law is the cylinder-characterized law of (M_{-infinity,infinity}, lambda_0) and does not depend on l, r, {n_k}
* `prop:2.11#locality` [PROPOSED] — Local convergence of the encoding walks implies local convergence of the encoded maps
* `prop:2.11#locality-finite-window` [PROPOSED] — Locality for the finite maps: the ball is the same in every larger finite window map, so Zbar^{n_k} determines B(r) on {U, n_k-1-U > N}
* `prop:2.11#locally-planar-infinite` [PROPOSED] — M_{-infinity,infinity} is an infinite locally finite planar rooted map
* `prop:2.11#maps-local-limit` [PROPOSED] — The rooted maps (M_{n_k}, uniform edge) converge in law in the Benjamini-Schramm topology to (M_{-infinity,infinity}, lambda_0)
* `prop:2.11#no-sink-no-source` [PROPOSED] — M_{-infinity,infinity} has no sink and no source
* `prop:2.11#rate-function-zero` [PROPOSED] — The good rate function of [DZ10] vanishes only at product measures with all marginals nu
* `prop:2.11#route-direct-locality` [PROPOSED] — Locality of the ball by a deterministic ball-from-window comparison (AUTO-11 re-route)
* `prop:2.11#route-dz10` [PROPOSED] — Walk local limit via [DZ10] LDP (paper route)
* `prop:2.11#route-ghs-locality` [PROPOSED] — Locality of the ball via [GHS20, Lemma 3.13] taken verbatim (paper route)
* `prop:2.11#route-hoeffding` [PROPOSED] — Walk local limit via Hoeffding on a truncated alphabet (AUTO-11 re-route)
* `prop:2.11#shift-rooting` [PROPOSED] — The KMSW image of Zbar^{n_k} is (M_{n_k}, lambda_{U}) with a uniformly chosen root edge
* `prop:2.11#truncation-tail` [PROPOSED] — At most epsilon n steps lie outside the truncated alphabet, with probability at least 1 - exp(-cn)
* `prop:2.11#walk-local-limit` [PROPOSED] — Local limit of the shifted conditioned walks Zbar^{n_k} is the bi-infinite walk Z
* `prop:2.11.exists` [PROPOSED] — Proposition 2.11, first statement: sub-exponential lower bound on P[E(n_k,l,r)]
* `prop:2.11.limit` [PROPOSED] — Proposition 2.11, second statement: Benjamini-Schramm local limit and its identification
* `prop:2.11.limit_properties` [PROPOSED] — Proposition 2.11, third statement: M_{-infinity,infinity} is a.s. an infinite planar map with acyclic orientation, no sink and no source
* `prop:3.3` [PROPOSED] — The quadrant map has infinitely many cut vertices (Proposition 3.3)
* `prop:3.3#reduction` [PROPOSED] — By Lemma 3.8, Prop 3.3 is equivalent to: infinitely many n with A_n cap B_n
* `prop:3.7` [PROPOSED] — Independence of the two sides of the leftmost (rightmost) geodesic of the quadrant map (Proposition 3.7)
* `prop:3.7#rightmost-case` [PROPOSED] — Rightmost case: same argument with leftmost replaced by rightmost
* `prop:3.7#sides-defined` [PROPOSED] — Almost surely M-hat^L and M-hat^R are well-defined rooted maps
* `prop:3.7#tauR-finite` [PROPOSED] — tau_k^R < infinity almost surely for all k
* `prop:4.1` [PROPOSED] — Proposition 4.1: M-hat_{n,inf} and M-hat'_{n,inf} are independent and M-hat_{n,inf} has the law of the quadrant map
* `prop:4.1#IS-1` [PROPOSED] — IS-1 (Lemma 2.14, frozen form): the image of the law of (M_{-inf,inf}, lambda_0) under the reflection is the law for Omega*
* `prop:4.1#IS-2` [PROPOSED] — IS-2 (two-sided splitting): the geometric halves M_{-inf,0}(m), M_{0,inf}(m) are measurable a.e. functions of the rooted class and equal the walk-built halves; hence independent under mu_{Omega*}
* `prop:4.1#IS-3-equivariance` [PROPOSED] — IS-3 (equivariance): under the reflection, phi(lambda-bar_0) = lambda_0, phi(beta-bar_0^L) is the rightmost path from -inf to x_0, phi(beta-bar_0^R) = beta_{tau_1} (leftmost from x_1)
* `prop:4.1#IS-3-factorisation` [PROPOSED] — IS-3 (factorisation): M-hat'_{tau_1,inf} = b(M_0^L) and (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R) for fixed measurable partial maps a, b
* `prop:4.1#IS-3prime-shift` [PROPOSED] — IS-3' (shift): M-hat_{n,inf}, M-hat'_{n,inf} are the same measurable functionals of (Z(n+.)-Z(n))|[0,inf) for every n; tau_1 is an a.s. finite stopping time
* `prop:4.1#bcomb-identity` [PROPOSED] — B-comb route: the B-comb identity sum_S prod h(f_i - f_{i-1}) = U(l_n), hence P[L-hat|[0,n] = p] = nu_L(p) U(l_n) (the first-coordinate law of P-hat_{(0,0)} in the form (3.4))
* `prop:4.1#bcomb-weights` [PROPOSED] — B-comb route: weight bookkeeping: P[L-hat|[0,n] = p] = nu_L(p) times the sum over admissible forced-step sets S of the product of h(f_i - f_{i-1})
* `prop:4.1#ber93-flip-description` [PROPOSED] — [Ber93] route: L-hat equals a nu_L-random walk with every jump below its previous minimum replaced by +1 (the setting of [Ber93, Theorem 2.4(i)] after reversing signs)
* `prop:4.1#ber93-thm23` [PROPOSED] — [Ber93] route: [Ber93, Thm 2.3] after reversing signs: P^up is the h-transform of P_{(0,0)} by h of (4.13)
* `prop:4.1#ber93-thm24` [PROPOSED] — [Ber93] route: [Ber93, Thm 2.4(i)] after reversing signs: the law of L-hat under P equals P^up
* `prop:4.1#halves-independent` [PROPOSED] — (M_{0,inf}, lambda_0) and (M_{-inf,0}, lambda_0) are independent (Markov property of Z), also for the dual weights Omega*
* `prop:4.1#hat-measurable` [PROPOSED] — (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R): the submap of M_0^R minus {lambda_0} weakly left of phi(beta-bar_0^L) u {lambda_0} u beta_0^R, with no missing edges
* `prop:4.1#hat-right-boundary` [PROPOSED] — lambda_{tau_1} = beta_0^R(1); the left boundary of M-hat_{tau_1,inf} is phi(beta-bar_0^R) = beta_{tau_1} and its right boundary is beta_0^R, which is measurable with respect to M_0^R
* `prop:4.1#hatprime-left-boundary` [PROPOSED] — beta^L_{tau_1} is measurable with respect to M_0^L: it does not cross phi(beta-bar_0^L) u {lambda_0}, does not touch beta_{tau_1} in the interior, and lies weakly left of the infinite simple path phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R)
* `prop:4.1#hatprime-measurable` [PROPOSED] — M-hat'_{tau_1,inf} = b(M_0^L): the submap of M_0^L u beta_{tau_1} weakly left of beta^L_{tau_1} u beta_{tau_1}, with flags reassigned
* `prop:4.1#independence-at-tau1` [PROPOSED] — M-hat'_{tau_1,inf} and (M-hat_{tau_1,inf}, lambda_{tau_1}) are independent
* `prop:4.1#independence-from-tau1-to-0` [PROPOSED] — Independence at tau_1 gives independence of (M-hat_{0,inf}, lambda_0) and M-hat'_{0,inf} (Lemma 4.3 and the strong Markov property of Z)
* `prop:4.1#independence-statement` [PROPOSED] — Proof of the first statement of Prop 4.1: (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent for each n
* `prop:4.1#law-R-coordinate` [PROPOSED] — Law statement: conditioned on the first coordinates, the steps of R-hat under P and of the second coordinate under P-hat_{(0,0)} both have the conditional law nu_{R|L} of nu
* `prop:4.1#law-pieces-iid` [PROPOSED] — Law statement: Z-hat is a concatenation of i.i.d.-type pieces: strong Markov at N_k^R, N_k^L a stopping time of L alone, conditional R-steps with law nu_{R|L}, forced step (1,-1)
* `prop:4.1#law-reduction` [PROPOSED] — Law statement, reduction: comparing with Definition 3.1 it suffices that the law of Z-hat under P equals the law P-hat_{(0,0)} of the encoding walk, i.e. that both Markov laws have the same transition function
* `prop:4.1#law-route-bcomb` [PROPOSED] — Law statement, adopted re-route (AUTO-10): the B-comb identity gives the path law nu_L(p) U(l_n) of L-hat, with no use of [Ber93]
* `prop:4.1#law-route-ber93` [PROPOSED] — Law statement, the paper's route: [Ber93, Theorems 2.3, 2.4(i)] after sign reversal plus the duality computation (4.13)-(4.14): the law of L-hat is the first-coordinate law of P-hat_{(0,0)}
* `prop:4.1#law-statement` [PROPOSED] — Proof of the law statement of Prop 4.1: (M-hat_{0,inf}, lambda_0) has the law of the quadrant map (M-hat, lambda-hat_0) (two routes for the first-coordinate law)
* `prop:4.1#proof` [PROPOSED] — Proof of Prop 4.1: independence (via the reflection at tau_1) and identification of the law of the quadrant map (via Lemma 4.13)
* `prop:4.1#reflect-independence` [PROPOSED] — Under the reflection, (M_0^L, lambda_0) and (M_0^R, lambda_0) are independent
* `prop:4.1#stationarity-reduction` [PROPOSED] — Both statements of Prop 4.1 reduce to n = 0 by stationarity of Z
* `rem:2.10#finite-degree` [PROPOSED] — m_{n,infinity} has no vertex of infinite degree and no missing edges beyond the union of the lower-left boundaries
* `rem:2.10#half-plane` [PROPOSED] — m_{n,infinity} and m_{-infinity,n} are half-plane infinite maps with missing boundary edges
* `rem:2.10#lower-boundaries` [PROPOSED] — Lower-left and lower-right boundaries of m_{n,j} increase to infinite sets
* `rem:2.10#upper-boundaries-vanish` [PROPOSED] — Upper boundaries return to {lambda_j} resp. the empty set infinitely often, so no edge stays on them forever
* `rem:2.10#whole-plane` [PROPOSED] — m_{-infinity,infinity} is a whole-plane map with no missing edges, obtained by gluing m_{0,infinity} and m_{-infinity,0}
* `thm:1.6` [PROPOSED] — Existence of the Busemann function X along {x_k}
* `thm:1.6#all-K` [PROPOSED] — Passing K -> infinity: the functions on [-K,K] are consistent by uniqueness, giving X : Z -> Z
* `thm:1.6#choose-z` [PROPOSED] — Choice of the vertex z = z(K) among the v_m (Lemma 5.3 with -K, K in place of k, k')
* `thm:1.6#define-X` [PROPOSED] — Definition (5.4): X(k) := XDP(x_k,z) - XDP(x_0,z), k in [-K,K]
* `thm:1.6#finite-distances` [PROPOSED] — XDP_{M_{0,inf}}(x_k, z) and XDP(z, w) are finite: z is reachable from x_k
* `thm:1.6#proof` [PROPOSED] — Proof of Theorem 1.6: verbatim as [BG25, Thm 1.4 in Section 5.2] with changes (1)-(4)
* `thm:1.6#property` [PROPOSED] — X from (5.4) satisfies the Busemann property (1.12) for all k, k' in [-K,K]
* `thm:1.6#uniqueness` [PROPOSED] — At most one function with X(0) = 0 satisfying (1.12) for k, k' in [-K,K]
* `thm:1.7#increment-function-of-slice` [PROPOSED] — The increment X(k) - X(k-1) is a (measurable) function of the geodesic slice G^q_k
* `thm:1.7.i` [PROPOSED] — Independent increments of X
* `thm:1.7.i#proof` [PROPOSED] — Proof of Thm 1.7(i): independent increments (from Lemma 4.8 and Lemma 4.7, q = L)
* `thm:1.7.ii` [PROPOSED] — Stationary increments of X
* `thm:1.7.ii#proof` [PROPOSED] — Proof of Thm 1.7(ii): stationary increments (identical laws within k >= 1 and within k <= 0)
* `thm:1.7.iii` [PROPOSED] — Bounds on the increments of X for k >= 1
* `thm:1.7.iii#edge` [PROPOSED] — For k >= 1 the directed edge (x_{k-1},x_k) belongs to M_{0,inf} (x_0 -> x_1 is lambda_0, x_{k-1} -> x_k is beta_0^R(k-1))
* `thm:1.7.iii#proof` [PROPOSED] — Proof of Thm 1.7(iii): bounds on the increments for k >= 1 via (5.7) and the edge (x_{k-1},x_k)
* `thm:1.7.iv` [PROPOSED] — Non-trivial support of X(1)
* `thm:1.7.iv#X1-bead-values` [PROPOSED] — On {D = d_i}: all directed paths from x_0 contain exactly one boundary of d_i and long paths from x_1 follow the right boundary of d_i for b_i - 1 steps; X(1) = b_1-1-a_1 < -1 (LDP, i = 1), X(1) = b_2-1-a_2 > -1 (SDP, i = 2)
* `thm:1.7.iv#X1-single-edge` [PROPOSED] — On {D = {lambda_0}}: every directed path from x_0 has first step to x_1, so X(1) = -1
* `thm:1.7.iv#bead-positive` [PROPOSED] — Positive probability that the first bead D of the quadrant map equals the single edge lambda_0, d_1, or d_2
* `thm:1.7.iv#proof` [PROPOSED] — Proof of Thm 1.7(iv): X(1) takes the value -1 and a value different from -1 with positive probability
* `thm:1.7.iv#weights-witness` [PROPOSED] — Witnesses a_1 > b_1 >= 1 and b_2 > a_2 >= 1 with omega_{a_1,b_1}, omega_{a_2,b_2} > 0, hence nu(1-b_i,a_i-1) > 0
* `thm:2.5` [PROPOSED] — KMSW bijection
* `thm:2.5#coord-formulas` [PROPOSED] — Coordinates of the walk equal boundary counts
* `thm:2.5#dictionary` [PROPOSED] — Dictionary between Definition 2.3 and the KMSW19 sewing construction (carrier change)
* `thm:2.5#forward` [PROPOSED] — Forward part: the image of a cone walk is a map of M_{n,l,r}
* `thm:2.5#forward-first` [PROPOSED] — First-coordinate half of the forward direction: start vertex stays at the pole
* `thm:2.5#forward-second` [PROPOSED] — Second-coordinate half of the forward direction: active vertex at the pole
* `thm:2.5#injective` [PROPOSED] — Injectivity of the restricted KMSW map on cone walks
* `thm:2.5#marked-inj` [PROPOSED] — Injectivity of the sewing map on arbitrary move sequences
* `thm:2.5#marked-surj` [PROPOSED] — Surjectivity of the sewing map onto marked bipolar maps
* `thm:2.5#reversal-symmetry` [PROPOSED] — Time reversal with face-parameter swap rotates the structure by 180 degrees
* `thm:2.5#route-cite` [PROPOSED] — Route: Theorem 2.5 as cited from [KMSW19, Theorem 2]
* `thm:2.5#route-kmsw` [PROPOSED] — Route: Theorem 2.5 via the KMSW19 Section 2 proof
* `thm:2.5#surjective` [PROPOSED] — Surjectivity of the restricted KMSW map onto M_{n,l,r}

### Dependency leaves in root closure

* `asm:weights` [PROPOSED] — Standing assumptions (1.3)-(1.5) on the weights
* `def:2.1` [PROPOSED] — Planar map with missing edges (Definition 2.1)
* `def:IsBipolar` [PROPOSED] — Directed, acyclic, bipolar orientation (Definition 1.1)
* `def:Step` [PROPOSED] — Step set I of the encoding walk, (1.6) and (2.1)
* `def:Weights` [PROPOSED] — Weights Omega with (1.3)-(1.5)
* `def:XDPKind.dist` [PROPOSED] — Longest and shortest directed path lengths LDP, SDP (Definition 1.2)
* `eq:B.3` [PROPOSED] — Exit time tau_x := inf{n >= 1 : x + L(n) <= 0}, (B.3)
* `eq:B.5` [PROPOSED] — Exit time tau-bar^x := inf{n >= 1 : x + L(n) < 0}, (B.5)
* `ext:backward-martingale` [PROPOSED] — Backward (reverse) martingale convergence theorem
* `ext:bd94-conditioned` [PROPOSED] — Conditioning a random walk to stay non-negative is an h-transform ([BD94, Theorem 1], Section 2)
* `ext:ber93` [PROPOSED] — [Ber93, Theorems 2.3 and 2.4(i)]: replacing jumps below the previous minimum by +1 yields the h-transformed law; description of the h-transform
* `ext:bessel3` [PROPOSED] — 3d Bessel process; BM conditioned to stay positive ([RY99, p. 252])
* `ext:bg25-def3.8` [PROPOSED] — [BG25, Definition 3.8]: Benjamini-Schramm local topology for directed planar maps
* `ext:cc08-lemma4.1` [PROPOSED] — [CC08, Lemma 4.1] (= Lemma 3.10): killed-at-negative h-transform lower-bound identity
* `ext:doob-lp-maximal` [PROPOSED] — Doob L^p maximal inequality
* `ext:dw15` [PROPOSED] — Cone exponent and harmonic function facts of [DW15] used in Appendix B
* `ext:dw20-thm2` [PROPOSED] — Invariance principle for random walks conditioned to stay in a cone ([DW20, Theorem 2])
* `ext:dz10-ldp` [PROPOSED] — [DZ10, Corollary 6.5.10 and Theorem 6.5.12]: LDP for empirical measures of Markov chains
* `ext:fel71-duality` [PROPOSED] — [Fel71, p. 395, Section XII.2]: the duality lemma (reversing the steps of a random walk)
* `ext:fel71-renewal` [PROPOSED] — Blackwell renewal theorem ([Fel71, p. 360, XI.1])
* `ext:fel71-wiener-hopf` [PROPOSED] — E[H_1] < infinity for mean-zero finite-variance walks ([Fel71, p. 612, XVIII.5 Theorem 1])
* `ext:ghs20-lem3.13` [PROPOSED] — [GHS20, Lemma 3.13]: the ball around the root edge is determined by a window of the walk
* `ext:ghs20-prop3.16` [PROPOSED] — [GHS20, Proposition 3.16]: local limit of uniform bipolar-oriented maps
* `ext:hewitt-savage` [PROPOSED] — Hewitt-Savage 0-1 law
* `ext:hoeffding` [PROPOSED] — Hoeffding inequality (bounded independent summands)
* `ext:kmsw19-bijection` [PROPOSED] — KMSW bijection [KMSW19, Theorem 2]
* `ext:kmsw19-cyclic-order` [PROPOSED] — [KMSW19, Section 1.2] cyclic order of edges at a vertex of a finite bipolar map
* `ext:marcinkiewicz-zygmund` [PROPOSED] — Marcinkiewicz-Zygmund inequality
* `ext:reflection-principle` [PROPOSED] — Reflection principle for Brownian motion ([MP10, Theorem 2.35])
* `ext:ros70` [PROPOSED] — [Ros70, p. 279]: Rosenthal (maximal) inequality
* `ext:rw-oscillation` [PROPOSED] — Oscillation of a non-degenerate mean-zero real random walk
* `ext:sto67-llt` [PROPOSED] — [Sto67, Corollary 1]: local limit theorem for lattice random walks
* `ext:strong-markov-walk` [PROPOSED] — Strong Markov property of the i.i.d. walk at stopping times
* `ext:wald` [PROPOSED] — Wald's identity

### Assumption boundary leaves

* `asm:weights` [PROPOSED] — Standing assumptions (1.3)-(1.5) on the weights

### External boundary leaves

* `ext:backward-martingale` [PROPOSED] — Backward (reverse) martingale convergence theorem
* `ext:bd94-conditioned` [PROPOSED] — Conditioning a random walk to stay non-negative is an h-transform ([BD94, Theorem 1], Section 2)
* `ext:ber93` [PROPOSED] — [Ber93, Theorems 2.3 and 2.4(i)]: replacing jumps below the previous minimum by +1 yields the h-transformed law; description of the h-transform
* `ext:bessel3` [PROPOSED] — 3d Bessel process; BM conditioned to stay positive ([RY99, p. 252])
* `ext:bg25-def3.8` [PROPOSED] — [BG25, Definition 3.8]: Benjamini-Schramm local topology for directed planar maps
* `ext:cc08-lemma4.1` [PROPOSED] — [CC08, Lemma 4.1] (= Lemma 3.10): killed-at-negative h-transform lower-bound identity
* `ext:doob-lp-maximal` [PROPOSED] — Doob L^p maximal inequality
* `ext:dw15` [PROPOSED] — Cone exponent and harmonic function facts of [DW15] used in Appendix B
* `ext:dw20-thm2` [PROPOSED] — Invariance principle for random walks conditioned to stay in a cone ([DW20, Theorem 2])
* `ext:dz10-ldp` [PROPOSED] — [DZ10, Corollary 6.5.10 and Theorem 6.5.12]: LDP for empirical measures of Markov chains
* `ext:fel71-duality` [PROPOSED] — [Fel71, p. 395, Section XII.2]: the duality lemma (reversing the steps of a random walk)
* `ext:fel71-renewal` [PROPOSED] — Blackwell renewal theorem ([Fel71, p. 360, XI.1])
* `ext:fel71-wiener-hopf` [PROPOSED] — E[H_1] < infinity for mean-zero finite-variance walks ([Fel71, p. 612, XVIII.5 Theorem 1])
* `ext:ghs20-lem3.13` [PROPOSED] — [GHS20, Lemma 3.13]: the ball around the root edge is determined by a window of the walk
* `ext:ghs20-prop3.16` [PROPOSED] — [GHS20, Proposition 3.16]: local limit of uniform bipolar-oriented maps
* `ext:hewitt-savage` [PROPOSED] — Hewitt-Savage 0-1 law
* `ext:hoeffding` [PROPOSED] — Hoeffding inequality (bounded independent summands)
* `ext:kmsw19-bijection` [PROPOSED] — KMSW bijection [KMSW19, Theorem 2]
* `ext:kmsw19-cyclic-order` [PROPOSED] — [KMSW19, Section 1.2] cyclic order of edges at a vertex of a finite bipolar map
* `ext:marcinkiewicz-zygmund` [PROPOSED] — Marcinkiewicz-Zygmund inequality
* `ext:reflection-principle` [PROPOSED] — Reflection principle for Brownian motion ([MP10, Theorem 2.35])
* `ext:ros70` [PROPOSED] — [Ros70, p. 279]: Rosenthal (maximal) inequality
* `ext:rw-oscillation` [PROPOSED] — Oscillation of a non-degenerate mean-zero real random walk
* `ext:sto67-llt` [PROPOSED] — [Sto67, Corollary 1]: local limit theorem for lattice random walks
* `ext:strong-markov-walk` [PROPOSED] — Strong Markov property of the i.i.d. walk at stopping times
* `ext:wald` [PROPOSED] — Wald's identity

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `arg:4.9#IS-4` [PROPOSED] — IS-4 (quadrant reflection symmetry): the quadrant law is invariant under dagger (mirror and re-rooting at the other boundary), up to Omega <-> Omega*
* `arg:4.9#IS-5` [PROPOSED] — IS-5 (transport): an almost sure property of the Omega*-quadrant class transports to the corresponding property of the left boundary y_k of M-hat_{0,inf}
* `arg:4.9#dual-weights-version` [PROPOSED] — Argument 4.9: Omega* satisfies (1.3)-(1.5), so the properties hold for the reflected quadrant class M-hat-bar_{tau-bar_1,inf}
* `arg:4.9#paths-from-x-in-hat` [PROPOSED] — Argument 4.9, first sentence: for k >= 0 every directed path in M_{0,inf} starting from x_k lies in M-hat_{0,inf}
* `arg:4.9#properties-of-hat` [PROPOSED] — Argument 4.9: for k >= 0, Theorems 1.6, 1.7 and the results of Section 4.3 are properties of M-hat_{0,inf}
* `arg:4.9#reflect-dictionary` [PROPOSED] — Argument 4.9: dictionary between right-boundary data of M-hat-bar_{tau-bar_1,inf} and left-boundary data of M-hat_{tau_1,inf}, with q-bar <-> q
* `arg:4.9#reflection-identity` [PROPOSED] — Argument 4.9: phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} (as unrooted maps with boundaries)
* `arg:4.9#strong-markov-back` [PROPOSED] — Argument 4.9: the reflected properties hold for M-hat_{0,inf}, stated for y_k, k >= 0 (strong Markov at tau_1 again)
* `arg:4.9#strong-markov-forward` [PROPOSED] — Argument 4.9: (M-hat_{tau_1,inf}, lambda_{tau_1}) has the law of (M-hat_{0,inf}, lambda_0), so the properties also hold for M-hat_{tau_1,inf}
* `bg25:lem4.12#EN-prob` [PROPOSED] — There is a universal p in (0,1) with P-hat_(0,0)[E_N] >= p for N >= 100
* `bg25:lem4.14#geodesic-in-submap` [PROPOSED] — The portion of P-hat in M-hat(T_{m_k}) is the leftmost XDP geodesic from the source to the sink of M-hat(T_{m_k}); its length is XDP(lambda-hat_0^-, lambda-hat_{T_{m_k}}^-)
* `bg25:lem4.6#finite-geodesics` [PROPOSED] — For m >= m_0 the leftmost XDP geodesic P-hat_m from x to lambda-hat_{T_m}^- exists and is unique (Def 2.16 for BG25 Def 3.13)
* `bg25:lem4.6#glue` [PROPOSED] — Define P-hat by coinciding with P-hat_m up to the first hit of lambda-hat_{T_m}^-: a leftmost XDP geodesic from x to infinity, unique
* `bg25:lem4.6#path-visits-cut` [PROPOSED] — Every vertex x has an infinite rightmost directed path from x, which visits a cut vertex
* `bg25:lem4.9#regeneration` [PROPOSED] — Conditional law of the future given Z-hat|[0,n] and B_n is P-hat_(0,0) (shifted)
* `bg25:lem5.2#law-Mtau` [PROPOSED] — Strong Markov at tau_k: M_{tau_k,inf} has the same law as M_{0,inf}
* `bg25:lem5.2#reachable-hat` [PROPOSED] — Every directed path from x_k lies in M-hat_{tau_k,inf} (the submap induced by vertices reachable from x_k)
* `bg25:lem5.3#finite-complement` [PROPOSED] — For each m only finitely many vertices of M-hat_{tau_l,inf} are not disconnected from x_l when v_m is removed
* `bg25:prop4.7#s-to-infinity` [PROPOSED] — Sending s -> infinity: M-hat^L and M-hat^R are independent
* `claim:1.3.right-boundary` [PROPOSED] — Right boundary {lambda_0} union beta_0^R is an infinite directed path in M_{0,infinity}
* `cor:2.6#face-count` [PROPOSED] — Steps (-x,y) correspond bijectively to faces of type (y+1,x+1)
* `def:1.2.lrpaths#cyclic-order` [PROPOSED] — Cyclic order at a vertex: incoming group then outgoing group
* `def:2.16#unique-extreme` [PROPOSED] — Existence and uniqueness of the leftmost (rightmost) XDP geodesic source to sink
* `def:2.2#boundary-structure` [PROPOSED] — Boundary structure of KMSW maps
* `def:2.3#case-2a` [PROPOSED] — KMSW step (2)(a): step (-x,y) with at least x upper-left edges
* `def:2.3#case-2b` [PROPOSED] — KMSW step (2)(b): step (-x,y) with s < x upper-left edges
* `def:2.9#forward-union` [PROPOSED] — Increasing union m_{n,infinity} (and m_{-infinity,n}) of finite stages; missing edges become non-missing
* `def:2.9#identification` [PROPOSED] — Identification of edges of m_{n,T} with edges of m_{n',T} for n' < n (backward union)
* `def:3.1#L-to-infinity` [PROPOSED] — L-hat tends to infinity almost surely
* `def:3.1#R-dominated` [PROPOSED] — Stochastic domination of R-hat by R: nu-hat_x[b >= t] <= nu[b >= t]
* `def:3.1#boundaries` [PROPOSED] — Left and right boundary of the quadrant map
* `def:3.1#inf-R-minus-infty` [PROPOSED] — Under P-hat_(0,0): inf R-hat = -infinity and infinitely many weak running-minimum times of R-hat
* `def:3.1#left-boundary-infinite` [PROPOSED] — Infinitely many edges stay on the upper-left boundary; they form the left boundary of M-hat
* `def:3.1#no-missing-edges-source-sink` [PROPOSED] — Almost surely M-hat has no missing edges, a unique source lambda-hat_0^-, and no sink
* `def:3.2#separating` [PROPOSED] — Equivalent description: v is the source or removing v disconnects M-hat
* `def:3.5#unique-if-exists` [PROPOSED] — If the leftmost XDP geodesic from x exists it is unique; the leftmost and rightmost directed paths from x exist
* `def:4.1#flags-and-boundaries` [PROPOSED] — Flags and boundaries of M-hat_{n,inf} and M-hat'_{n,inf}: M-hat has no missing edges; missing edges of M_{n,inf} stay missing in M-hat'; shared boundaries
* `def:4.4#beta-V-identities` [PROPOSED] — beta_{-1}^V = beta_{tau_{-1}}, beta_0^V = beta_0, and beta_1^V := beta_{tau_1} is the leftmost directed path in M_{-inf,inf} from x_1 to infinity
* `eq:2.10` [PROPOSED] — Oscillation of the encoding walk, (2.10)
* `eq:3.13` [PROPOSED] — RHS of (3.12) equals P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)], (3.13)
* `eq:3.14` [PROPOSED] — P_(0,0)[E, Z(T) - Z(T-1) = (1,-1)] = nu(1,-1)^{#E(d) - #F(d)} prod_F nu(1 - r_F, l_F - 1), (3.14)
* `eq:3.3#existence` [PROPOSED] — Existence of the law on step sequences from the consistent prefix masses
* `eq:3.3#kernel-stochastic` [PROPOSED] — The kernel p-hat of (3.3) is stochastic: U is harmonic for L killed on entering the negative half-line
* `eq:3.3#markov-property` [PROPOSED] — Markov property of Z-hat at deterministic times
* `eq:3.3#uniqueness` [PROPOSED] — Uniqueness of the law with prescribed prefix masses
* `eq:4.4#smallest-numbers` [PROPOSED] — The smallest numbers theta_k^-, theta_k >= 0 with P^q_{x_{k-1}}(t+theta_k^-) = P^q_{x_k}(t+theta_k) exist
* `eq:4.6#smallest-numbers` [PROPOSED] — The smallest numbers theta-bar_k^-, theta-bar_k >= 0 with P^q_{y_{k-1}}(t + theta-bar_k^-) = P^q_{y_k}(t + theta-bar_k) exist
* `lem:2.13#left-contradiction` [PROPOSED] — Corner argument: e is the leftmost incoming edge of beta_n^L(k)^-
* `lem:2.13#right-contradiction` [PROPOSED] — Corner argument: e is the rightmost outgoing edge of beta_n^R(k)^+
* `lem:2.18#tau-finite` [PROPOSED] — tau_r < infinity almost surely and C_r = P[E(r)] lies in (0,1)
* `lem:2.19#cut-pieces-in-classes` [PROPOSED] — Cutting m in M^h_{l,r} along its leftmost XDP geodesic gives m^L in M^L_{l,h} and m^R in M^R_{h,r}
* `lem:2.19#geodesic-prefix` [PROPOSED] — Prefix property of geodesics: XDP(s,v) = i and XDP(v,t) = h - i for v at position i on a geodesic
* `lem:2.19#glue-in-class` [PROPOSED] — Gluing m^L in M^L_{l,h} and m^R in M^R_{h,r} gives a map in M^h_{l,r} whose leftmost XDP geodesic is the glue line
* `lem:2.7#induction-a` [PROPOSED] — Property (3) by induction on a
* `lem:2.7#induction-b` [PROPOSED] — Properties (1), (2), (4) by induction on b
* `lem:2.8#reduction` [PROPOSED] — Reduction to s = 0, t = n by restricting the walk to [s,t]
* `lem:3.11#start-shift` [PROPOSED] — The deterministic shift (1/sigma_L, 0) is negligible after n^{-1/2} scaling
* `lem:3.14#D-from-T` [PROPOSED] — The first bead D is the KMSW image of Z-hat|[0,T-1]
* `lem:3.14#events-imply-D` [PROPOSED] — The three events imply {D = d}
* `lem:4.12#H-iid` [PROPOSED] — Lemma 4.12, second claim: the maps H^q_k, k >= 1, are i.i.d. (Lemma 4.7 combined with Argument 4.9)
* `lem:4.12#independence-sides` [PROPOSED] — Lemma 4.12, final claim (ii): independence of {G^q_k} and {H^q_k} from the q-most case of Proposition 3.7
* `lem:4.12#slices-on-sides` [PROPOSED] — Lemma 4.12, final claim (i): G^q_k, k >= 1 (resp. H^q_k, k >= 1) are submaps of M-hat_{0,inf} weakly right (resp. left) of P^q_{x_0} = P^q_{y_0}
* `lem:4.13#P2-step` [PROPOSED] — Lemma 4.13, Property 2 (case k): the upper-left boundary of M_{N_k^R,N_k^L-1} is part of beta_0
* `lem:4.13#built-from-Zhat` [PROPOSED] — Lemma 4.13, last statement: (M-hat_{0,inf}, lambda_0) is built from the concatenated walk Z-hat via the infinite KMSW procedure
* `lem:4.13#partition-of-times` [PROPOSED] — S_1 u S_2 = E(M_{0,inf}) and E(M-hat_{0,inf}) u E(M-hat'_{0,inf} minus beta_0) = E(M_{0,inf}), so (4.11) and (4.12) are equalities
* `lem:4.2#bg25-equivalence` [PROPOSED] — M-hat_{n,inf} (geometric) equals the BG25 definition: the submap of M_{n,inf} induced by vertices reachable from lambda_n^-
* `lem:4.2#edge-level` [PROPOSED] — Edge-level form of Lemma 4.2: E(M-hat_{n,inf}) = {lambda_j, j >= n : lambda_j^- reachable from lambda_n^-}
* `lem:4.2#vertex-is-tail` [PROPOSED] — Every vertex x != lambda_n^- of M-hat_{n,inf} is the tail lambda_m^- of some edge lambda_m, m > n
* `lem:4.3#left-case-2b` [PROPOSED] — Left induction, new vertex: at time T_{k+1} the construction is in Case (2)(b) of Definition 2.3 and adds x_{-k-1} as lambda_{T_{k+1}}^-
* `lem:4.4#suffix-property` [PROPOSED] — Suffix property: after the first common vertex the q-most geodesics coincide (a suffix of the q-most geodesic from x is the q-most geodesic from any vertex on it)
* `lem:4.4#unique-in-M0inf` [PROPOSED] — The geodesic of M-hat_{tau_k,inf} is the unique q-most XDP geodesic from x_k in M_{0,inf} (all directed paths from x_k lie in M-hat)
* `lem:4.5#case-k-ge-0` [PROPOSED] — k >= 0: M-ring^R_{x_k} = M-hat^R_{tau_k}; M-ring^L_{x_k} is obtained by gluing M_{0,tau_k-1}, M-hat^L_{tau_k}, M-hat'_{tau_k} along boundaries
* `lem:4.5#case-k-le-0` [PROPOSED] — k <= 0: M-ring^L_{x_k} is the gluing of M-hat'_{tau_k} and M-hat^L_{tau_k}; M-ring^R_{x_k} is obtained from M_{0,tau_k} and M-hat^R_{tau_k}
* `lem:4.5#pair-independence` [PROPOSED] — (M-hat_{tau_k,inf}, M-hat'_{tau_k,inf}) are independent with joint law not depending on k
* `lem:4.7#determined-by-sides` [PROPOSED] — {G_j}_{j<=k} is a.s. determined by M-ring^{L,q}_{x_k} and {G_j}_{j>=k+1} by M-ring^{R,q}_{x_k} (q-most geodesics do not cross)
* `lem:4.7#slices-defined` [PROPOSED] — Almost surely all slices G^q_k, k in Z, are defined
* `lem:4.7#stationarity` [PROPOSED] — Identical laws: G_k, k >= 1, all have the same law and G_k, k <= 0, all have the same law (G_k is determined by M-ring^L_{x_k} and by M-ring^R_{x_{k-1}} through a k-independent functional)
* `lem:A.1#sublattice-period` [PROPOSED] — Lattice and period bookkeeping for the local limit theorem
* `prop:1.8.law_z#identify` [PROPOSED] — Prop 1.8 last statement: Y_{-1} has the same distribution as Y (same functional of M-hat_{tau_{-1},inf} and M-hat_{0,inf} with left boundaries)
* `prop:1.8.v#Y-determined` [PROPOSED] — Prop 1.8(v): Lemma 4.8 with Argument 4.9 implies that Y is determined by P^q_{y_k}, k >= 0
* `prop:1.8.v#apply-prop-3.7` [PROPOSED] — Prop 1.8(v): independence of Y and X|[0,inf) from the q-most case of Proposition 3.7
* `prop:1.8.v#sides-of-P0` [PROPOSED] — Prop 1.8(v): P^q_{x_k}, k >= 0, lie weakly to the right and P^q_{y_k}, k >= 0, weakly to the left of P^q_{x_0} = P^q_{y_0} in M-hat_{0,inf}
* `prop:1.8.z#hat-tau-minus-1` [PROPOSED] — Prop 1.8 last statement: the existence of Y and Properties (i)-(iv) hold for M-hat_{tau_{-1},inf}, stated for z_k, k >= 0
* `prop:2.11#finite-degree` [PROPOSED] — Every vertex of M_{-infinity,infinity} has finite degree
* `prop:2.11#locality-finite-window` [PROPOSED] — Locality for the finite maps: the ball is the same in every larger finite window map, so Zbar^{n_k} determines B(r) on {U, n_k-1-U > N}
* `prop:2.11#no-sink-no-source` [PROPOSED] — M_{-infinity,infinity} has no sink and no source
* `prop:3.7#sides-defined` [PROPOSED] — Almost surely M-hat^L and M-hat^R are well-defined rooted maps
* `prop:3.7#tauR-finite` [PROPOSED] — tau_k^R < infinity almost surely for all k
* `prop:4.1#IS-2` [PROPOSED] — IS-2 (two-sided splitting): the geometric halves M_{-inf,0}(m), M_{0,inf}(m) are measurable a.e. functions of the rooted class and equal the walk-built halves; hence independent under mu_{Omega*}
* `prop:4.1#IS-3-equivariance` [PROPOSED] — IS-3 (equivariance): under the reflection, phi(lambda-bar_0) = lambda_0, phi(beta-bar_0^L) is the rightmost path from -inf to x_0, phi(beta-bar_0^R) = beta_{tau_1} (leftmost from x_1)
* `prop:4.1#IS-3-factorisation` [PROPOSED] — IS-3 (factorisation): M-hat'_{tau_1,inf} = b(M_0^L) and (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R) for fixed measurable partial maps a, b
* `prop:4.1#IS-3prime-shift` [PROPOSED] — IS-3' (shift): M-hat_{n,inf}, M-hat'_{n,inf} are the same measurable functionals of (Z(n+.)-Z(n))|[0,inf) for every n; tau_1 is an a.s. finite stopping time
* `prop:4.1#ber93-flip-description` [PROPOSED] — [Ber93] route: L-hat equals a nu_L-random walk with every jump below its previous minimum replaced by +1 (the setting of [Ber93, Theorem 2.4(i)] after reversing signs)
* `prop:4.1#hat-measurable` [PROPOSED] — (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R): the submap of M_0^R minus {lambda_0} weakly left of phi(beta-bar_0^L) u {lambda_0} u beta_0^R, with no missing edges
* `prop:4.1#hatprime-measurable` [PROPOSED] — M-hat'_{tau_1,inf} = b(M_0^L): the submap of M_0^L u beta_{tau_1} weakly left of beta^L_{tau_1} u beta_{tau_1}, with flags reassigned
* `prop:4.1#independence-from-tau1-to-0` [PROPOSED] — Independence at tau_1 gives independence of (M-hat_{0,inf}, lambda_0) and M-hat'_{0,inf} (Lemma 4.3 and the strong Markov property of Z)
* `prop:4.1#law-R-coordinate` [PROPOSED] — Law statement: conditioned on the first coordinates, the steps of R-hat under P and of the second coordinate under P-hat_{(0,0)} both have the conditional law nu_{R|L} of nu
* `prop:4.1#law-pieces-iid` [PROPOSED] — Law statement: Z-hat is a concatenation of i.i.d.-type pieces: strong Markov at N_k^R, N_k^L a stopping time of L alone, conditional R-steps with law nu_{R|L}, forced step (1,-1)
* `rem:2.10#finite-degree` [PROPOSED] — m_{n,infinity} has no vertex of infinite degree and no missing edges beyond the union of the lower-left boundaries
* `thm:1.6#finite-distances` [PROPOSED] — XDP_{M_{0,inf}}(x_k, z) and XDP(z, w) are finite: z is reachable from x_k
* `thm:2.5#dictionary` [PROPOSED] — Dictionary between Definition 2.3 and the KMSW19 sewing construction (carrier change)
* `thm:2.5#marked-surj` [PROPOSED] — Surjectivity of the sewing map onto marked bipolar maps
* `thm:2.5#reversal-symmetry` [PROPOSED] — Time reversal with face-parameter swap rotates the structure by 180 degrees
* `thm:2.5#surjective` [PROPOSED] — Surjectivity of the restricted KMSW map onto M_{n,l,r}
<!-- END PROOF DEPGRAPH GENERATED -->
