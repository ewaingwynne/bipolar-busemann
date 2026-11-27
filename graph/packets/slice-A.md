# Slice A packet: paper.txt L80-L841 (Sections 1 and 2.1) and KMSW19 Section 2

EXTRACTOR: extractor-A/sonnet

## Nodes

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Routine algebra from (1.4)-(1.5) (verified in S1 "Verified without a finding"); kept as a node because later slices (Section 3, App. A, B) cite (1.9). Expected consumers outside slice A (slice C/B); no consumer in slice A.

NODE: eq:1.9#rho
KIND: step
TITLE: Correlation rho of (L,R) lies in (-1,0)
STATEMENT_SOURCE: source/paper.txt#rho-range@L258-L259
PROOF_SOURCE: source/paper.txt#rho-range@L258-L259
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
EDGE: eq:1.9 | source/paper.txt#rho-range@L258-L259 | finite variances are needed for the correlation of L and R to exist
EDGE: asm:weights | source/paper.txt#rho-range@L258-L259 | "thanks to the assumption (1.3)" the correlation lies in (-1,0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source asserts rho in (-1,0) "thanks to (1.3)" without giving the argument for rho > -1 or rho < 0. S3-P7: Lemma 3.11 needs abs(rho) < 1, i.e. (1.3) and not only (1.9). The definition (1.10) of gamma is EXCLUDED (R2). Expected consumers in slice C (Lemma 3.11, Prop 3.3); none in slice A.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: def:Vtx, def:1.2.lrpaths#cyclic-order, prop:2.11#no-sink-no-source
ROUTES: -
ROUTE_FOR: -
EDGE: def:Vtx | source/paper.txt#lr-paths@L316-L317 | M_{-infinity,infinity} is the infinite map constructed in Definition 2.9 (slice B)
EDGE: def:1.2.lrpaths#cyclic-order | source/paper.txt#lr-paths@L316-L322 | existence of a unique leftmost outgoing edge at every vertex
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#lr-paths@L320-L333 | the leftmost (rightmost) path can be continued forever to infinity, and reversed from -infinity, because every vertex has an outgoing and an incoming edge
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: def:M0inf, def:1.2.lrpaths, lem:2.13.boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:M0inf | source/paper.txt#right-boundary@L375-L376 | statement about M_{0,infinity}
EDGE: def:1.2.lrpaths | source/paper.txt#right-boundary@L374-L376 | the right boundary is {lambda_0} union beta_0^R
EDGE: lem:2.13.boundaries | source/paper.txt#right-boundary@L374-L376 | lower-right boundaries of the stages increase to {lambda_0} union beta_0^R and consist of non-missing edges (2.11); forward dependence on Section 2.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the sentence (L374-L376) and its use at L430-L431 are asserted before Lemma 2.13 without proof; it rests on the KMSW construction (lower-right boundary edges are non-missing), the infinite union of Definition 2.9 and the identification (2.11) of Lemma 2.13 (slice B), none of which is argued at this place. Not listed in S1.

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
DEPS: def:M0inf, def:xk, def:1.2.lrpaths, def:1.2.lrpaths#cyclic-order
ROUTES: -
ROUTE_FOR: -
EDGE: def:M0inf | source/paper.txt#beta-V@L437-L439 | the path lives in M_{0,infinity}
EDGE: def:xk | source/paper.txt#beta-V@L437-L444 | starting vertices x_0 and x_{-1}
EDGE: def:1.2.lrpaths | source/paper.txt#beta-V@L437-L439 | leftmost outgoing edge convention
EDGE: def:1.2.lrpaths#cyclic-order | source/paper.txt#beta-V@L437-L439 | unique leftmost outgoing edge at the vertices of M_{0,infinity} (boundary vertices, S1-P11)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: thm:1.6#proof, asm:weights, def:BusemannExists, def:xk, def:BusemannAlong, claim:1.3.xk-directed-path
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#proof | source/paper.txt#thm-1.6-outline@L382-L390 | the proof (Section 4.2, slice D) goes through cut vertices (Prop 3.3) and coalescence (Lemma 4.4)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:BusemannExists | source/paper.txt#thm-1.6@L380-L381 | conclusion is existence in the sense of Definition 1.5
EDGE: def:xk | source/paper.txt#thm-1.6@L379-L380 | x_k boundary vertices
EDGE: def:BusemannAlong | source/paper.txt#thm-1.6@L380-L381 | Busemann function of M_{0,infinity} along {x_k}
EDGE: claim:1.3.xk-directed-path | source/paper.txt#thm-1.6@L379-L381 | Definition 1.5(1) for u_k = x_k needs a directed path from each x_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.ii#proof); locator approximate.

NODE: prop:1.8.iii
KIND: theorem
TITLE: Bounds on the increments of Y
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iii@L456-L457
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_iii
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: in the LDP case Y(k) - Y(k-1) <= -1 for all k >= 1; in the SDP case Y(k) - Y(k-1) >= -1 for all k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_iii.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_iii
FROZEN_ANCHOR_ID: thm.prop_1_8_iii.v2
FROZEN_ABI_SHA256: ba87d45798f8beccf021e7f993347a3e2472b49b343d785ef43c557dd80320d0
DEPS: prop:1.8.iii#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.iii#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.iii#proof); locator approximate.

NODE: prop:1.8.iv
KIND: theorem
TITLE: Non-trivial support of Y(1)
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iv@L480-L480
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_iv
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y the Busemann function of M_{0,infinity} along {y_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the support of Y(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_iv.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_iv
FROZEN_ANCHOR_ID: thm.prop_1_8_iv.v2
FROZEN_ABI_SHA256: 0062880979d7a71210f0808d9baa3637ba6563211c4a9c16551e4db70b89eac7
DEPS: prop:1.8.iv#proof, asm:weights, def:yVtx, def:BusemannAlong, prop:1.8.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.8.iv#proof | source/paper.txt#prop-1.8-ideas@L488-L507 | proof of Proposition 1.8 (Section 4.4, slice E)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:yVtx | source/paper.txt#prop-1.8@L445-L446 | vertices y_k
EDGE: def:BusemannAlong | source/paper.txt#prop-1.8@L445-L447 | Busemann function Y along {y_k}
EDGE: prop:1.8.exists_y | source/paper.txt#prop-1.8@L445-L447 | the statement concerns the Busemann function Y whose existence is the first claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof owned by slice E (prop:1.8.iv#proof); locator approximate.

NODE: prop:1.8.v
KIND: theorem
TITLE: Independence of Y and X restricted to [0,infinity)
STATEMENT_SOURCE: source/paper.txt#prop-1.8.v@L482-L482
PROOF_SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2660
CONTRACT_ID: paper.prop_1_8_v
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (standing assumption asm:weights, paper.txt:L208-229); Y and X Busemann functions along {y_k} and {x_k}
SOURCE_QUANTIFIERS: XDP in {LDP, SDP}
SOURCE_CONCLUSION: the Busemann function Y is independent of the Busemann function X restricted to [0,infinity) of Theorem 1.6
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_1_8_v.lean
FROZEN_DECL: BipolarBusemann.prop_1_8_v
FROZEN_ANCHOR_ID: thm.prop_1_8_v.v2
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:2.2#boundary-structure
KIND: step
TITLE: Boundary structure of KMSW maps
STATEMENT_SOURCE: source/paper.txt#four-segments@L568-L586
PROOF_SOURCE: source/paper.txt#four-segments@L568-L586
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P4 / AUTO-2 (definition convention, not an unproved bridge): the placement of the y new missing edges (prepended to the upper-right boundary, closest-to-source convention) and their reference orientation are implicit in the text; the forced reading is adopted.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-P4 / AUTO-2 (definition convention, not an unproved bridge): the x-s new missing edges are prepended to the lower-left boundary (at the source end of the right boundary of f_j); implicit in the text; forced reading. The chain of Remark 2.4 is excluded.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-2: placement and reference orientation of new missing edges as in S1-P4. Also carries the convention paragraph L522-526 (maps drawn from south-west to north-east) and footnote 8 (L558-563) is recorded at thm:2.5#dictionary.

NODE: def:runSteps
KIND: definition
TITLE: The KMSW procedure applied to a step sequence (Definition 2.3, m = m_n)
STATEMENT_SOURCE: source/paper.txt#def-runSteps@L604-L698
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:Weights.lawZ
KIND: definition
TITLE: Law of the bi-infinite i.i.d. walk Z
STATEMENT_SOURCE: source/paper.txt#def-Weights.lawZ@L711-L712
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The defining sentence is L711-L712 (Z : Z -> Z^2, i.i.d. nu, Z(0) = (0,0)); the anchor-table range L697-L698 is the shift-invariance remark.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
EDGE: lem:2.7 | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363 | the inductive coordinate formulas are the KMSW19 form of (2.7) of Lemma 2.7(1)
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363 | translation of coordinates and boundaries
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: thm:2.5#dictionary
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376 | argument in the KMSW19 convention (moves f_{i,j}, m_e of the sewing construction)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
EDGE: lem:2.7 | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | "precisely when": the lower-left boundary is increasing (Lemma 2.7(2)), so a missing edge stays missing
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: thm:2.5#marked-inj, thm:2.5#dictionary, thm:2.5#forward
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.5#marked-inj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | restriction of an injection
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | translation to the paper convention
EDGE: thm:2.5#forward | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L332-L334 | the image of a cone walk has no missing edges, so its start and active vertices are the poles and the unmarked map determines the marked one
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: def:KState.step, thm:2.5, def:1.2.facetype
ROUTES: -
ROUTE_FOR: -
EDGE: def:KState.step | source/paper.txt#face-count@L770-L773 | cases (2)(a),(2)(b) add exactly one face f_j of type (y+1,x+1) per step (-x,y); cases (1) add none
EDGE: thm:2.5 | source/paper.txt#face-count@L770-L772 | the map m is the image of its walk
EDGE: def:1.2.facetype | source/paper.txt#face-count@L770-L772 | type (a,b) of a face and the counts f_{a,b}(m)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: cor:2.6#image-in-M, cor:2.6#compare-1.2, def:coneEvent, def:Weights.lawMn, asm:weights, def:runSteps, def:Weights.lawZ, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: cor:2.6#image-in-M | source/paper.txt#cor-2.6-proof@L738-L741 | support of the image
EDGE: cor:2.6#compare-1.2 | source/paper.txt#cor-2.6-conclusion@L781-L781 | final comparison with (1.2)
EDGE: def:coneEvent | source/paper.txt#cor-2.6@L719-L724 | conditioning event
EDGE: def:Weights.lawMn | source/paper.txt#cor-2.6@L724-L726 | target law
EDGE: asm:weights | source/paper.txt#cor-2.6@L719-L721 | weights satisfying (1.3)-(1.5)
EDGE: def:runSteps | source/paper.txt#cor-2.6@L724-L725 | the image M_n of Z restricted to [0,n-1] under the KMSW procedure
EDGE: def:Weights.lawZ | source/paper.txt#cor-2.6@L720-L724 | the walk Z with i.i.d. nu increments being conditioned
EDGE: def:Weights.nu | source/paper.txt#cor-2.6@L720-L721 | the step distribution nu of (1.8) and c of (1.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
DEPS: def:2.2, def:2.2#boundary-structure, def:runSteps, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.2 | source/paper.txt#eq-2.9@L834-L838 | the four boundaries
EDGE: def:2.2#boundary-structure | source/paper.txt#eq-2.9@L834-L838 | boundaries as directed simple paths: upper-left path from lambda_0^- cannot return (acyclicity)
EDGE: def:runSteps | source/paper.txt#eq-2.9@L833-L838 | the map m_n and its first and last active edges lambda_0, lambda_n
EDGE: def:KState.step | source/paper.txt#eq-2.9@L833-L838 | position of the active edge on the upper-left boundary after each step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Expected consumers outside slice A (slice B); none in slice A.

NODE: claim:1.3.xk-directed-path
KIND: step
TITLE: There is a directed path starting from each boundary vertex x_k
STATEMENT_SOURCE: source/paper.txt#xk-directed-path@L374-L375
PROOF_SOURCE: source/paper.txt#xk-directed-path@L374-L375
CONTRACT_ID: A.claim.1.3.xk-directed-path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as Definition 1.4; x_k, k in Z, the boundary vertices of M_{0,infinity} having an outgoing edge
SOURCE_QUANTIFIERS: for every k in Z
SOURCE_CONCLUSION: there is always a directed path in M_{0,infinity} starting from each boundary vertex x_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:xk, def:M0inf
ROUTES: -
ROUTE_FOR: -
EDGE: def:xk | source/paper.txt#xk-directed-path@L374-L375 | the boundary vertices x_k (those with an outgoing edge)
EDGE: def:M0inf | source/paper.txt#xk-directed-path@L374-L375 | directed paths in M_{0,infinity}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: "In particular, there is always a directed path starting from each boundary vertex x_k" is asserted as a consequence of the definition of x_k (outgoing edge) with no argument; Definition 1.5(1) needs such paths (arbitrarily long or infinite, as the source reads it is not specified). Reviewer-A does not supply the argument.


## Coverage

ITEM: inv:heading:L80
KIND: heading
SOURCE: source/paper.txt#x@L80-L80
DISPOSITION: EXCLUDED
REASON: section 1.1 overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L81
KIND: heading
SOURCE: source/paper.txt#x@L81-L81
DISPOSITION: EXCLUDED
REASON: section 1.1 overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L90:LG13
KIND: citation
SOURCE: source/paper.txt#x@L90-L90
DISPOSITION: EXCLUDED
REASON: section 1.1 overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L95:BG25
KIND: citation
SOURCE: source/paper.txt#x@L95-L95
DISPOSITION: EXCLUDED
REASON: section 1.1 overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L96:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L96-L96
DISPOSITION: EXCLUDED
REASON: section 1.1 overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.1
KIND: definition
SOURCE: source/paper.txt#x@L102-L110
DISPOSITION: NODE def:IsBipolar
REASON: Definition 1.1 (with the external-face convention L107-110) is the frozen definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.2
KIND: definition
SOURCE: source/paper.txt#x@L112-L117
DISPOSITION: NODE def:XDPKind.dist
REASON: Definition 1.2 is the frozen LDP/SDP definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L119:BG25
KIND: citation
SOURCE: source/paper.txt#x@L119-L119
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L122:BG25
KIND: citation
SOURCE: source/paper.txt#x@L122-L122
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L137:BG25
KIND: citation
SOURCE: source/paper.txt#x@L137-L137
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L137:BGW26a
KIND: citation
SOURCE: source/paper.txt#x@L137-L137
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L140:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L140-L140
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L150:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L150-L150
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L155:BGW26a
KIND: citation
SOURCE: source/paper.txt#x@L155-L155
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L156:BGW26a
KIND: citation
SOURCE: source/paper.txt#x@L156-L156
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L161:BG25
KIND: citation
SOURCE: source/paper.txt#x@L161-L161
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L162:BG25
KIND: citation
SOURCE: source/paper.txt#x@L162-L162
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L165:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L165-L165
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L168:BG25
KIND: citation
SOURCE: source/paper.txt#x@L168-L168
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L168:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L168-L168
DISPOSITION: EXCLUDED
REASON: section 1.1 overview, results of [BG25]/[BGW26a/b] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L151:fn1
KIND: claim
SOURCE: source/paper.txt#x@L151-L153
DISPOSITION: EXCLUDED
REASON: footnote 1: finite acyclic maps have a source and a sink, infinite ones may have them at infinity; remark only (the infinite case is handled in def:IsBipolar / Definition 2.9), feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L155:fn2
KIND: claim
SOURCE: source/paper.txt#x@L154-L156
DISPOSITION: EXCLUDED
REASON: footnote 2: difference of [BGW26a] orientation convention; attribution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L173
KIND: heading
SOURCE: source/paper.txt#x@L173-L173
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L174:facetype
KIND: definition
SOURCE: source/paper.txt#x@L174-L181
DISPOSITION: NODE def:1.2.facetype
REASON: left/right boundary paths and type (a,b) of a face
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.3
KIND: definition
SOURCE: source/paper.txt#x@L183-L185
DISPOSITION: NODE def:Mnlr, def:Weights.lawMn
REASON: Definition 1.3: the set M_{n,l,r} and the Omega-weighted law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.1
KIND: display
SOURCE: source/paper.txt#x@L188-L188
DISPOSITION: NODE def:Weights
REASON: (1.1) is the nonnegative weight family, carried by def:Weights
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.2
KIND: display
SOURCE: source/paper.txt#x@L201-L201
DISPOSITION: NODE def:Weights.lawMn
REASON: (1.2) is the law of M_n, the frozen definition def:Weights.lawMn
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.3
KIND: display
SOURCE: source/paper.txt#x@L210-L210
DISPOSITION: NODE asm:weights, def:Weights
REASON: (1.3) is one of the standing assumptions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.4
KIND: display
SOURCE: source/paper.txt#x@L211-L211
DISPOSITION: NODE asm:weights, def:Weights
REASON: (1.4) is one of the standing assumptions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L217:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L217-L217
DISPOSITION: EXCLUDED
REASON: footnote 3: conditions for non-emptiness of M_{n,l,r} cited from [KMSW19, Theorem 6]; the non-emptiness is a premise of Definition 1.3, feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L218:fn4
KIND: claim
SOURCE: source/paper.txt#x@L218-L220
DISPOSITION: NODE def:Weights.lawMn
REASON: footnote 4: positivity of the weight sum, a premise of the law (AUTO-12 analogue)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.5
KIND: display
SOURCE: source/paper.txt#x@L225-L225
DISPOSITION: NODE asm:weights, def:Weights
REASON: (1.5) is one of the standing assumptions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L208:assumptions
KIND: assumption
SOURCE: source/paper.txt#x@L208-L230
DISPOSITION: NODE asm:weights
REASON: the standing assumptions (1.3)-(1.5) and the fixed eta
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L231:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L231-L231
DISPOSITION: EXCLUDED
REASON: examples and discussion in [BGW26b]; attribution, feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.6
KIND: display
SOURCE: source/paper.txt#x@L234-L234
DISPOSITION: NODE def:Step
REASON: (1.6) is the step set I
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L237:c-positive
KIND: claim
SOURCE: source/paper.txt#x@L237-L243
DISPOSITION: NODE def:Weights.nu
REASON: (1.7) with c in (0,1] (S1-P1 reading)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.7
KIND: display
SOURCE: source/paper.txt#x@L239-L239
DISPOSITION: NODE def:Weights.nu
REASON: (1.7) defines c
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.8
KIND: display
SOURCE: source/paper.txt#x@L250-L250
DISPOSITION: NODE def:Weights.nu
REASON: (1.8) defines nu
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L253:moments
KIND: claim
SOURCE: source/paper.txt#x@L253-L256
DISPOSITION: NODE eq:1.9
REASON: consequences (1.4)-(1.5) of zero means and finite moments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.9
KIND: display
SOURCE: source/paper.txt#x@L256-L256
DISPOSITION: NODE eq:1.9
REASON: (1.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L258:rho
KIND: claim
SOURCE: source/paper.txt#x@L258-L259
DISPOSITION: NODE eq:1.9#rho
REASON: the correlation rho lies in (-1,0) thanks to (1.3); used by Lemma 3.11 (S3-P7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.10
KIND: display
SOURCE: source/paper.txt#x@L261-L261
DISPOSITION: EXCLUDED
REASON: definition of gamma; no proof uses it (LQG universality heuristics, (1.10) and [DG20] (exposition; R2))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L263:encoding-overview
KIND: claim
SOURCE: source/paper.txt#x@L263-L270
DISPOSITION: EXCLUDED
REASON: overview of the KMSW encoding and mating-of-trees expectation (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L264:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L264-L264
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L269:DMS21
KIND: citation
SOURCE: source/paper.txt#x@L269-L269
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L271:DG20
KIND: citation
SOURCE: source/paper.txt#x@L271-L271
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L274:DG20
KIND: citation
SOURCE: source/paper.txt#x@L274-L274
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L276:BG25
KIND: citation
SOURCE: source/paper.txt#x@L276-L276
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L279:BS01
KIND: citation
SOURCE: source/paper.txt#x@L279-L279
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L281:GHS20
KIND: citation
SOURCE: source/paper.txt#x@L281-L281
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L284:GHS20
KIND: citation
SOURCE: source/paper.txt#x@L284-L284
DISPOSITION: EXCLUDED
REASON: LQG universality heuristics, (1.10) and [DG20] (exposition; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L283:fn5
KIND: claim
SOURCE: source/paper.txt#x@L283-L285
DISPOSITION: EXCLUDED
REASON: footnote 5: scope of [GHS20, DG20] (LQG heuristics; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L277:minf-intro
KIND: claim
SOURCE: source/paper.txt#x@L276-L282
DISPOSITION: EXCLUDED
REASON: forward reference introducing (M_{-infinity,infinity}, lambda_0) as the Benjamini-Schramm local limit; it is constructed in Definition 2.9 and Proposition 2.11 (slice B: def:Vtx, prop:2.11.*)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:1
KIND: heading
SOURCE: source/paper.txt#figure-1@L308-L314
DISPOSITION: EXCLUDED
REASON: Figure 1 caption and drawing illustrate the leftmost/rightmost paths and M_{0,infinity}; their content is in the text (L316-345)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L316:KMSW19
KIND: citation
SOURCE: source/paper.txt#cyclic-order@L316-L319
DISPOSITION: NODE ext:kmsw19-cyclic-order, def:1.2.lrpaths#cyclic-order
REASON: cyclic-order property is cited from [KMSW19, Section 1.2]; modelled as an external with a SOURCE_GAP step for the infinite-map transfer
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L316:lrpaths
KIND: definition
SOURCE: source/paper.txt#x@L316-L333
DISPOSITION: NODE def:1.2.lrpaths
REASON: leftmost/rightmost directed paths and their reversals
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L324:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L324-L324
DISPOSITION: EXCLUDED
REASON: naming remark ("northwest path"); attribution only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L326:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L326-L327
DISPOSITION: EXCLUDED
REASON: naming/orientation remark; attribution only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L334:beta0LR
KIND: definition
SOURCE: source/paper.txt#x@L334-L340
DISPOSITION: NODE def:1.2.lrpaths
REASON: definition of beta_0^L and beta_0^R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.4
KIND: definition
SOURCE: source/paper.txt#x@L342-L350
DISPOSITION: NODE def:M0inf, def:1.4#geometric
REASON: Definition 1.4: AUTO-3 splits it into the walk-built map and its geometric description (second part of Lemma 2.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.13
KIND: lemma
SOURCE: source/paper.txt#x@L353-L353
DISPOSITION: EXCLUDED
REASON: forward reference to Lemma 2.13 (statement and proof owned by slice B: lem:2.13.boundaries, lem:2.13.submap)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.5
KIND: definition
SOURCE: source/paper.txt#x@L356-L369
DISPOSITION: NODE def:IsBusemann, def:BusemannExists, def:BusemannAlong
REASON: Definition 1.5: three frozen definitions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.11
KIND: display
SOURCE: source/paper.txt#x@L364-L364
DISPOSITION: NODE def:IsBusemann
REASON: (1.11) U : K -> Z
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.12
KIND: display
SOURCE: source/paper.txt#x@L369-L369
DISPOSITION: NODE def:IsBusemann
REASON: (1.12) increments of U
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L371
KIND: heading
SOURCE: source/paper.txt#x@L371-L371
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L372:xk
KIND: definition
SOURCE: source/paper.txt#x@L372-L374
DISPOSITION: NODE def:xk
REASON: definition of the boundary vertices x_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L374:right-boundary
KIND: claim
SOURCE: source/paper.txt#x@L374-L376
DISPOSITION: NODE claim:1.3.right-boundary, claim:1.3.xk-directed-path
REASON: right boundary vertices all have outgoing edges along beta_0^R (used at L430-431) and the sentence that a directed path starts from each x_k (L374-L375, Definition 1.5(1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L375:left-boundary-aside
KIND: claim
SOURCE: source/paper.txt#x@L376-L378
DISPOSITION: EXCLUDED
REASON: aside that not all vertices of beta_0^L have outgoing edges; explanation via Remark 2.4 (excluded); def:xk is defined by the outgoing-edge predicate and no proof uses this aside
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.6
KIND: theorem
SOURCE: source/paper.txt#x@L379-L381
DISPOSITION: NODE thm:1.6
REASON: Theorem 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L382:BG25
KIND: citation
SOURCE: source/paper.txt#x@L382-L382
DISPOSITION: EXCLUDED
REASON: comparison with [BG25, Theorem 1.4]; attribution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L382:proof-outline
KIND: claim
SOURCE: source/paper.txt#x@L382-L390
DISPOSITION: EXCLUDED
REASON: outline of the proof of Theorem 1.6 (cut vertices, coalescence, remark on merging times); the proof is thm:1.6#proof (slice D); no obligation is created here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.7
KIND: theorem
SOURCE: source/paper.txt#x@L399-L415
DISPOSITION: NODE thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv
REASON: Theorem 1.7 splits into four frozen anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L416:BG25
KIND: citation
SOURCE: source/paper.txt#x@L416-L416
DISPOSITION: EXCLUDED
REASON: proof-idea paragraphs after Thm 1.7 (announcements; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L417:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L417-L417
DISPOSITION: EXCLUDED
REASON: proof-idea paragraphs after Thm 1.7 (announcements; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L418:BG25
KIND: citation
SOURCE: source/paper.txt#x@L418-L418
DISPOSITION: EXCLUDED
REASON: proof-idea paragraphs after Thm 1.7 (announcements; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L435:BGW26b
KIND: citation
SOURCE: source/paper.txt#x@L435-L435
DISPOSITION: EXCLUDED
REASON: proof-idea paragraphs after Thm 1.7 (announcements; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L458:fn7
KIND: claim
SOURCE: source/paper.txt#x@L458-L459
DISPOSITION: EXCLUDED
REASON: footnote 7: the technical fact also holds for X(-1) but is not necessary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L394:fn6
KIND: claim
SOURCE: source/paper.txt#x@L394-L395
DISPOSITION: EXCLUDED
REASON: footnote 6: pointer to Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L437:beta0V
KIND: definition
SOURCE: source/paper.txt#x@L437-L444
DISPOSITION: NODE def:beta0V, def:yVtx, def:zVtx
REASON: beta_0^V, beta_{-1}^V and the vertices y_k, z_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:1.8
KIND: proposition
SOURCE: source/paper.txt#x@L445-L486
DISPOSITION: NODE prop:1.8.exists_y, prop:1.8.exists_z, prop:1.8.i, prop:1.8.ii, prop:1.8.iii, prop:1.8.iv, prop:1.8.v, prop:1.8.law_z
REASON: Proposition 1.8 splits into eight frozen anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:2
KIND: heading
SOURCE: source/paper.txt#figure-2@L463-L478
DISPOSITION: EXCLUDED
REASON: Figure 2 caption: illustrates beta_0^V, beta_{-1}^V and geodesics; content is in the text (L437-444)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L488:reflection-announcement
KIND: claim
SOURCE: source/paper.txt#x@L488-L507
DISPOSITION: EXCLUDED
REASON: announcement paragraphs after Prop 1.8 (reflection symmetry, conditional independence, strong Markov); the proofs are in slices E/D (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L508
KIND: heading
SOURCE: source/paper.txt#x@L508-L508
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L509:notation
KIND: claim
SOURCE: source/paper.txt#x@L509-L511
DISPOSITION: EXCLUDED
REASON: Section 1.4 notation (V, E, F, e^-, e^+, cardinality); conventions, no obligation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L516
KIND: heading
SOURCE: source/paper.txt#x@L516-L516
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L517:section-overview
KIND: claim
SOURCE: source/paper.txt#x@L517-L520
DISPOSITION: EXCLUDED
REASON: overview of Section 2 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L522:BG25
KIND: citation
SOURCE: source/paper.txt#x@L522-L522
DISPOSITION: EXCLUDED
REASON: attribution: the exposition follows [BG25, Section 3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L522:convention
KIND: claim
SOURCE: source/paper.txt#x@L522-L526
DISPOSITION: NODE def:KState.step
REASON: convention paragraph: maps drawn with orientation from south-west to north-east (reference orientation of Definition 2.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L528
KIND: heading
SOURCE: source/paper.txt#x@L528-L528
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L530:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L530-L530
DISPOSITION: EXCLUDED
REASON: attribution of the KMSW bijection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.1
KIND: display
SOURCE: source/paper.txt#x@L533-L533
DISPOSITION: NODE def:Step
REASON: (2.1) is the step set I
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L535:section-outline
KIND: claim
SOURCE: source/paper.txt#x@L535-L543
DISPOSITION: EXCLUDED
REASON: outline of Section 2.1 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L540:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L540-L540
DISPOSITION: EXCLUDED
REASON: attribution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.1
KIND: definition
SOURCE: source/paper.txt#x@L547-L557
DISPOSITION: NODE def:2.1
REASON: Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L560:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L559-L561
DISPOSITION: EXCLUDED
REASON: footnote 8 attribution of the reflection convention (the content is node thm:2.5#dictionary)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L561:DMS21
KIND: citation
SOURCE: source/paper.txt#x@L561-L561
DISPOSITION: EXCLUDED
REASON: attribution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L563:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L562-L563
DISPOSITION: EXCLUDED
REASON: footnote 8 attribution (drawing conventions)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L558:fn8
KIND: claim
SOURCE: source/paper.txt#x@L558-L563
DISPOSITION: NODE thm:2.5#dictionary
REASON: footnote 8: reflected conventions relative to [KMSW19]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L568:four-segments
KIND: claim
SOURCE: source/paper.txt#x@L568-L571
DISPOSITION: NODE def:2.2#boundary-structure
REASON: boundary of the external face of KMSW maps has four alternating segments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.2
KIND: definition
SOURCE: source/paper.txt#x@L573-L589
DISPOSITION: NODE def:2.2
REASON: Definition 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L591:def22-remark
KIND: claim
SOURCE: source/paper.txt#x@L591-L593
DISPOSITION: EXCLUDED
REASON: remark that Definition 2.2 considers finite maps only; no obligation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.3
KIND: definition
SOURCE: source/paper.txt#x@L604-L679
DISPOSITION: NODE def:KState.step, def:2.3#init, def:2.3#case-1a, def:2.3#case-1b, def:2.3#case-2a, def:2.3#case-2b, def:runSteps
REASON: Definition 2.3: initial state, four cases and the iteration
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L595:active-edge
KIND: claim
SOURCE: source/paper.txt#x@L595-L602
DISPOSITION: NODE def:2.3#init, def:KState.step
REASON: active edge and the correspondence between steps and edges/faces (type (y+1,x+1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.2
KIND: display
SOURCE: source/paper.txt#x@L606-L606
DISPOSITION: NODE def:KState.step
REASON: (2.2) increments in I
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:3
KIND: heading
SOURCE: source/paper.txt#figure-3@L620-L650
DISPOSITION: EXCLUDED
REASON: Figure 3 illustrates Definition 2.3 (S1-Q1: the example m10 to m11 is case (1)(a); no proof relies on it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:2.4
KIND: claim
SOURCE: source/paper.txt#remark-2.4@L680-L696
DISPOSITION: EXCLUDED
REASON: Remark 2.4: first paragraph claims (chain vertices have no outgoing edge) only explain the aside L375-378 and no root uses them (def:xk is defined via the outgoing-edge predicate, S1-P8); second paragraph pre-excluded (unproved claim; R2); feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L697:shift-invariance
KIND: claim
SOURCE: source/paper.txt#x@L697-L698
DISPOSITION: NODE def:runSteps
REASON: the map depends only on increments (carrier: step sequences)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L697:general-bijection
KIND: claim
SOURCE: source/paper.txt#x@L698-L701
DISPOSITION: EXCLUDED
REASON: general (cone-free) KMSW bijection remark, omitted details; not used (S1-Q3); feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L699:KMSW19
KIND: citation
SOURCE: source/paper.txt#x@L699-L699
DISPOSITION: EXCLUDED
REASON: the inverse bijection of the general remark (see inv:L697:general-bijection)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L700:BG25
KIND: citation
SOURCE: source/paper.txt#x@L700-L700
DISPOSITION: EXCLUDED
REASON: the inverse bijection of the general remark
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L701:KMSW19
KIND: citation
SOURCE: source/paper.txt#kmsw-cite@L701-L701
DISPOSITION: NODE ext:kmsw19-bijection
REASON: the cited bijection introduced in [KMSW19]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:2.5
KIND: theorem
SOURCE: source/paper.txt#x@L702-L708
DISPOSITION: NODE thm:2.5, thm:2.5#route-cite, thm:2.5#route-kmsw, def:ConeWalk, def:KReps
REASON: Theorem 2.5 (two routes: cited, and the KMSW19 Section 2 proof); the cone-walk set and the map-class representation are the frozen carriers
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L702:KMSW19
KIND: citation
SOURCE: source/paper.txt#thm-2.5-cite@L702-L702
DISPOSITION: NODE ext:kmsw19-bijection
REASON: [KMSW19, Theorem 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L727:fn9
KIND: claim
SOURCE: source/paper.txt#x@L727-L728
DISPOSITION: NODE thm:2.5
REASON: footnote 9: the maps of Theorem 2.5 have no missing edges (part of the statement)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L709:encoding-intro
KIND: claim
SOURCE: source/paper.txt#x@L709-L712
DISPOSITION: EXCLUDED
REASON: transition sentence introducing the walk Z and E(n,l,r) (the objects are def:Weights.lawZ and def:coneEvent)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L711:walk-Z
KIND: definition
SOURCE: source/paper.txt#x@L711-L712
DISPOSITION: NODE def:Weights.lawZ, def:Weights.lawN
REASON: the random walk Z with i.i.d. nu increments and Z(0) = (0,0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.3
KIND: display
SOURCE: source/paper.txt#x@L715-L715
DISPOSITION: NODE def:coneEvent
REASON: (2.3) is the cone event
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:2.6
KIND: corollary
SOURCE: source/paper.txt#x@L719-L735
DISPOSITION: NODE cor:2.6
REASON: Corollary 2.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L738
KIND: proof-region
SOURCE: source/paper.txt#x@L738-L781
DISPOSITION: NODE cor:2.6#image-in-M, eq:2.4, eq:2.5, cor:2.6#face-count, eq:2.6, cor:2.6#compare-1.2
REASON: proof of Corollary 2.6 split into the image claim, (2.4), (2.5), the face count, (2.6), and the comparison with (1.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.4
KIND: display
SOURCE: source/paper.txt#x@L749-L749
DISPOSITION: NODE eq:2.4
REASON: (2.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.5
KIND: display
SOURCE: source/paper.txt#x@L760-L760
DISPOSITION: NODE eq:2.5
REASON: (2.5) (display split across lines; added; S1-T1 typo)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L735:c-bound
KIND: claim
SOURCE: source/paper.txt#x@L735-L735
DISPOSITION: NODE def:Weights.nu, cor:2.6#compare-1.2
REASON: "c < infinity" restated in Cor 2.6 (S1-P1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L770:face-correspondence
KIND: claim
SOURCE: source/paper.txt#x@L770-L774
DISPOSITION: NODE cor:2.6#face-count
REASON: steps (-x,y) correspond to faces of type (y+1,x+1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.6
KIND: display
SOURCE: source/paper.txt#x@L776-L776
DISPOSITION: NODE eq:2.6
REASON: (2.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L783:recall
KIND: claim
SOURCE: source/paper.txt#x@L783-L785
DISPOSITION: EXCLUDED
REASON: transition sentence recalling Definitions 2.1, 2.2 before Lemma 2.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.7
KIND: lemma
SOURCE: source/paper.txt#x@L786-L808
DISPOSITION: NODE lem:2.7
REASON: Lemma 2.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.7
KIND: display
SOURCE: source/paper.txt#x@L794-L794
DISPOSITION: NODE lem:2.7
REASON: (2.7) boundary sizes (property (1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L810
KIND: proof-region
SOURCE: source/paper.txt#x@L810-L812
DISPOSITION: NODE lem:2.7#induction-b, lem:2.7#induction-a
REASON: proof of Lemma 2.7: two inductions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L814:lemma-2.8-intro
KIND: claim
SOURCE: source/paper.txt#x@L814-L814
DISPOSITION: EXCLUDED
REASON: transition sentence ("immediate from the finite KMSW procedure")
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.8
KIND: lemma
SOURCE: source/paper.txt#x@L816-L830
DISPOSITION: NODE lem:2.8
REASON: Lemma 2.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.8
KIND: display
SOURCE: source/paper.txt#x@L826-L826
DISPOSITION: NODE lem:2.8
REASON: (2.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L832
KIND: proof-region
SOURCE: source/paper.txt#x@L832-L840
DISPOSITION: NODE lem:2.8#reduction, lem:2.8#criterion
REASON: proof of Lemma 2.8: reduction and criterion (2.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.9
KIND: display
SOURCE: source/paper.txt#x@L838-L838
DISPOSITION: NODE lem:2.8#criterion
REASON: (2.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L282:sec2.2-intro
KIND: claim
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec2.2@L282-L334
DISPOSITION: NODE thm:2.5#dictionary
REASON: KMSW19 sewing construction of marked bipolar maps; carrier transport to Definition 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L335:thm1
KIND: theorem
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L335-L349
DISPOSITION: NODE thm:2.5#marked-inj, thm:2.5#marked-surj
REASON: KMSW19 Theorem 1 (bijection on arbitrary move sequences): injective and surjective halves
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L352:thm2
KIND: theorem
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2@L352-L356
DISPOSITION: NODE thm:2.5#forward, thm:2.5#injective, thm:2.5#surjective
REASON: KMSW19 Theorem 2: forward, injective and surjective parts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L357:coordinates
KIND: proof-region
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L367
DISPOSITION: NODE thm:2.5#coord-formulas, thm:2.5#forward-first
REASON: inductive coordinate formulas and the first-coordinate half
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L368:reversal
KIND: proof-region
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L380
DISPOSITION: NODE thm:2.5#reversal-symmetry, thm:2.5#forward-second
REASON: reversal symmetry and the second-coordinate half
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L383:restrict-faces
KIND: claim
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L383-L384
DISPOSITION: EXCLUDED
REASON: restriction of face degrees (extra remark); unused
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L385:thm3
KIND: theorem
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm3@L385-L420
DISPOSITION: EXCLUDED
REASON: KMSW19 Theorem 3 (straight-line embedding); feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:kmsw:L100:cyclic-order
KIND: claim
SOURCE: source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#sec1.2@L100-L125
DISPOSITION: NODE ext:kmsw19-cyclic-order
REASON: the statement cited at L316 of the paper (source of the external node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
## Report

**Extractor:** extractor-A/sonnet. **Slice A.**

**Source ranges read.** `source/paper.txt` L80-L841 in full; PDF pp. 11-15 for the formulas (Defs 2.2-2.3, Fig. 3, Remark 2.4, Thm 2.5, Cor 2.6 with (2.3)-(2.6), Lemmas 2.7-2.8 with (2.7)-(2.9)). The transcript was clear for (1.1)-(1.10), so PDF pp. 3-10 were not opened. Also read: `source/paper.txt` L2303-L2330, L2509-L2545 and L2634-L2660, only to locate the proofs of Thm 1.6, Thm 1.7 and Prop 1.8 (PROOF_SOURCE for those roots is approximate; D and E refine it). Secondary: KMSW19 v2 L100-125 (cyclic-order claim) and L225-L420 (§2: Thms 1-3). Others: `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`, `graph/anchor-table.md`, `review/source-audit/S1.md`. The frozen anchor `.lean` files read (docstrings and statements only) were IsBusemann, BusemannExists, BusemannAlong, xk, yVtx, zVtx, ConeWalk, coneEvent and KReps.

**Counts.**
- 79 nodes: 35 frozen anchors (15 theorem/corollary roots and 20 definition anchors), 1 assumption (`asm:weights`), 2 externals, 2 routes, 26 steps, 4 displays (`eq:1.9`, `eq:2.4`, `eq:2.5`, `eq:2.6`), 2 lemmas (`lem:2.7`, `lem:2.8`), and 7 other definition nodes (not counting the 20 anchors).
- 200 `EDGE:` lines (DEPS plus ROUTES).
- Coverage: 141 items, of which 67 map to nodes and 74 are EXCLUDED. The 74 are the §1.1 overview items and citations, headings, figures, footnotes, the LQG heuristics, Remark 2.4 and similar.
- Items I added, beyond the mechanical inventory: `inv:eq:2.5`; footnotes 1-9; the face-type definition; (1.7) positivity of c; the (1.9) moments; the ρ range; the leftmost/rightmost-path definition; the right-boundary claim; β_0^V; the four-segment claim; the active-edge paragraph; and KMSW19 `inv:kmsw:*` items.

**Cross-slice edges** (targets I do not own; all canonical IDs).
- Slice B: `def:Vtx` (from `def:1.2.lrpaths`, `def:1.4#geometric`) and `def:HalfPlane` (from `def:M0inf`, `def:BusemannAlong`).
- Assembly IDs, slices D and E: `thm:1.6#proof`, `thm:1.7.{i,ii,iii,iv}#proof` (D), `prop:1.8.{exists_y,exists_z,i,ii,iii,iv,v,law_z}#proof` (E). Each root depends on its own assembly node.
- Expected inbound edges from other slices (I could not add these):
  - `lem:2.13.submap` -> `def:1.4#geometric`, `def:1.2.lrpaths` (AUTO-3);
  - the slice C proofs that cite (1.9) or ρ -> `eq:1.9`, `eq:1.9#rho` (Lemma 3.11 needs |ρ| < 1);
  - Lemma 2.18 and Lemma 2.19 (B) -> `lem:2.8`, and -> `lem:2.7`, `def:KState.step`, `def:runSteps`, `cor:2.6`, `def:Weights.lawN`;
  - the proof of Thm 1.7(iii) in D should use `claim:1.3.right-boundary`. I added that edge from the root `thm:1.7.iii` itself (EDGE L430-431) so the claim is reachable.

Nodes in slice A that feed no root within the slice, and whose consumers must come from other slices: `eq:1.9`, `eq:1.9#rho`, `def:1.4#geometric`, `lem:2.8`, `lem:2.8#reduction`, `lem:2.8#criterion`. Everything else reaches a root inside the slice. The slice graph has no cycles.

**Alternate routes.** `thm:2.5` has two route nodes: `thm:2.5#route-cite` (the paper's route, via `ext:kmsw19-bijection`) and `thm:2.5#route-kmsw` (the expanded KMSW19 §2.2 proof). The latter has the steps `#dictionary`, `#forward`, `#injective` and `#surjective`, over the sub-steps `#marked-inj`, `#marked-surj`, `#coord-formulas`, `#reversal-symmetry`, `#forward-first` and `#forward-second`. `thm:2.5#coord-formulas` depends on `lem:2.7`, because in the paper's convention (2.7) is exactly the KMSW19 inductive formula. No other routes in this slice.

**SOURCE_GAP nodes.**
- From the audit: `def:1.2.lrpaths#cyclic-order` (S1-P11), `thm:2.5#dictionary` (S1-Q4), `def:2.3#case-2a` and `def:2.3#case-2b` (S1-P4), `lem:2.7#induction-b` and `lem:2.7#induction-a` (S1-P9), `lem:2.8#reduction` and `lem:2.8#criterion` (S1-P10).
- Extractor-level gaps, which the audit did not flag:
  - `claim:1.3.right-boundary` (asserted without proof, L374-376);
  - `def:2.2#boundary-structure` ("all the maps we consider", L568-586);
  - `thm:2.5#marked-surj` (the structure left after removing the last edge is not shown to be a marked bipolar map);
  - `thm:2.5#reversal-symmetry` ("we then see", KMSW19 L373-376);
  - `thm:2.5#surjective` (only-if directions not written out);
  - `cor:2.6#face-count` (the converse that every non-external face comes from a step).
- Typos read as corrected, with the correction in NOTE: S1-T1 in (2.5), c < ∞ in (1.7) (S1-P1), the printed (1.6) braces, and the Fig. 3 example m10 to m11 (S1-Q1).

**New `ext:` ID.** `ext:kmsw19-cyclic-order` (`external:KMSW19#sec1.2-cyclic-order`), the cyclic-order property cited at paper L316. The canonical `ext:kmsw19-bijection` is defined here as the first citing slice.

**Uncertainty list.**
1. The anchor-table ranges for `def:Weights.lawZ` (L697-698), `def:Weights.lawN` (L711-712) and `def:runSteps` (L697-698) do not obviously contain the defining sentence (L711-712 for the walk). I used the table range and put the true locator in NOTE. For `def:IsBipolar` I used L102-110 instead of the table's L108-110.
2. AUTO-3 split: `def:M0inf` is the walk-built map (it depends on `def:HalfPlane` and `def:Weights.lawN`), while `def:1.4#geometric` carries Def 1.4's geometric text. The identification is `lem:2.13.submap` (B), which must depend on `def:1.4#geometric`.
3. Whether `eq:1.9` and `eq:1.9#rho` should be nodes, given there is no consumer in slice A; I kept them because §3 and the appendices cite them. `cor:2.6` deliberately does not depend on `eq:1.9`.
4. Frozen theorem anchors for Prop 1.8 and Thm 1.7 depend on `asm:weights` and on definition anchors at statement level, plus their `#proof` assembly nodes. Whether the statement-level definition dependencies are wanted on roots is a modelling choice.
5. Remark 2.4 is EXCLUDED as a whole (feeds no root; `def:xk` is defined by the outgoing-edge predicate). If a later slice relies on the claim that chain vertices never receive edges, a node must be added.
6. Coverage KINDs: the inventory's `figure` and `remark` kinds are mapped to `heading` and `claim` to fit the coverage schema.
7. The KIND of the 20 definition anchors is `definition`. `thm:1.7.*`, `prop:1.8.*` and `thm:2.5` use KIND `theorem` as in the anchor table; `cor:2.6` uses `corollary`.

**Confirmations.** No Lean evidence was sought: no implementation, Internal, Infrastructure or plans file was read, no proof body, axiom or status was inspected, no Lean was run, and no subagents were spawned. No anchor ABI was edited or inferred; the FROZEN_* fields and contract IDs/versions were copied programmatically from `graph/anchor-table.md`. The only file written is `graph/packets/slice-A.md`; no other file was changed or committed (a throwaway generator script lived in the session scratchpad).
