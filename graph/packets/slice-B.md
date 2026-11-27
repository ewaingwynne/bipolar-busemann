# Slice B packet (source-topology extraction), extractor-B/sonnet

Slice B: paper.txt L842-L1368 (Sections 2.2, 2.3), Appendix A L3144-L3345, GHS20 Prop 3.16 / Lemma 3.13 as template. Locators use stable slugs `paper.txt#<slug>@Lx-Ly`; GHS20 line references are to the tex file.

## Nodes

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
EDGE: def:stage | source/paper.txt#def-2.9-forward@L859-L861 | the stages m_{n,j} are the finite KMSW maps of Z on [n,j]
EDGE: def:2.2 | source/paper.txt#def-2.9-forward@L862-L866 | missing-edge status and boundaries of the stages; a missing edge identified with a non-missing edge becomes non-missing
EDGE: def:KState.step | source/paper.txt#def-2.9-forward@L859-L861 | finite KMSW step of Definition 2.3 builds each stage
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (limit/union step). SOURCE_GAP: S2-P2(a),(c): for the forward union the stages are nested under the same labels (only upper-right edges change status) and the union is a union of rotation systems with open corners; the paper states neither. The backward union needs the identification def:2.9#identification.

NODE: def:2.9#identification
KIND: step
TITLE: Identification of edges of m_{n,T} with edges of m_{n',T} for n' < n (backward union)
STATEMENT_SOURCE: source/paper.txt#def-2.9-ident@L868-L876
PROOF_SOURCE: source/paper.txt#def-2.9-ident@L864-L876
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
DEPS: def:stage, def:KState.step
ROUTES: -
ROUTE_FOR: -
EDGE: def:stage | source/paper.txt#def-2.9-ident@L869-L872 | the maps being compared are stages
EDGE: def:KState.step | source/paper.txt#def-2.9-ident@L869-L872 | the face created at step t and its boundary paths come from Definition 2.3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node; frozen definition anchors def:stage, def:HalfPlane, def:Vtx carry the Lean carriers. The three paragraphs of the definition are the step nodes.

NODE: def:stage
KIND: definition
TITLE: The stage m_{a,a+k} of the KMSW procedure for a two-sided step sequence (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def-2.9@L854-L861
PROOF_SOURCE: source/paper.txt#def-2.9@L854-L861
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
EDGE: def:runSteps | source/paper.txt#def-2.9@L859-L861 | finite KMSW procedure applied to Z restricted to an interval
EDGE: def:KState.step | source/paper.txt#def-2.9@L859-L861 | the one-step map of Definition 2.3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3(iv): the paper argues from "no edge stays on the upper boundaries forever"; the missing piece is that edges attach to a vertex only while it is on the upper boundary, except for the initial vertex of the upper-left boundary, which keeps receiving edges until the next new running minimum of L.

NODE: rem:2.10#half-plane
KIND: step
TITLE: m_{n,infinity} is a half-plane infinite map with missing boundary edges
STATEMENT_SOURCE: source/paper.txt#rem-2.10-half@L899-L901
PROOF_SOURCE: source/paper.txt#rem-2.10-half@L899-L901
CONTRACT_ID: B.rem-2.10-half-plane
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: m_{n,infinity} is a half-plane infinite planar map with missing edges on its infinite lower-left boundary, whose boundary consists of the edges of the infinite lower-left boundary and of the infinite lower-right boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:2.10#lower-boundaries, rem:2.10#finite-degree
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#lower-boundaries | source/paper.txt#rem-2.10-half@L899-L901 | the boundary of m_{n,infinity} consists of the infinite lower-left and lower-right boundaries
EDGE: rem:2.10#finite-degree | source/paper.txt#rem-2.10-half@L899-L901 | local finiteness and location of missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.10 claim, forward half only; the backward half (L902-L904) is rem:2.10#half-plane-backward.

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
DEPS: rem:2.10#half-plane, rem:2.10#half-plane-backward, def:2.9#biinfinite-union, def:2.9#identification
ROUTES: -
ROUTE_FOR: -
EDGE: rem:2.10#half-plane | source/paper.txt#rem-2.10-whole@L905-L908 | the half-plane map m_{0,infinity} being glued
EDGE: def:2.9#biinfinite-union | source/paper.txt#rem-2.10-whole@L905-L906 | whole-plane map as the union
EDGE: def:2.9#identification | source/paper.txt#rem-2.10-whole@L906-L908 | the gluing is the identification along the boundaries
EDGE: rem:2.10#half-plane-backward | source/paper.txt#rem-2.10-whole@L905-L908 | the half-plane map m_{-infinity,0} being glued
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx, prop:2.11#no-sink-no-source
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L959 | leftmost directed path from -infinity (slice A: beta_0^L)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L960 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L959 | vertices of the plane map
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#betas@L957-L959 | every vertex has an incoming edge, so the leftmost path from -infinity to lambda_n^- exists
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx, prop:2.11#no-sink-no-source
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L962 | rightmost directed path to infinity (slice A: beta_0^R)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L962 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L962 | vertices of the plane map
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#betas@L960-L962 | every vertex has an outgoing edge, so the rightmost path from lambda_n^+ to infinity exists
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction on k; uses the vertex beta_n^R(k)^+ as a sink in all M_{-j,n}, j >= J(n,k). SOURCE_GAP: reviewer-B RB-1: the step at L1001-L1003 (the sets increase to an infinite set, hence one edge e with e^- = beta_n^R(k)^+ is in the boundary for all large j) uses that the boundaries are nested directed paths from lambda_n^+, i.e. each is an initial segment of the next; the paper states only the monotonicity of the sets (Lemma 2.7(3)).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Mirror of the right-hand induction. SOURCE_GAP: reviewer-B RB-1 (mirror): the step at L1017-L1020 (the sets increase to an infinite set, hence one edge e with e^+ = beta_n^L(k)^- is in the lower-left boundary for all large j) uses that the boundaries are nested directed paths ending at lambda_n^-, which the paper does not state (only monotonicity, Lemma 2.7(2)).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit step (j -> infinity); the side determination is by (2.11) and Definitions 2.2 and 2.9. SOURCE_GAP: reviewer-B RB-2: (2.11) describes only the lower-left/lower-right boundaries of M_{n,j} (resp. upper-right/upper-left of M_{-j,n}); the claim at L1037-L1038 that every segment of the boundary of M_{n,j} (resp. M_{j,n}) avoids the path also covers the remaining two boundaries, with no argument in the paper (cf. rem:2.10#upper-boundaries-vanish).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor; AUTO-4 (every orientation-reversing homeomorphism induces the same mirror).

NODE: def:Weights.IsPlaneLaw
KIND: definition
TITLE: mu is the law of the walk-built rooted whole-plane map (M_{-infinity,infinity}, lambda_0)
STATEMENT_SOURCE: source/paper.txt#prop-2.11-law@L930-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-law@L930-L933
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
EDGE: def:2.11#conventions | source/paper.txt#prop-2.11-law@L930-L933 | root edge lambda_0 of the walk-built map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:Weights.dual, eq:2.13, asm:weights, eq:1.9, def:Weights.nu, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap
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
EDGE: prop:2.11.limit_properties | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (third statement)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#eq-A.3@L3164-L3167 | the walk S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P13(a): D_n(x) as printed has no cone constraint (tau_x > n); (A.4) as stated is weaker than what is proved and needed; the constraint is carried by eq:A.4 (as proved) and by eq:A.5.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Constants "absolute ... depending on Omega, l, r" per statement.

NODE: eq:A.15
KIND: display
TITLE: The shifted conditioned walk Z-bar^{n_k}, (A.15)
STATEMENT_SOURCE: source/paper.txt#eq-A.15@L3312-L3319
PROOF_SOURCE: source/paper.txt#eq-A.15@L3312-L3319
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: prop:2.11#shift-rooting, prop:2.11#walk-local-limit, prop:2.11#locality, prop:2.11#locally-planar-infinite, def:LocalMap
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.11#shift-rooting | source/paper.txt#prop-2.11-second@L3318-L3324 | reduces to the walks
EDGE: prop:2.11#walk-local-limit | source/paper.txt#prop-2.11-second@L3325-L3335 | local limit of the walks
EDGE: prop:2.11#locality | source/paper.txt#prop-2.11-second@L3336-L3345 | local limit of walks implies local limit of maps
EDGE: prop:2.11#locally-planar-infinite | source/paper.txt#prop-2.11-second@L3336-L3345 | the limit is a point of LocalMap
EDGE: def:LocalMap | source/paper.txt#prop-2.11-second@L3342-L3345 | the topology
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly step. [GHS20, Prop 3.16] is the template of the argument (uniform triangulation case), not an input; the node ext:ghs20-prop3.16 was removed (global review F12, ERRATA AUTO-18). The four steps of the paper's argument (L3318-L3345) are the DEPS.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (third statement: infinite bipolar-oriented map with no sink and no source, rooted at lambda_0).

NODE: prop:2.11.limit
KIND: theorem
TITLE: Proposition 2.11, second statement: Benjamini-Schramm local limit and its identification
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L925-L933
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
DEPS: asm:weights, prop:2.11#maps-local-limit, prop:2.11#limit-law, def:LocalMap, def:Weights.lawMnRooted, def:Weights.IsPlaneLaw, def:coneEvent
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#prop-2.11@L918-L919 | standing assumption
EDGE: prop:2.11#maps-local-limit | source/paper.txt#prop-2.11-second@L3311-L3345 | convergence
EDGE: prop:2.11#limit-law | source/paper.txt#prop-2.11@L930-L933 | identification and independence
EDGE: def:LocalMap | source/paper.txt#prop-2.11@L927-L929 | the topology
EDGE: def:Weights.lawMnRooted | source/paper.txt#prop-2.11@L925-L929 | the rooted finite maps
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#prop-2.11@L930-L933 | the limit law
EDGE: def:coneEvent | source/paper.txt#prop-2.11@L923-L925 | the event E(n_k,l,r) of the lower bound hypothesis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The anchor quantifies over every admissible triple (bound as hypothesis), so no edge to prop:2.11.exists.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (rightmost case).

NODE: lem:2.15#mirror-paths
KIND: step
TITLE: The reflection maps rightmost directed paths of the Omega*-map to leftmost directed paths of M_{-infinity,infinity}
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (map to reflection). The Lean anchor is stated for general W, so the Omega* instance is the same theorem; claim:2.13#dual-properties records the hypothesis check.

NODE: lem:2.15.left
KIND: theorem
TITLE: Lemma 2.15, leftmost case: leftmost directed paths from any two vertices merge
STATEMENT_SOURCE: source/paper.txt#lem-2.15@L1114-L1118
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1267-L1270 | finite bipolar-oriented maps with a source and a sink (the only use, S2-P9)
EDGE: def:2.1 | source/paper.txt#def-2.16@L1159-L1160 | finite planar maps with orientation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1267-L1270 | finite bipolar-oriented maps with a source and a sink (the only use, S2-P9)
EDGE: def:2.1 | source/paper.txt#def-2.16@L1159-L1160 | finite planar maps with orientation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P9: "It is clear that ..." (L1168) and "always exists" (L1267-1270) are unproved; the audit repair: prefixes of geodesics are geodesics (XDP(s,v)=i at position i), so two geodesics agree in position at common vertices and the left envelope is a geodesic. This step also carries the existence sentence of L1267-1270.

NODE: def:2.17#finite-mass
KIND: step
TITLE: C_{l,r} is finite: C_{l,r} = P[E(r), L(tau_r) = l] <= C_r <= 1 (positivity is the footnote-11 premise, AUTO-12)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P11(i),(ii): the identification C_{l,r} = P[E(r), L(tau_r)=l] is not stated; the order of presentation is reversed but not circular. Positivity is the footnote-11 premise (AUTO-12), carried by the statements of Lemma 2.19.

NODE: def:Weights.lawMLR
KIND: definition
TITLE: Boltzmann Omega-weighted bipolar-oriented planar map M_{l,r} (Definition 2.17, (2.14))
STATEMENT_SOURCE: source/paper.txt#def-2.17@L1179-L1205
PROOF_SOURCE: source/paper.txt#def-2.17@L1179-L1205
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (display (2.15)).

NODE: lem:2.18#tau-finite
KIND: step
TITLE: tau_r < infinity almost surely and C_r = P[E(r)] lies in (0,1)
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
PROOF_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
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
DEPS: eq:2.10, asm:weights, def:eventR, def:tauR, def:Step, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.10 | source/paper.txt#lem-2.18@L1211-L1214 | R oscillates, hence hits -r
EDGE: asm:weights | source/paper.txt#lem-2.18@L1211-L1214 | (1.3), (1.4): some face has b >= 2 so P[E(r)] < 1
EDGE: def:eventR | source/paper.txt#lem-2.18@L1215-L1217 | E(r)
EDGE: def:tauR | source/paper.txt#lem-2.18@L1211-L1214 | tau_r
EDGE: def:Step | source/paper.txt#lem-2.18@L1211-L1214 | R decreases only by steps -1, so the hitting time of -r is finite when R oscillates
EDGE: def:Weights.nu | source/paper.txt#lem-2.18@L1236-L1236 | nu(1,-1) = c > 0: r consecutive (1,-1) steps give P[E(r)] >= c^r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node (2.18); the extra factor c is nu(1,-1).

NODE: lem:2.18
KIND: theorem
TITLE: Lemma 2.18: law of the KMSW image of the walk conditioned on E(r)
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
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
DEPS: asm:weights, def:tauR, def:eventR, def:Mnlr, def:KReps, def:runSteps, lem:2.18#tau-finite, lem:2.18#bijection-both-ways, eq:2.18, cor:2.6
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.18@L1211-L1211 | standing assumption
EDGE: def:tauR | source/paper.txt#lem-2.18@L1211-L1214 | tau_r
EDGE: def:eventR | source/paper.txt#lem-2.18@L1215-L1217 | E(r)
EDGE: def:Mnlr | source/paper.txt#lem-2.18@L1211-L1212 | the maps M_r = union over l of M_{l,r}
EDGE: def:KReps | source/paper.txt#lem-2.18@L1219-L1220 | KMSW image represents a map class
EDGE: def:runSteps | source/paper.txt#lem-2.18@L1219-L1220 | KMSW image of Z restricted to [0,tau_r-1]
EDGE: lem:2.18#tau-finite | source/paper.txt#lem-2.18@L1236-L1236 | C_r in (0,1) and tau_r finite
EDGE: lem:2.18#bijection-both-ways | source/paper.txt#lem-2.18@L1241-L1247 | the image is in M_r and (2.16) is a law on it
EDGE: eq:2.18 | source/paper.txt#lem-2.18@L1255-L1265 | comparison with (2.16)
EDGE: cor:2.6 | source/paper.txt#lem-2.18@L1241-L1241 | the proof of Corollary 2.6 is reused
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (finite map to its reflection). S2-P12: the rightmost case also holds directly (classes swap). SOURCE_GAP: reviewer-B RB-3: applying the leftmost case to the Omega*-map needs positivity of the total Omega*-weight of M_{r,l} (AUTO-12), obtained from that of M_{l,r} by the reflection of finite maps (face types (a,b) -> (b,a)); the paper only says phi(M) is an Omega*-weighted map.

NODE: lem:2.19.rightmost
KIND: theorem
TITLE: Lemma 2.19, rightmost case: the same result with P the rightmost XDP geodesic
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1279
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
DEPS: asm:weights, def:Weights.lawMLR, def:IsRightmostGeodesic, def:XDPKind.dist, lem:2.19#rightmost-mirror
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#lem-2.19@L1272-L1272 | standing assumption
EDGE: def:Weights.lawMLR | source/paper.txt#lem-2.19@L1274-L1276 | the Boltzmann law
EDGE: def:IsRightmostGeodesic | source/paper.txt#lem-2.19@L1278-L1279 | the rightmost geodesic
EDGE: lem:2.19#rightmost-mirror | source/paper.txt#lem-2.19-proof@L1360-L1367 | proof by reflection
EDGE: def:XDPKind.dist | source/paper.txt#lem-2.19@L1278-L1279 | length of P = XDP distance
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (rightmost case). The left/right parts of the rightmost case (Lean leftPartOfRightmost?/rightPartOfRightmost?/geodLen?) are not graph anchors; their source description is the generic L1276-L1278 sentence read for P rightmost.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owner: slice B (first citing, L3251). Bypassed by the AUTO-11 middle-phase re-route lem:A.1#A5-route-truncation (AUTO-17).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (AUTO-11 route for [DZ10]).

NODE: ext:doob-lp-maximal
KIND: external
TITLE: Doob maximal inequality for non-negative submartingales
STATEMENT_SOURCE: external:standard#doob-maximal
PROOF_SOURCE: -
CONTRACT_ID: B.ext-doob-lp-maximal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a non-negative submartingale (M_j) and lambda > 0, lambda P[max_{j<=n} M_j >= lambda] <= E[M_n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standard result invoked by the adopted direct route of Lemma 3.12 (Step 2: L-hat is a non-negative submartingale). Its only consumer is lem:3.12#route-direct (AUTO-17: no longer used in Appendix A). The id keeps the old name lp-maximal to avoid renaming the consumer and the coverage item cov:ext:doob-lp-maximal; the global review changed the statement to the weak-type form actually used.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: lem:A.1#path-A4, eq:A.3, eq:A.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#path-A4 | source/paper.txt#eq-A.4@L3197-L3220 | the explicit path of positive probability
EDGE: eq:A.3 | source/paper.txt#eq-A.4@L3173-L3174 | D_n(x)
EDGE: eq:A.2 | source/paper.txt#eq-A.4@L3197-L3220 | the proof shows the stronger statement with tau_(1,r) > n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (A.4); S2-P13(a): the cone constraint missing from (A.3) is carried by the proof.

NODE: eq:A.7
KIND: display
TITLE: Step count of part 2, (A.7)
STATEMENT_SOURCE: source/paper.txt#eq-A.7@L3228-L3232
PROOF_SOURCE: source/paper.txt#eq-A.7@L3228-L3232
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
EDGE: eq:A.6 | source/paper.txt#eq-A.7@L3228-L3232 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.7@L3228-L3232 | steps per bundle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node; bookkeeping, verified (S2-P13).

NODE: eq:A.8
KIND: display
TITLE: Landing point z of part 2, (A.8)
STATEMENT_SOURCE: source/paper.txt#eq-A.8@L3233-L3235
PROOF_SOURCE: source/paper.txt#eq-A.8@L3233-L3235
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
EDGE: eq:A.6 | source/paper.txt#eq-A.8@L3233-L3235 | m
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.8@L3228-L3235 | displacement of bundles A and (1,-1) steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node.

NODE: eq:A.9
KIND: display
TITLE: Step count of part 4, (A.9)
STATEMENT_SOURCE: source/paper.txt#eq-A.9@L3241-L3246
PROOF_SOURCE: source/paper.txt#eq-A.9@L3241-L3246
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
EDGE: eq:A.6 | source/paper.txt#eq-A.9@L3241-L3246 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.9@L3241-L3246 | steps per bundle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P13(c): the paper never mentions period or sublattice when applying [Sto67, Corollary 1].

NODE: lem:A.1#pigeonhole-mass
KIND: step
TITLE: Truncated pigeonhole (M3): some x* with abs(x*) <= (K1 + C) sqrt(n) has P_{nu_y}[S^y(i') = x*] >= 1/(18 K1^2 i')
STATEMENT_SOURCE: review/plans/local-limit-design.md#middle-phase-M3@L60-L61
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase-M3@L60-L61
CONTRACT_ID: B.lem-A.1-pigeonhole-mass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: second moments finite (1.9); nu_y the truncated law of lem:A.1#truncation-drift with y = floor(n^gamma); i' >= 1; K1^2 = 4 E abs(X)^2
SOURCE_QUANTIFIERS: n >= n0
SOURCE_CONCLUSION: under nu_y, P[abs(S^y(i') - i' m_y)_2 <= K1 sqrt(i')] >= 1/2 by Chebyshev; the box has at most 9 K1^2 i' lattice points, so some x* in Z^2 has P_{nu_y}[S^y(i') = x*] >= 1/(18 K1^2 i') and abs(x*) <= K1 sqrt(i') + i' abs(m_y) <= (K1 + C) sqrt(n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, def:Weights.nu, lem:A.1#truncation-drift
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | variance of the truncated step bounded by 2 E abs(X)^2 for n >= n0
EDGE: def:Weights.nu | review/plans/local-limit-design.md#middle-phase-M1@L57-L58 | the law nu and its truncation nu_y
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | mean m_y of nu_y and the bound i' abs(m_y) <= C sqrt(n) used for abs(x*)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only (AUTO-17). Changed after the global review: the former record proved the pigeonhole under nu, which cannot be combined with the o(1/n) no-excursion bound (that bound holds only under the truncated law).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node. Paper route.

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
ROUTES: lem:A.1#route-sto67
ROUTE_FOR: -
EDGE: lem:A.1#route-sto67 | source/paper.txt#lem-A.1-proof@L3251-L3254 | paper: [Sto67, Corollary 1] local limit theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper route only (route-sto67, [Sto67] LLT, giving C n^{-1} for the unconstrained return). The adopted AUTO-11 re-route does not prove this node: it replaces the whole middle phase and is modelled as lem:A.1#A5-route-truncation, a route of lem:A.1#A5-assembly (AUTO-17).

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
ROUTES: eq:A.10#route-ros70
ROUTE_FOR: -
EDGE: eq:A.10#route-ros70 | source/paper.txt#eq-A.10@L3257-L3260 | paper: Rosenthal inequality [Ros70, p. 279]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route node.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: -
ROUTES: lem:A.1#A5-route-paper, lem:A.1#A5-route-truncation
ROUTE_FOR: -
EDGE: lem:A.1#A5-route-paper | source/paper.txt#lem-A.1-proof@L3250-L3256 | the paper's combination of the five parts
EDGE: lem:A.1#A5-route-truncation | review/plans/local-limit-design.md#middle-phase-M7@L68-L69 | adopted re-route (AUTO-11, AUTO-17)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly of the product estimate over time blocks (increments independent). Two routes (AUTO-17): the paper's (part 3 via [Sto67] + exit probability via (A.10)-(A.14)) and the adopted middle-phase re-route (truncation, Chebyshev pigeonhole, Hoeffding no-excursion, connector), which reproduces the statement literally (spike C, review/plans/local-limit-design.md section 1.3).

NODE: lem:A.1#A5-route-paper
KIND: route
TITLE: (A.5) for large n by the paper's route: part 3 via the local limit theorem and the o(1/n) exit probability via (A.10)-(A.14)
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
PROOF_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
CONTRACT_ID: B.lem-A.1-A5-route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#cheap-parts, lem:A.1#part3-lower, lem:A.1#exit-prob, lem:A.1#exit-only-in-3
ROUTES: -
ROUTE_FOR: lem:A.1#A5-assembly
EDGE: lem:A.1#cheap-parts | source/paper.txt#lem-A.1-proof@L3250-L3250 | probability of parts 1,2,4,5
EDGE: lem:A.1#part3-lower | source/paper.txt#lem-A.1-proof@L3251-L3254 | lower bound for part 3
EDGE: lem:A.1#exit-prob | source/paper.txt#lem-A.1-proof@L3254-L3256 | exit during part 3 has probability o(1/n)
EDGE: lem:A.1#exit-only-in-3 | source/paper.txt#lem-A.1-proof@L3254-L3256 | exit only in part 3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route of the source (former DEPS of lem:A.1#A5-assembly, AUTO-17).

NODE: lem:A.1#A5-route-truncation
KIND: route
TITLE: (A.5) for large n by the adopted middle-phase re-route: truncation, Chebyshev pigeonhole, Hoeffding no-excursion, exact-length connector (AUTO-11)
STATEMENT_SOURCE: source/paper.txt#lem-A.1-proof@L3221-L3291
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase@L51-L71
CONTRACT_ID: B.lem-A.1-A5-route-truncation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as the owner
SOURCE_QUANTIFIERS: as the owner
SOURCE_CONCLUSION: as the owner
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#cheap-parts, lem:A.1#exit-only-in-3, lem:A.1#distance-to-boundary, lem:A.1#truncation-drift, lem:A.1#pigeonhole-mass, lem:A.1#no-excursion, lem:A.1#truncated-transfer, lem:A.1#exact-connector
ROUTES: -
ROUTE_FOR: lem:A.1#A5-assembly
EDGE: lem:A.1#cheap-parts | review/plans/local-limit-design.md#middle-phase@L52-L54 | phases 1, 2, 4, 5 are the paper's
EDGE: lem:A.1#exit-only-in-3 | review/plans/local-limit-design.md#middle-phase@L52-L54 | the cone constraint can only fail in phase 3
EDGE: lem:A.1#distance-to-boundary | review/plans/local-limit-design.md#middle-phase@L53-L54 | distance >= qm/4 from the boundary before phase 3
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L59 | truncated law nu_y and its drift
EDGE: lem:A.1#pigeonhole-mass | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | a point x* with mass >= 1/(18 K1^2 i') under nu_y
EDGE: lem:A.1#no-excursion | review/plans/local-limit-design.md#middle-phase-M4@L62-L64 | no excursion of size q/2 under nu_y
EDGE: lem:A.1#truncated-transfer | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | free segment of i' steps from z to z + x* inside the cone, probability >= 1/(40 K1^2 n)
EDGE: lem:A.1#exact-connector | review/plans/local-limit-design.md#middle-phase-M6@L66-L67 | connector of exactly T steps of A0 from z + x* back to z, with T = i - i' fixed in advance and T congruent to rho(-x*) mod p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-verifier2/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route keeping the statement (AUTO-11 as realized in spike C; graph placement AUTO-17). PROOF_SOURCE is the pinned re-route record (CORPUS). Rosenthal, Marcinkiewicz-Zygmund and Doob are not used.

NODE: lem:A.1#truncation-drift
KIND: step
TITLE: Truncation of the step law at y = n^gamma: nu(B_y)^{i'} >= 1/2 and the drift of nu_y is negligible (M1, M2)
STATEMENT_SOURCE: review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L59
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L59
CONTRACT_ID: B.lem-A.1-truncation-drift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.9) moment condition E|X|^{2+eta} < infinity; 1/(2+eta) < gamma < alpha - 1/2
SOURCE_QUANTIFIERS: n >= n0
SOURCE_CONCLUSION: nu(B_y)^{i'} >= 1/2 (M1), and the drift of nu_y satisfies i' abs(m_y) <= C sqrt(n) (M2: gamma(1+eta) > 1/2) and hence i' abs(m_y) <= q/8 for n >= n0 (alpha > 1/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L57 | Markov inequality with the (2+eta)-th moment
EDGE: def:Weights.nu | review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L58 | the step law nu and its mean zero
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-verifier2/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-17), not in the paper.

NODE: lem:A.1#no-excursion
KIND: step
TITLE: No excursion of size q/2 in the free segment under the truncated law: probability o(1/n) by Hoeffding at fixed times and a union bound (M4)
STATEMENT_SOURCE: review/plans/local-limit-design.md#middle-phase-M4@L62-L64
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase-M4@L62-L64
CONTRACT_ID: B.lem-A.1-no-excursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: truncated law nu_y; 2 alpha - 1 - 2 gamma > 0
SOURCE_QUANTIFIERS: n >= n0
SOURCE_CONCLUSION: P_{nu_y}[max_{j <= i'} |S^y(j)|_inf >= q/2] <= 4 n exp(-c n^{2 alpha - 1 - 2 gamma}) = o(1/n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hoeffding, lem:A.1#truncation-drift
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hoeffding | review/plans/local-limit-design.md#middle-phase-M4@L62-L63 | Hoeffding for bounded centred increments at each fixed time
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M4@L63-L64 | drift i' abs(m_y) <= q/8 combined with the deviation bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-17), replaces the maximal inequality (A.10)-(A.14) of the paper.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Quantifier closure (constants c1, c2 not explicit in n, S2-P13(b)). SOURCE_GAP: S2-P13(b): the paper proves (A.5) only for n so large that k >= [n^alpha] and never treats the finitely many remaining n = m + kd; positivity for them comes from (A.4) read with the cone constraint tau_(1,r) > n (S2-P13(a)).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lemma node (not a frozen anchor; consumed by prop:2.11.exists). Remark A.2 (alternative approach via [DW15, Theorem 6]) is excluded (R2).

NODE: rem:2.10#half-plane-backward
KIND: step
TITLE: m_{-infinity,n} is a half-plane infinite map with missing edges on its infinite upper-right boundary
STATEMENT_SOURCE: source/paper.txt#rem-2.10-half-backward@L902-L904
PROOF_SOURCE: source/paper.txt#rem-2.10-half-backward@L902-L904
CONTRACT_ID: B.rem-2.10-half-plane-backward
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; (2.10) holds
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: for every n in Z, m_{-infinity,n} is a half-plane infinite planar map with missing edges on its infinite upper-right boundary, the union over j <= n of the upper-right boundaries of m_{j,n}, whose boundary consists of the edges of this boundary together with its infinite upper-left boundary, the union over j <= n of the upper-left boundaries of m_{j,n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.7, eq:2.10, def:KState.step, def:2.9#identification
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#rem-2.10-half-backward@L902-L904 | parts (1), (3), (4) for the stages m_{j,n}, j <= n: sizes of the upper boundaries, monotonicity in j, sinks and sources
EDGE: eq:2.10 | source/paper.txt#rem-2.10-half-backward@L902-L904 | inf L(-n) = inf R(-n) = -infinity: the upper boundaries become infinite and return to the active edge infinitely often
EDGE: def:KState.step | source/paper.txt#rem-2.10-half-backward@L902-L904 | Definition 2.3: edges leave the lower boundaries and never return, so no vertex of infinite degree
EDGE: def:2.9#identification | source/paper.txt#rem-2.10-half-backward@L902-L904 | the union in the starting time n' -> -infinity uses the edge identification
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Similarly" paragraph of Remark 2.10, split from rem:2.10#half-plane (Fix F4); mirror of the forward claims, no SOURCE_GAP beyond those of its DEPS.

NODE: lem:A.1#truncated-transfer
KIND: step
TITLE: Change of measure from nu_y to nu (M5): P_nu[S(i') = x*, max_{j<=i'} abs(S(j))_inf < q/2] >= 1/(40 K1^2 n)
STATEMENT_SOURCE: review/plans/local-limit-design.md#middle-phase-M5@L65-L65
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase-M5@L65-L65
CONTRACT_ID: B.lem-A.1-truncated-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x* as in lem:A.1#pigeonhole-mass; q = floor(n^alpha); i' = i - T; nu(B_y)^{i'} >= 1/2
SOURCE_QUANTIFIERS: n >= n1
SOURCE_CONCLUSION: P_nu[S(i') = x*, max_{j<=i'} abs(S(j))_inf < q/2] >= nu(B_y)^{i'} (1/(18 K1^2 i') - 4 n exp(-c n^{2 alpha - 1 - 2 gamma})) >= 1/(40 K1^2 n); the event on the left restricted to steps in B_y has the nu_y-law times nu(B_y)^{i'}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#pigeonhole-mass, lem:A.1#no-excursion, lem:A.1#truncation-drift
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#pigeonhole-mass | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | the point x* with mass at least 1/(18 K1^2 i') under nu_y
EDGE: lem:A.1#no-excursion | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | subtract the no-excursion failure probability under nu_y
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | nu(B_y)^{i'} >= 1/2 converts the nu_y-probability to a nu-probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global/sonnet
REVIEWER: reviewer-verifier/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-17), not in the paper. Carries the measure change between the truncated and the true step law that the design performs in M5.

NODE: lem:A.1#exact-connector
KIND: step
TITLE: Exact-length connector (design Lemma C): for every g in G and every T >= C0(norm(g)+1) with T congruent to rho(g) mod p, g is a sum of exactly T steps of a finite alphabet A0 in supp nu
STATEMENT_SOURCE: review/plans/local-limit-design.md#lemma-C@L39-L40
PROOF_SOURCE: review/plans/local-limit-design.md#period-and-connector@L34-L47
CONTRACT_ID: B.lem-A.1-exact-connector
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G is the subgroup of Z^2 generated by Sigma = supp nu; p = gcd{T : 0 in T.Sigma} (the period, positive because the loop (2) of the paper has length d with zero displacement, so p divides d); 0 is interior to the convex hull of Sigma and E, A, B in Sigma (lem:A.1#bundles, asm:weights)
SOURCE_QUANTIFIERS: there are a finite A0 in Sigma containing {E,A,B} and constants C0, F0 in N such that, for every g in G and every T >= C0(norm(g)_inf + 1) with T congruent to rho(g) mod p
SOURCE_CONCLUSION: (a) for g in G all T with g in T.Sigma are congruent mod p, so rho(g) := T mod p is a well-defined homomorphism G -> Z/p (reverse path: -g in S.Sigma for some S because 0 is interior of the hull); (b) there are a finite A0 in Sigma containing {E,A,B} and constants C0, F0 in N such that for every g in G and every T >= C0(norm(g)_inf + 1) with T congruent to rho(g) mod p, g lies in T.A0, a list of exactly T steps of A0 with sum g; (c) consequently each such list has probability at least (min over A0 of nu)^T >= exp(-C sqrt(n)) when T <= C' sqrt(n), and the partial sums stay within M0 T of the start, M0 = max norm over A0
CONSTANT_SCOPE: A0, C0, F0, p depend only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, def:Weights.nu, lem:A.1#bundles, lem:A.1#path-A4
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | review/plans/local-limit-design.md#period-and-connector@L35-L43 | 0 in the interior of the hull gives well-definedness of rho (L35-L36), spanning gives independent u, v in A0 (L43), and integers n1, n2, n3 >= 1 with n1 E + n2 A + n3 B = 0 (L42)
EDGE: def:Weights.nu | review/plans/local-limit-design.md#lemma-C@L41-L41 | A0 is a finite subset of the support Sigma of nu
EDGE: lem:A.1#bundles | review/plans/local-limit-design.md#lemma-C@L39-L39 | E, A, B belong to Sigma
EDGE: lem:A.1#path-A4 | review/plans/local-limit-design.md#period-and-connector@L37-L37 | the loop (2) has length d, so the period p divides d
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-verifier/sonnet
REVIEWER: reviewer-verifier2/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-11, AUTO-17), not in the paper. It supplies a connector of exactly the pre-chosen length T, which a path of length O(sqrt(n)) padded by d-step loops (the removed nodes connector-path and loop-padding) cannot, since the residues match only modulo p and p divides d but need not equal it. The design proves it with the period p and the group G, a Cramer bound on the coefficients, and Schur's lemma for several generators (L45-L47). Consumer: lem:A.1#A5-route-truncation only (M6, residue T = i - i' congruent to rho(-x*) because x* in i'.Sigma and p divides d divides i). The coverage item inv:L3251:A5-part3 names this node.


## Coverage

ITEM: inv:heading:L842
KIND: heading
SOURCE: source/paper.txt#heading-2.2@L842-L843
DISPOSITION: EXCLUDED
REASON: section heading 2.2; no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:definition:2.9
KIND: definition
SOURCE: source/paper.txt#def-2.9@L854-L876
DISPOSITION: NODE def:2.9, def:2.9#forward-union, def:2.9#identification, def:2.9#biinfinite-union, def:stage, def:HalfPlane, def:Vtx
REASON: the three paragraphs of Definition 2.9 are the step nodes; the frozen anchors carry the Lean carriers
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:remark:2.10
KIND: claim
SOURCE: source/paper.txt#rem-2.10@L878-L912
DISPOSITION: NODE rem:2.10#lower-boundaries, rem:2.10#upper-boundaries-vanish, rem:2.10#finite-degree, rem:2.10#half-plane, rem:2.10#half-plane-backward, rem:2.10#whole-plane, lem:2.13.boundaries, lem:2.13.submap
REASON: R2: the substantive content of Remark 2.10 is formalized; the boundary-path consequences (n = 0) are the n=0 cases of Lemma 2.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.10
KIND: display
SOURCE: source/paper.txt#eq-2.10@L881-L887
DISPOSITION: NODE eq:2.10, ext:rw-oscillation
REASON: oscillation display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:2.11
KIND: proposition
SOURCE: source/paper.txt#prop-2.11@L918-L933
DISPOSITION: NODE prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, prop:2.11#limit-law, prop:2.11#no-sink-no-source
REASON: three frozen statements and the identification/independence claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L928:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-def3.8@L928-L928
DISPOSITION: NODE ext:bg25-def3.8
REASON: topology definition used in the statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L934:GHS20
KIND: citation
SOURCE: source/paper.txt#cite-GHS20-prop3.16@L934-L934
DISPOSITION: EXCLUDED
REASON: template result for the proof; [GHS20, Prop 3.16] is the template of the argument (uniform triangulations), not a logical input (global review F12, AUTO-18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L939:She16
KIND: citation
SOURCE: source/paper.txt#cite-She16@L939-L939
DISPOSITION: EXCLUDED
REASON: attribution of the standard large-deviation argument ([She16, Sec 4.2]); the argument itself is given in the text of Appendix A
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:remark:2.12
KIND: claim
SOURCE: source/paper.txt#rem-2.12@L943-L946
DISPOSITION: EXCLUDED
REASON: Remark 2.12 (comparison with [BG25]; R2); pre-marked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L943:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-3.10@L943-L943
DISPOSITION: EXCLUDED
REASON: inside the excluded Remark 2.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L966:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite-KMSW19-2-4@L966-L966
DISPOSITION: EXCLUDED
REASON: attribution for the mating-of-trees picture [KMSW19, Sections 2 and 4]; exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.11
KIND: display
SOURCE: source/paper.txt#eq-2.11@L978-L978
DISPOSITION: NODE eq:2.11, lem:2.13.boundaries
REASON: (2.11) limits
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L989
KIND: proof-region
SOURCE: source/paper.txt#proof-2.13@L989-L1046
DISPOSITION: NODE lem:2.13#monotone-sequences, lem:2.13#right-contradiction, lem:2.13#right-induction, lem:2.13#left-contradiction, lem:2.13#left-induction, lem:2.13#edge-identification, lem:2.13#no-crossing, lem:2.13#exhaustion
REASON: proof of Lemma 2.13: inductions, boundary sequences, identification, one-sidedness, exhaustion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.12
KIND: display
SOURCE: source/paper.txt#eq-2.12@L1059-L1059
DISPOSITION: NODE def:Weights.dual
REASON: dual weights (2.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.13
KIND: display
SOURCE: source/paper.txt#eq-2.13@L1062-L1062
DISPOSITION: NODE eq:2.13
REASON: dual distribution (2.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.14
KIND: lemma
SOURCE: source/paper.txt#lem-2.14@L1068-L1070
DISPOSITION: NODE lem:2.14
REASON: frozen root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1071
KIND: proof-region
SOURCE: source/paper.txt#proof-2.14@L1071-L1103
DISPOSITION: NODE lem:2.14#choose-sequence, lem:2.14#finite-reflection, lem:2.14#mirror-continuous, lem:2.14#probability-transfer, lem:2.14#uniqueness-conclusion
REASON: proof of Lemma 2.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.15
KIND: lemma
SOURCE: source/paper.txt#lem-2.15@L1114-L1118
DISPOSITION: NODE lem:2.15.right, lem:2.15.left
REASON: frozen roots (rightmost and leftmost)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1120
KIND: proof-region
SOURCE: source/paper.txt#proof-2.15@L1120-L1140
DISPOSITION: NODE lem:2.15#vertex-representatives, lem:2.15#boundary-is-path, lem:2.15#finite-difference, lem:2.15#merge, lem:2.15#mirror-paths
REASON: proof of Lemma 2.15 (rightmost then leftmost by reflection)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1146
KIND: heading
SOURCE: source/paper.txt#heading-2.3@L1146-L1146
DISPOSITION: EXCLUDED
REASON: section heading 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1154:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-3.3@L1154-L1154
DISPOSITION: EXCLUDED
REASON: attribution: subsection is the counterpart of [BG25, Section 3.3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1155:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-3.15a@L1155-L1155
DISPOSITION: EXCLUDED
REASON: attribution: proof of Lemma 2.19 essentially that of [BG25, Lemma 3.15]; the proof is written out in the text
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:definition:2.16
KIND: definition
SOURCE: source/paper.txt#def-2.16@L1159-L1167
DISPOSITION: NODE def:IsLeftmostGeodesic, def:IsRightmostGeodesic
REASON: frozen definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:definition:2.17
KIND: definition
SOURCE: source/paper.txt#def-2.17@L1179-L1197
DISPOSITION: NODE def:Weights.lawMLR, def:2.17#finite-mass
REASON: frozen law and its well-definedness
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1203:KMSW19
KIND: citation
SOURCE: source/paper.txt#footnote-10@L1203-L1203
DISPOSITION: EXCLUDED
REASON: footnote 10 (M_{l,r} non-empty): always true (S2-P10); attribution [KMSW19, Theorem 6], not used by any proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.18
KIND: lemma
SOURCE: source/paper.txt#lem-2.18@L1211-L1236
DISPOSITION: NODE lem:2.18, def:tauR
REASON: frozen root and tau_r anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.15
KIND: display
SOURCE: source/paper.txt#eq-2.15@L1215-L1217
DISPOSITION: NODE def:eventR
REASON: frozen definition anchor E(r)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.16
KIND: display
SOURCE: source/paper.txt#eq-2.16@L1235-L1235
DISPOSITION: NODE lem:2.18
REASON: (2.16) is the law display of the statement of Lemma 2.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1241
KIND: proof-region
SOURCE: source/paper.txt#proof-2.18@L1241-L1265
DISPOSITION: NODE lem:2.18#tau-finite, lem:2.18#walk-set-equality, lem:2.18#length-size, lem:2.18#bijection-both-ways, eq:2.17, eq:2.18
REASON: proof of Lemma 2.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.17
KIND: display
SOURCE: source/paper.txt#eq-2.17@L1249-L1249
DISPOSITION: NODE eq:2.17
REASON: (2.17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.18
KIND: display
SOURCE: source/paper.txt#eq-2.18@L1259-L1259
DISPOSITION: NODE eq:2.18
REASON: (2.18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.19
KIND: lemma
SOURCE: source/paper.txt#lem-2.19@L1272-L1279
DISPOSITION: NODE lem:2.19.leftmost, lem:2.19.rightmost, def:leftPart_opt, def:rightPart_opt, lem:2.19#parts-defined
REASON: frozen roots (leftmost and rightmost) and part anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:figure:4
KIND: heading
SOURCE: source/paper.txt#fig-4@L1293-L1301
DISPOSITION: EXCLUDED
REASON: figure and caption; content is in the text (no proof depends on content only shown there)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1303:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-3.15b@L1303-L1303
DISPOSITION: EXCLUDED
REASON: attribution: generalization of [BG25, Lemma 3.15]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1304:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25-3.15c@L1304-L1304
DISPOSITION: EXCLUDED
REASON: attribution: [BG25, Lemma 3.15] only considers the leftmost case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1308
KIND: proof-region
SOURCE: source/paper.txt#proof-2.19@L1308-L1367
DISPOSITION: NODE lem:2.19#classes, lem:2.19#geodesic-prefix, lem:2.19#cut-pieces-in-classes, lem:2.19#glue-in-class, lem:2.19#Phi, eq:2.19, eq:2.20, eq:2.21, lem:2.19#factorization, lem:2.19#rightmost-mirror
REASON: proof of Lemma 2.19: classes, bijection Phi (with the audit gaps), (2.19)-(2.21), factorization, rightmost by reflection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.19
KIND: display
SOURCE: source/paper.txt#eq-2.19@L1332-L1332
DISPOSITION: NODE eq:2.19
REASON: (2.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.20
KIND: display
SOURCE: source/paper.txt#eq-2.20@L1339-L1339
DISPOSITION: NODE eq:2.20
REASON: (2.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.21
KIND: display
SOURCE: source/paper.txt#eq-2.21@L1349-L1349
DISPOSITION: NODE eq:2.21
REASON: (2.21)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.1
KIND: display
SOURCE: source/paper.txt#eq-A.1@L3154-L3154
DISPOSITION: NODE eq:A.1
REASON: (A.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.2
KIND: display
SOURCE: source/paper.txt#eq-A.2@L3160-L3160
DISPOSITION: NODE eq:A.2
REASON: (A.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.3
KIND: display
SOURCE: source/paper.txt#eq-A.3@L3166-L3166
DISPOSITION: NODE eq:A.3
REASON: (A.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:A.1
KIND: lemma
SOURCE: source/paper.txt#lem-A.1@L3170-L3182
DISPOSITION: NODE lem:A.1
REASON: Lemma A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.4
KIND: display
SOURCE: source/paper.txt#eq-A.4@L3173-L3173
DISPOSITION: NODE eq:A.4
REASON: (A.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.5
KIND: display
SOURCE: source/paper.txt#eq-A.5@L3181-L3181
DISPOSITION: NODE eq:A.5
REASON: (A.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L3183
KIND: proof-region
SOURCE: source/paper.txt#proof-A.1@L3183-L3291
DISPOSITION: NODE lem:A.1#bundles, lem:A.1#cone-containment, lem:A.1#path-A4, lem:A.1#path-A5, lem:A.1#cheap-parts, lem:A.1#part3-lower, lem:A.1#sublattice-period, lem:A.1#exit-only-in-3, lem:A.1#distance-to-boundary, lem:A.1#exit-prob, lem:A.1#A5-assembly, lem:A.1#A5-route-paper, lem:A.1#small-n
REASON: proof of Lemma A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.6
KIND: display
SOURCE: source/paper.txt#eq-A.6@L3193-L3193
DISPOSITION: NODE eq:A.6
REASON: (A.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.7
KIND: display
SOURCE: source/paper.txt#eq-A.7@L3231-L3231
DISPOSITION: NODE eq:A.7
REASON: (A.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.8
KIND: display
SOURCE: source/paper.txt#eq-A.8@L3235-L3235
DISPOSITION: NODE eq:A.8
REASON: (A.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.9
KIND: display
SOURCE: source/paper.txt#eq-A.9@L3244-L3244
DISPOSITION: NODE eq:A.9
REASON: (A.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3251:Sto67
KIND: citation
SOURCE: source/paper.txt#cite-Sto67@L3251-L3251
DISPOSITION: NODE ext:sto67-llt, lem:A.1#route-sto67
REASON: external LLT input of the paper route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3258:Ros70
KIND: citation
SOURCE: source/paper.txt#cite-Ros70@L3258-L3258
DISPOSITION: NODE ext:ros70, eq:A.10#route-ros70
REASON: external inequality of the paper route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.10
KIND: display
SOURCE: source/paper.txt#eq-A.10@L3260-L3260
DISPOSITION: NODE eq:A.10, eq:A.10#route-ros70
REASON: (A.10) with its two routes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.11
KIND: display
SOURCE: source/paper.txt#eq-A.11@L3267-L3267
DISPOSITION: NODE eq:A.11
REASON: (A.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.12
KIND: display
SOURCE: source/paper.txt#eq-A.12@L3276-L3276
DISPOSITION: NODE eq:A.12
REASON: (A.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.13
KIND: display
SOURCE: source/paper.txt#eq-A.13@L3280-L3280
DISPOSITION: NODE eq:A.13
REASON: (A.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.14
KIND: display
SOURCE: source/paper.txt#eq-A.14@L3285-L3285
DISPOSITION: NODE eq:A.14
REASON: (A.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:remark:A.2
KIND: claim
SOURCE: source/paper.txt#rem-A.2@L3292-L3301
DISPOSITION: EXCLUDED
REASON: Remark A.2 (alternative approach; R2); pre-marked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3293:DW15
KIND: citation
SOURCE: source/paper.txt#cite-DW15@L3293-L3293
DISPOSITION: EXCLUDED
REASON: inside the excluded Remark A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3294:DW15
KIND: citation
SOURCE: source/paper.txt#cite-DW15@L3294-L3294
DISPOSITION: EXCLUDED
REASON: inside the excluded Remark A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3297:DW15
KIND: citation
SOURCE: source/paper.txt#cite-DW15@L3297-L3297
DISPOSITION: EXCLUDED
REASON: inside the excluded Remark A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3299:DW19
KIND: citation
SOURCE: source/paper.txt#cite-DW19@L3299-L3299
DISPOSITION: EXCLUDED
REASON: inside the excluded Remark A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L3302
KIND: proof-region
SOURCE: source/paper.txt#proof-2.11@L3302-L3345
DISPOSITION: NODE prop:2.11#exists-identification, prop:2.11.exists, prop:2.11#shift-rooting, prop:2.11#walk-local-limit, prop:2.11#locality, prop:2.11#maps-local-limit, prop:2.11#limit-law
REASON: proof of Proposition 2.11 (first statement, then the local-limit argument)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:3.16
KIND: citation
SOURCE: source/paper.txt#cite-GHS20-prop3.16-b@L3312-L3312
DISPOSITION: EXCLUDED
REASON: the transcript fragment "Proposition 3.16]" is the citation [GHS20, Proposition 3.16] (template); [GHS20, Prop 3.16] is the template of the argument (uniform triangulations), not a logical input (global review F12, AUTO-18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:A.15
KIND: display
SOURCE: source/paper.txt#eq-A.15@L3318-L3318
DISPOSITION: NODE eq:A.15
REASON: (A.15)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3329:She16
KIND: citation
SOURCE: source/paper.txt#cite-She16-b@L3329-L3329
DISPOSITION: EXCLUDED
REASON: attribution of the similar standard argument [She16, Sec 4.2] (also Che17); the argument is in the text
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3331:DZ10
KIND: citation
SOURCE: source/paper.txt#cite-DZ10-a@L3331-L3331
DISPOSITION: NODE ext:dz10-ldp, prop:2.11#route-dz10, prop:2.11#rate-function-zero
REASON: external LDP of the paper route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3334:DZ10
KIND: citation
SOURCE: source/paper.txt#cite-DZ10-b@L3334-L3334
DISPOSITION: NODE ext:dz10-ldp, prop:2.11#rate-function-zero
REASON: same citation; rate-function statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3336:GHS20
KIND: citation
SOURCE: source/paper.txt#cite-GHS20-lem3.13@L3336-L3336
DISPOSITION: NODE ext:ghs20-lem3.13, prop:2.11#route-ghs-locality
REASON: external locality lemma (paper route)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L3338:GHS20
KIND: citation
SOURCE: source/paper.txt#cite-GHS20-sec3.3.1@L3338-L3338
DISPOSITION: NODE prop:2.11#ghs-coordinate-exchange
REASON: the coordinate convention of [GHS20, Section 3.3.1] enters as a convention step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L890:rem2.10-lower
KIND: claim
SOURCE: source/paper.txt#rem-2.10-lower@L890-L894
DISPOSITION: NODE rem:2.10#lower-boundaries
REASON: Remark 2.10: lower boundaries increase to infinite sets
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L894:rem2.10-upper
KIND: claim
SOURCE: source/paper.txt#rem-2.10-upper@L894-L898
DISPOSITION: NODE rem:2.10#upper-boundaries-vanish
REASON: Remark 2.10: upper boundaries return to the active edge / empty infinitely often
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L896:rem2.10-degree
KIND: claim
SOURCE: source/paper.txt#rem-2.10-degree@L896-L900
DISPOSITION: NODE rem:2.10#finite-degree
REASON: Remark 2.10: no vertex of infinite degree; location of missing edges
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L899:rem2.10-half-plane
KIND: claim
SOURCE: source/paper.txt#rem-2.10-half@L899-L904
DISPOSITION: NODE rem:2.10#half-plane, rem:2.10#half-plane-backward
REASON: Remark 2.10: half-plane maps with missing edges (forward m_{n,infinity} L899-L901, backward m_{-infinity,n} L902-L904)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L905:rem2.10-whole-plane
KIND: claim
SOURCE: source/paper.txt#rem-2.10-whole@L905-L908
DISPOSITION: NODE rem:2.10#whole-plane
REASON: Remark 2.10: whole-plane map as a gluing
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L908:rem2.10-boundary-paths
KIND: claim
SOURCE: source/paper.txt#rem-2.10-paths@L908-L912
DISPOSITION: NODE lem:2.13.boundaries, lem:2.13.submap
REASON: Remark 2.10: boundaries are the rightmost/leftmost paths: the n = 0 case of Lemma 2.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L927:prop2.11-planar-infinite
KIND: claim
SOURCE: source/paper.txt#prop-2.11-limit-props@L927-L929
DISPOSITION: NODE prop:2.11#locally-planar-infinite, prop:2.11#acyclic, prop:2.11#finite-degree, prop:2.11.limit_properties
REASON: the limit is an infinite (bipolar-oriented) planar map; acyclicity and local finiteness are implicit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L929:prop2.11-sink-source
KIND: claim
SOURCE: source/paper.txt#prop-2.11-sink-source@L929-L930
DISPOSITION: NODE prop:2.11#no-sink-no-source
REASON: "no sink and no source" asserted without proof (S2-Q1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L934:prop2.11-proof-outline
KIND: claim
SOURCE: source/paper.txt#prop-2.11-outline@L934-L940
DISPOSITION: EXCLUDED
REASON: outline paragraph announcing the proof strategy and citing [She16], [Che17]; the proof is in Appendix A (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L941:naming
KIND: claim
SOURCE: source/paper.txt#naming-infinite-map@L941-L942
DISPOSITION: EXCLUDED
REASON: naming of the limit as the infinite Omega-weighted map (no mathematical content)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L947:conventions
KIND: definition
SOURCE: source/paper.txt#conv-L947@L947-L952
DISPOSITION: NODE def:2.11#conventions
REASON: fixed walk Z, maps M_{a,b}, edges lambda_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L953:edge-enumeration
KIND: claim
SOURCE: source/paper.txt#conv-L953@L953-L954
DISPOSITION: NODE def:2.11#edge-enumeration
REASON: lambda enumerates all edges of M_{a,b}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L955:def1.4-equivalence
KIND: claim
SOURCE: source/paper.txt#conv-L955@L955-L956
DISPOSITION: NODE lem:2.13.submap
REASON: equivalence of the two definitions of M_{0,infinity} (slice A nodes def:M0inf, def:1.4#geometric) is the second part of Lemma 2.13 (AUTO-3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L957:betas
KIND: definition
SOURCE: source/paper.txt#betas@L957-L963
DISPOSITION: NODE def:betaL, def:betaR
REASON: beta_n^L, beta_n^R anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L963:mating-remark
KIND: claim
SOURCE: source/paper.txt#mating-remark@L963-L966
DISPOSITION: EXCLUDED
REASON: exposition: beta^L and beta^R form infinite trees, the KMSW procedure as a mating of trees; no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L967:simple-path
KIND: claim
SOURCE: source/paper.txt#simple-path@L967-L969
DISPOSITION: NODE lem:2.13#simple-path
REASON: beta_n^L, lambda_n, beta_n^R form an infinite directed simple path
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L986:boundary-naming
KIND: claim
SOURCE: source/paper.txt#boundary-naming@L986-L987
DISPOSITION: NODE lem:2.13.boundaries, lem:2.13.submap
REASON: naming of the boundary of M_{n,infinity}; E-cand-3: should read {lambda_n} union beta_n^R (resp. beta_n^L)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1048:dual-intro
KIND: claim
SOURCE: source/paper.txt#dual-intro@L1048-L1050
DISPOSITION: EXCLUDED
REASON: introductory sentence of the reflection symmetry
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1063:dual-equivalences
KIND: claim
SOURCE: source/paper.txt#dual-equivalences@L1063-L1067
DISPOSITION: NODE claim:2.13#dual-properties
REASON: duality compatible with (1.8) and assumptions; verbatim statements for the dual weights
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1105:fix-phi
KIND: claim
SOURCE: source/paper.txt#fix-phi@L1105-L1110
DISPOSITION: NODE lem:2.14, def:LocalMap.mirror
REASON: convention fixing phi as a reflection; consumed through lem:2.14 and the mirror
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1112:lem2.15-intro
KIND: claim
SOURCE: source/paper.txt#lem-2.15-intro@L1112-L1113
DISPOSITION: EXCLUDED
REASON: introductory sentence ("immediate from the infinite KMSW procedure")
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1168:geodesic-unique
KIND: claim
SOURCE: source/paper.txt#geodesic-unique@L1168-L1170
DISPOSITION: NODE def:2.16#unique-extreme
REASON: existence/uniqueness of the extreme geodesic ("it is clear")
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1171:notation-recall
KIND: claim
SOURCE: source/paper.txt#notation-recall@L1171-L1177
DISPOSITION: EXCLUDED
REASON: recalled notation (s(m), f_{a,b}(m), weights); definitions are those of Section 1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1200:wd
KIND: claim
SOURCE: source/paper.txt#def-2.17-wd@L1200-L1202
DISPOSITION: NODE def:2.17#finite-mass
REASON: well-definedness of the Boltzmann distribution (finite C_{l,r})
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1205:footnote-11
KIND: claim
SOURCE: source/paper.txt#footnote-11@L1205-L1206
DISPOSITION: NODE def:Weights.lawMLR, lem:2.19.leftmost, lem:2.19.rightmost
REASON: footnote 11: positive total weight is the real premise (AUTO-12, S2-P10); carried as hypothesis hC of the anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1238:lem2.18-note
KIND: claim
SOURCE: source/paper.txt#lem-2.18-note@L1238-L1240
DISPOSITION: NODE def:2.17#finite-mass
REASON: the map of Definition 2.17 is (2.16) with fixed left boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1267:geodesic-exists
KIND: claim
SOURCE: source/paper.txt#geodesic-exists@L1267-L1270
DISPOSITION: NODE def:2.16#unique-extreme
REASON: leftmost/rightmost geodesic from source to sink always exists
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1303:lem2.19-reflection-remark
KIND: claim
SOURCE: source/paper.txt#lem-2.19-remark@L1303-L1306
DISPOSITION: NODE lem:2.19#rightmost-mirror
REASON: given the leftmost case the rightmost case follows from reflection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3147:cone-notation
KIND: claim
SOURCE: source/paper.txt#cone-notation@L3147-L3152
DISPOSITION: NODE eq:A.1, eq:A.2
REASON: cone K = R^2_{>0}, notation S(n), exit times
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3144:A-intro
KIND: heading
SOURCE: source/paper.txt#A-intro@L3144-L3146
DISPOSITION: EXCLUDED
REASON: Appendix A heading and introductory sentence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3197:A4-path
KIND: claim
SOURCE: source/paper.txt#A4-path@L3197-L3220
DISPOSITION: NODE lem:A.1#path-A4, lem:A.1#cone-containment, eq:A.4
REASON: construction of the path proving (A.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3221:A5-path
KIND: claim
SOURCE: source/paper.txt#A5-path@L3221-L3249
DISPOSITION: NODE lem:A.1#path-A5, eq:A.7, eq:A.8, eq:A.9
REASON: five-part path for (A.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3250:A5-cheap-parts
KIND: claim
SOURCE: source/paper.txt#A5-cheap@L3250-L3250
DISPOSITION: NODE lem:A.1#cheap-parts
REASON: probability of parts 1,2,4,5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3251:A5-part3
KIND: claim
SOURCE: source/paper.txt#A5-part3@L3251-L3254
DISPOSITION: NODE lem:A.1#part3-lower, lem:A.1#sublattice-period, lem:A.1#route-sto67, lem:A.1#A5-route-truncation, lem:A.1#truncation-drift, lem:A.1#no-excursion, lem:A.1#pigeonhole-mass, lem:A.1#exact-connector, lem:A.1#truncated-transfer
REASON: probability of part 3 via [Sto67] and its re-route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3254:A5-exit
KIND: claim
SOURCE: source/paper.txt#A5-exit@L3254-L3256
DISPOSITION: NODE lem:A.1#exit-only-in-3, lem:A.1#exit-prob
REASON: exit only in part 3, with probability o(1/n)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3288:A-distance
KIND: claim
SOURCE: source/paper.txt#A-distance@L3288-L3291
DISPOSITION: NODE lem:A.1#distance-to-boundary
REASON: landing point far from the boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3325:walk-local-limit
KIND: claim
SOURCE: source/paper.txt#walk-local-limit@L3325-L3335
DISPOSITION: NODE prop:2.11#walk-local-limit, prop:2.11#route-dz10, prop:2.11#route-hoeffding, prop:2.11#hoeffding-blocks, prop:2.11#truncation-tail, prop:2.11#conditioned-window-law, ext:hoeffding
REASON: local limit of the walks (two routes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3336:locality
KIND: claim
SOURCE: source/paper.txt#locality@L3336-L3345
DISPOSITION: NODE prop:2.11#locality, prop:2.11#route-ghs-locality, prop:2.11#route-direct-locality, prop:2.11#locality-finite-window, prop:2.11#interior-ball-window, prop:2.11#finite-degree
REASON: locality of the ball (two routes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L3342:combine
KIND: claim
SOURCE: source/paper.txt#combine@L3342-L3345
DISPOSITION: NODE prop:2.11#maps-local-limit, prop:2.11#limit-law
REASON: combining the walk and map local limits
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L927:local-topology
KIND: claim
SOURCE: source/paper.txt#local-topology@L927-L928
DISPOSITION: NODE def:LocalMap, def:Weights.lawMnRooted
REASON: the Benjamini-Schramm local topology and the law of M_n rooted at a uniformly chosen edge (statement of the second part)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L930:plane-law
KIND: claim
SOURCE: source/paper.txt#plane-law@L930-L933
DISPOSITION: NODE def:Weights.IsPlaneLaw, prop:2.11#limit-law
REASON: the limit law is the law of the infinite KMSW image of the bi-infinite walk, independent of l, r, {n_k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.14
KIND: display
SOURCE: source/paper.txt#eq-2.14@L1183-L1198
DISPOSITION: NODE def:Weights.lawMLR, def:2.17#finite-mass
REASON: display (2.14), the Boltzmann law of Definition 2.17 with c and the normalizing constant C_{l,r}, split across lines in the transcript
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: cov:ext:doob-lp-maximal
KIND: citation
SOURCE: source/paper.txt#lem-3.12@L1839-L1845
DISPOSITION: NODE ext:doob-lp-maximal
REASON: standard result (Doob's maximal inequality, weak-type form lambda P[max M_j >= lambda] <= E[M_n] for a non-negative submartingale) invoked by the adopted route of Lemma 3.12 (Step 2); external leaf (AUTO-17: no longer used in Appendix A)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-verifier/sonnet

## Report

**Extractor:** extractor-B/sonnet. **Slice B.**

**Source ranges read.** `source/paper.txt` L842-L1368 and L3144-L3345 in full; PDF pp. 49-50 (Appendix A formulas (A.1)-(A.9)) checked against the transcript (they agree); the transcript was otherwise clear for (2.10)-(2.21) and (A.10)-(A.15), so the other PDF pages were not opened. Also read: `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/EXTRACTOR_BRIEF.md`, `graph/INVENTORY.md`, `graph/anchor-table.md`, `review/source-audit/S2.md`, `graph/packets/slice-A.md` (node IDs, statement fields of cross-slice targets), and `source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex` (Prop 3.16 = prop:BS with proof, L1795-1816; Lemma 3.13 = lem:regular, L1758-1771, and its context). Frozen anchor files read (docstring and statement only): the 11 theorem anchors and 17 definition anchors of slice B.

**Counts.**
- 147 nodes: 28 frozen anchors (11 theorem roots, 17 definition anchors), 10 externals, 8 routes, 73 steps, 22 displays, 1 lemma, 2 claims, 3 other definitions (not counting the 17 anchors).
- 428 `EDGE:` lines (DEPS plus ROUTES), of which 129 go to slice-A IDs.
- Coverage: 111 items, of which 86 map to nodes and 25 are EXCLUDED (70 mechanical inventory items plus 41 added items `inv:Lnnn:slug`).
- Internal checks run (not the official linter): every DEPS/ROUTES target resolves (own node or slice-A node), every route has a matching owner, no cycles, every node reaches one of the 11 slice-B roots, every inventory item of slice B has exactly one disposition, every node is covered.

**Cross-slice edges (to canonical IDs I do not own).** asm:weights (19), cor:2.6 (3), cor:2.6#face-count (1), def:1.2.facetype (3), def:1.2.lrpaths (3), def:1.4#geometric (1), def:2.1 (2), def:2.2 (2), def:ConeWalk (1), def:IsBipolar (5), def:KReps (1), def:KState.step (13), def:M0inf (1), def:Mnlr (7), def:Step (1), def:Weights (1), def:Weights.lawMn (2), def:Weights.lawN (1), def:Weights.lawZ (9), def:Weights.nu (14), def:XDPKind.dist (5), def:coneEvent (5), def:runSteps (6), eq:1.9 (6), eq:2.5 (1), eq:2.6 (1), lem:2.7 (9), lem:2.8 (5), thm:2.5 (1). Includes the inbound edges slice A expects: `lem:2.13.submap -> def:1.4#geometric, def:1.2.lrpaths, def:M0inf`; `def:Vtx -> lem:2.8`; `lem:2.18 -> lem:2.7, lem:2.8, cor:2.6`; `prop:2.11#shift-rooting -> cor:2.6`; `lem:2.14#probability-transfer -> cor:2.6`; `lem:2.18#bijection-both-ways -> thm:2.5`. No edge from def:Vtx or def:HalfPlane to slice-A nodes (slice A has A -> B edges to `def:Vtx` and `def:HalfPlane`, not the reverse). Note that slice A has no node literally named `def:2.3`; I used `def:KState.step` and `def:runSteps` for Definition 2.3.

**Alternate routes.** Owner -> routes: `prop:2.11#walk-local-limit` -> `prop:2.11#route-dz10` (paper, [DZ10]) / `prop:2.11#route-hoeffding` (AUTO-11); `prop:2.11#locality` -> `prop:2.11#route-ghs-locality` (paper, [GHS20, Lemma 3.13] verbatim) / `prop:2.11#route-direct-locality` (AUTO-11); `lem:A.1#A5-assembly` -> `lem:A.1#A5-route-paper` (paper) / `lem:A.1#A5-route-truncation` (AUTO-11; placement AUTO-17, orchestrator). The first statement of Prop 2.11 and the sub-exponential bound have one route only.

**SOURCE_GAP nodes (17).** def:2.9#forward-union, def:2.9#identification, eq:2.10, rem:2.10#finite-degree, prop:2.11#acyclic, prop:2.11#finite-degree, prop:2.11#no-sink-no-source, lem:2.13#right-contradiction, lem:2.13#left-contradiction, prop:2.11#rate-function-zero, prop:2.11#locality-finite-window, def:2.16#unique-extreme, lem:2.18#tau-finite, lem:2.19#geodesic-prefix, lem:2.19#cut-pieces-in-classes, lem:2.19#glue-in-class, lem:A.1#sublattice-period. Audit-derived: `def:2.9#forward-union` and `def:2.9#identification` (S2-P2), `eq:2.10` (S2-P3(i), (2.10) unproved), `rem:2.10#finite-degree` (S2-P3(iv)), `lem:2.13#right-contradiction` and `#left-contradiction` (S2-P3(iii)), `prop:2.11#no-sink-no-source` (S2-Q1), `prop:2.11#finite-degree` and `prop:2.11#locality-finite-window` (S2-P6), `def:2.16#unique-extreme` (S2-P9), `lem:2.18#tau-finite` (S2-P11), `lem:2.19#geodesic-prefix`, `#cut-pieces-in-classes`, `#glue-in-class` (S2-P12), `lem:A.1#sublattice-period` (S2-P13(c)). Extractor-level: `prop:2.11#acyclic`, `prop:2.11#rate-function-zero` ("not hard to prove").

**New `ext:` IDs.** ext:bg25-def3.8, ext:rw-oscillation, ext:hoeffding, ext:marcinkiewicz-zygmund, ext:doob-lp-maximal. Owned from the spec table (first cited here): ext:sto67-llt, ext:ros70, ext:dz10-ldp, ext:ghs20-lem3.13, ext:ghs20-prop3.16. `ext:ghs20-prop3.16` is a template only (see uncertainty 3).

**Added coverage items** (beyond the mechanical inventory): Remark 2.10 claims, (2.10) consequences, the "no sink and no source" claim, conventions L947-956 (including the Def 1.4 equivalence sentence), the betas, the simple-path claim, the boundary naming (E-cand-3), the dual-weight equivalences, the fixing of phi, the geodesic existence/uniqueness claims, well-definedness of Def 2.17, footnote 11 (AUTO-12), proof paragraphs of Lemma A.1 and of Prop 2.11, and the local-topology/plane-law sentences.

**Uncertainty list.**
1. Anchor-table ranges for `def:LocalMap` (L927) and `def:Weights.lawMnRooted` (L918-935) are loose; I used the table ranges as STATEMENT_SOURCE. `def:stage`, `def:HalfPlane`, `def:Vtx` have overlapping ranges within Def 2.9; the three step nodes (`def:2.9#forward-union`, `#identification`, `#biinfinite-union`) split the definition text.
2. I model `claim:2.13#dual-properties` as depending on `prop:2.11.exists`, `prop:2.11.limit`, `lem:2.13.boundaries`, `lem:2.13.submap` (the "hold verbatim for Omega*" sentence), and have lem:2.14, lem:2.15.left, lem:2.19.rightmost consume it. In the Lean anchors Omega* is just another `Weights`, so these are instantiation edges; the orchestrator may prefer to drop the four prerequisite edges. No cycle results.
3. `ext:ghs20-prop3.16` is cited by the assembly step `prop:2.11#maps-local-limit` and by the root `prop:2.11.limit` as a template ("a similar argument as that of [GHS20, Proposition 3.16]"); it is not a usable premise (uniform case). The orchestrator may remove these two edges; then `ext:ghs20-prop3.16` would be an unreachable external, so it would need an exclusion (template-only).
4. `lem:2.18 -> lem:2.7, lem:2.8` are indirect (through `thm:2.5`/`cor:2.6`) and were requested by slice A; the proof of Lemma 2.18 itself cites only the proof of Corollary 2.6.
5. `prop:2.11.exists` is not a dependency of `prop:2.11.limit`: the frozen second statement carries the decay bound as a hypothesis (admissible triples, S2-P4), so the proof uses the bound as an assumption. The paper-route node `prop:2.11#route-dz10` therefore has no edge to `prop:2.11.exists`.
6. Steps `prop:2.11#hoeffding-blocks`, `#truncation-tail`, `#conditioned-window-law`, `lem:A.1#pigeonhole-mass`, `#connector-path`, `#loop-padding` are not source passages: they are the top-level inputs of the AUTO-11 re-routes (S2-P5, S2-P13(e)), recorded in NOTE.
7. `lem:2.19.rightmost` anchor uses `leftPartOfRightmost?` / `rightPartOfRightmost?`, which are not graph anchors; I have no definition nodes for them (not in the anchor table), and the rightmost case depends on the reflection step.
8. `eq:2.10`: the paper gives no proof; I introduced `ext:rw-oscillation` as the standard fact and marked SOURCE_GAP. `ext:hewitt-savage` (spec table) is not used.
9. Existence of the paths beta_n^L, beta_n^R (the `isSome` conjunct, AUTO-14) is attributed to `lem:2.13.boundaries` ("for all k, beta_n^L(k) exists") and cited from `lem:2.15.right`; the definition anchors `def:betaL`, `def:betaR` carry `Option` values.
10. Coverage KINDs: inventory `remark` mapped to `claim`, `figure` to `heading`; `inv:proposition:3.16` (a citation fragment of [GHS20, Proposition 3.16]) is coverage KIND `citation`.

**Confirmations.** No Lean evidence was sought: no implementation, Internal, Infrastructure or plans file was read; no proof body, axiom or status was inspected (the frozen anchor files were read for docstrings and statements only; their `by sorry` stubs were not examined); no Lean was run; no subagents were spawned. No anchor ABI was edited or inferred: all `FROZEN_*` fields, contract IDs and versions were copied programmatically from `graph/anchor-table.md`. The only file written is `graph/packets/slice-B.md`; no other file was changed or committed (the generator scripts live in the session scratchpad).

