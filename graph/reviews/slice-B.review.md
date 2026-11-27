# Slice B topology review

REVIEWER: reviewer-B/sonnet
SCOPE: slice B (paper.txt L842-L1368 = Sections 2.2 and 2.3; Appendix A L3144-L3345; secondary passages assigned to B: [GHS20] Prop 3.16 / Lemma 3.13 only as externals ext:ghs20-prop3.16, ext:ghs20-lem3.13, whose statements are cited but not re-derived). Records reviewed: the 147 nodes of DEPGRAPH.md and the 111 items of DEPGRAPH_COVERAGE.md whose EXTRACTOR is `extractor-B/sonnet`, including the AUTO-16 merge changes (normalized `@Ln-Ln` locators). Slice A (reviewed) and slices C-E records were read as context only.
SPANS RE-READ: paper.txt L842-L1368 and L3144-L3345 in full (line numbers of every locator re-checked against `awk` numbering; formulas of (A.1)-(A.6) checked in busemann.pdf p.49); L918-L933 and L947-L987 twice; source/audit S2.md (P1-P13, Q1-Q3) in full; ERRATA.md R1-R4, AUTO-1-AUTO-16, E-cand-1-4; EXTRACTION_SPEC.md; graph/anchor-table.md and the frozen statements of lemma_2_19_rightmost.lean and Geodesic/IsLeftmostGeodesic.lean (statement only); neighbouring records referenced by B edges (def:1.2.lrpaths, def:M0inf, def:1.4#geometric, eq:1.9, def:Weights.nu, cor:2.6 and its displays, lem:2.7, lem:2.8, def:2.1, def:2.2, thm:2.5, def:KReps, def:ConeWalk).
MECHANICAL CHECKS (script over the merged DEPGRAPH.md and DEPGRAPH_COVERAGE.md): all 28 slice-B FROZEN_* fields and CONTRACT_ID/VERSION equal graph/anchor-table.md (11 theorem roots and 17 definition anchors owned by B); no non-anchor has FROZEN_* values; DEPS/ROUTES and EDGE lines match one-to-one in every B node; no dangling IDs; every B node reaches a root; no cycle in the merged graph (also none after the proposed fixes: the new edges point to nodes with no path back); all 147 B nodes occur in at least one coverage disposition and every NODE named by a B item exists; all 70 slice-B items of graph/inventory.json are present in the B coverage records, the 41 extra items are extractor additions.
TALLY: nodes 114 PASS / 33 FAIL (147); coverage items 106 PASS / 5 FAIL (111); 34 fixes (F1-F34, one of them the new node rem:2.10#half-plane-backward) plus 5 coverage item fixes and one new item.

Rulings and notes (no fix required):
(a) ext:ghs20-prop3.16: its only consumers are template relations (L934 "standard generalization", L3311 "similar argument as [GHS20, Prop 3.16]"), not invocations, and the extractor's own NOTE says the premises are discharged by the other DEPS. I keep the single edge from prop:2.11#maps-local-limit (the spec table lists the node as canonical, and without it the node would feed no root) and remove the duplicate edge from the root prop:2.11.limit (the fix for prop:2.11.limit). If the orchestrator prefers to treat it like the BG25 Lemma 3.15 template (inv:cite:L1155:BG25, EXCLUDED as attribution), the node, both edges and the items inv:cite:L934:GHS20 and inv:proposition:3.16 should all go together.
(b) def:IsLeftmostGeodesic / def:IsRightmostGeodesic restrict Definition 2.16 (arbitrary x, y in a finite acyclic map) to source-to-sink in a bipolar map; this is the S2-P9 reading kept by R4 (the author approved the statement surface), so the restricted fields PASS; only the EDGE locator is wrong.
(c) The routes of Appendix A (Rosenthal -> Marcinkiewicz-Zygmund + Doob; [Sto67] -> pigeonhole + connector) are not statement-preserving at node level (fixes for eq:A.10#route-mz-doob, lem:A.1#route-pigeonhole, lem:A.1#part3-lower); the [DZ10] -> Hoeffding re-route keeps the statement and PASSes.
(d) Typos are read as corrected: E-cand-2 (n_k^{-alpha}, L1076) in lem:2.14#choose-sequence, E-cand-3 (L987) in lem:2.13.boundaries/submap; both PASS. The slice-A F5 edge (def:1.2.lrpaths -> prop:2.11#no-sink-no-source) creates no cycle with the B nodes lem:2.13.submap -> def:1.2.lrpaths.

## 1. Node verdicts

FAIL def:2.9#forward-union: EDGE locators to def:stage and def:KState.step cite L855-L858 (the sentence that the procedure is defined for Z : Z>=n -> Z^2), but the stage (m_{n,j}, lambda_j) is defined at L859-L861; the EDGE to def:2.2 cites L861-L862 although the missing-edge promotion rule is at L862-L866 (Fix F1)
FAIL def:2.9#identification: DEP lem:2.8 is unnecessary: the identification of edges across starting times (S2-P2(b)) is positional (face by face) and does not use the endpoint criterion (2.8), which concerns vertices (def:Vtx already depends on it); PROOF_SOURCE L868-L876 omits L864-L866, the sentence "if a missing edge ... is identified with a non-missing edge ... The same rule applies in the remainder" that invokes the identification (Fix F2)
PASS def:2.9#biinfinite-union
PASS def:2.9
FAIL def:stage: STATEMENT_SOURCE/PROOF_SOURCE L847-L856 (copied from the frozen docstring) covers the section introduction L847-L853 and misses the sentence that defines the stage, L859-L861 ("for each j >= n, we let (m_{n,j}, lambda_j) be the finite map ... built from Z|[n,j]"); the two EDGE locators L855-L858 point at the wrong sentence (Fix F3)
PASS def:HalfPlane
PASS def:Vtx
PASS eq:2.10
PASS rem:2.10#lower-boundaries
PASS rem:2.10#upper-boundaries-vanish
PASS rem:2.10#finite-degree
FAIL rem:2.10#half-plane: the backward claim (m_{-infinity,n}, L902-L904) is merged into the forward node, but no DEP addresses the stages m_{j,n}: the forward DEPS (lower boundaries, forward finite degree) say nothing about the upper-right/upper-left boundaries of m_{j,n}, which need Lemma 2.7(1),(3),(4) and (2.10) for L(-n), R(-n); a Lean worker could prove only the forward half. Split the backward claim into its own step (Fix new rem:2.10#half-plane-backward); the forward node then loses its EDGE to def:2.9#identification (Fix F4)
FAIL rem:2.10#whole-plane: the gluing of m_{0,infinity} and m_{-infinity,0} needs both half-plane claims; after the split of rem:2.10#half-plane the backward half is a separate DEP (the edge to rem:2.10#half-plane alone supplies only m_{n,infinity}) (Fix F6)
PASS prop:2.11#acyclic
PASS prop:2.11#finite-degree
PASS prop:2.11#locally-planar-infinite
PASS prop:2.11#no-sink-no-source
PASS def:2.11#conventions
PASS def:2.11#edge-enumeration
PASS lem:2.13#simple-path
FAIL def:betaL: existence of the leftmost directed path from -infinity to lambda_n^- (every vertex must have an incoming edge) is the bridge prop:2.11#no-sink-no-source, not a DEP (same defect as slice-A F5 for def:1.2.lrpaths, which only covers n = 0) (Fix F7)
FAIL def:betaR: existence of the rightmost directed path from lambda_n^+ to infinity (every vertex must have an outgoing edge) is the bridge prop:2.11#no-sink-no-source, not a DEP (same defect as def:betaL) (Fix F8)
PASS lem:2.13#monotone-sequences
PASS lem:2.13#right-contradiction
FAIL lem:2.13#right-induction: L1001-L1003 pass from "these sets increase to an infinite set" to "one edge e with e^- = beta_n^R(k)^+ lies in the upper-right boundary for all large j"; this needs the boundaries to be nested directed paths from lambda_n^+ (each an initial segment of the next), which Lemma 2.7(3) (monotone sets) does not give and the paper does not state; a bridge hidden without SOURCE_GAP (Fix F9)
PASS lem:2.13#left-contradiction
FAIL lem:2.13#left-induction: same hidden bridge as lem:2.13#right-induction at L1017-L1020 (increasing sets that become infinite yield one stable edge e with e^+ = beta_n^L(k)^-; nestedness of the lower-left boundary paths is not stated) (Fix F10)
PASS lem:2.13#edge-identification
PASS eq:2.11
PASS lem:2.13.boundaries
FAIL lem:2.13#no-crossing: (2.11) controls only the lower-left and lower-right boundaries of M_{n,j} (resp. the upper-left and upper-right boundaries of M_{-j,n}); the sentence "any segment of the boundary of M_{n,j} does not cross the path" (L1037-L1038) also concerns the upper-left and upper-right boundaries of M_{n,j} (resp. lower boundaries of M_{-j,n}), for which no argument is given; hidden bridge without SOURCE_GAP (Fix F11)
PASS lem:2.13#exhaustion
PASS lem:2.13.submap
PASS ext:bg25-def3.8
PASS def:LocalMap
PASS def:LocalMap.mirror
FAIL def:Weights.IsPlaneLaw: STATEMENT_SOURCE/PROOF_SOURCE L868-L876 is the bi-infinite union paragraph of Definition 2.9; the law of the walk-built (M_{-infinity,infinity}, lambda_0) is asserted at L930-L933; the EDGE to def:2.11#conventions cites L868-L876 although the consumer's use (the root lambda_0 of the law) is at L930-L933 (Fix F12)
PASS def:Weights.lawMnRooted
PASS def:Weights.dual
PASS eq:2.13
FAIL claim:2.13#dual-properties: the claim says Proposition 2.11 (all of it) and Lemma 2.13 hold verbatim for Omega*, nu*; the DEPS cover the first two statements of Proposition 2.11 but not the third (prop:2.11.limit_properties: infinite bipolar map without sink/source), which the proof of Lemma 2.15 (leftmost) and Lemma 2.14 consume for Omega* (Fix F13)
PASS eq:A.1
PASS eq:A.2
FAIL eq:A.3: the printed (A.3) D_n(x) = {y : P[x+S(n)=y] > 0} contains no exit time, so the DEP on eq:A.2 is not used by the source display (the cone constraint is a repair of (A.4)/(A.5), consumed by eq:A.4 and lem:A.1#path-A4) (Fix F14)
PASS prop:2.11#exists-identification
PASS prop:2.11.exists
FAIL eq:A.15: STATEMENT_SOURCE/PROOF_SOURCE L3312-L3318 stops before the line that carries the defining formula (j |-> Znk(j+U) - Znk(U), L3319) (Fix F15)
PASS prop:2.11#shift-rooting
PASS prop:2.11#walk-local-limit
PASS prop:2.11#rate-function-zero
PASS prop:2.11#route-dz10
PASS prop:2.11#hoeffding-blocks
PASS prop:2.11#truncation-tail
PASS prop:2.11#conditioned-window-law
PASS prop:2.11#route-hoeffding
PASS prop:2.11#ghs-coordinate-exchange
PASS prop:2.11#locality-finite-window
PASS prop:2.11#interior-ball-window
PASS prop:2.11#route-ghs-locality
PASS prop:2.11#route-direct-locality
PASS prop:2.11#locality
PASS prop:2.11#maps-local-limit
PASS prop:2.11#limit-law
PASS prop:2.11.limit_properties
FAIL prop:2.11.limit: STATEMENT_SOURCE L927-L933 starts mid-sentence and omits the premises "for any aforementioned l, r and sequence {n_k}" (L925-L927); the direct EDGE to ext:ghs20-prop3.16 is a duplicate (transitive through prop:2.11#maps-local-limit, which already carries the template edge; the extractor's own note proposes dropping it) (Fix F16)
PASS ext:ghs20-prop3.16
PASS ext:ghs20-lem3.13
PASS lem:2.14#choose-sequence
PASS lem:2.14#finite-reflection
PASS lem:2.14#mirror-continuous
PASS lem:2.14#probability-transfer
PASS lem:2.14#uniqueness-conclusion
PASS lem:2.14
PASS lem:2.15#vertex-representatives
PASS lem:2.15#boundary-is-path
PASS lem:2.15#finite-difference
PASS lem:2.15#merge
PASS lem:2.15.right
FAIL lem:2.15#mirror-paths: STATEMENT_SOURCE/PROOF_SOURCE L1131-L1138 stops before L1138-L1140, the sentence that identifies phi of the rightmost paths with the leftmost paths of M_{-infinity,infinity} and concludes the merging (the core of the step) (Fix F17)
FAIL lem:2.15.left: PROOF_SOURCE L1131-L1138 omits L1139-L1140 (the conclusion that the two leftmost paths merge) (Fix F18)
FAIL def:IsLeftmostGeodesic: EDGE to def:IsBipolar cites L1159-L1160, which says only "finite planar map equipped with an acyclic orientation" (arbitrary x, y); the bipolar/source-to-sink reading (R4, S2-P9) is used where the source speaks of bipolar maps, L1267-L1270 (Fix F19)
FAIL def:IsRightmostGeodesic: same as def:IsLeftmostGeodesic: the EDGE to def:IsBipolar cites L1159-L1160 instead of L1267-L1270 (Fix F20)
PASS def:2.16#unique-extreme
FAIL def:2.17#finite-mass: TITLE says "finite and positive", but positivity is the footnote-11 premise (AUTO-12), not something the source proves here; SOURCE_CONCLUSION correctly states finiteness only (Fix F21)
FAIL def:Weights.lawMLR: SOURCE_HYPOTHESES quote footnotes 10 and 11 and the normalizing constant, but STATEMENT_SOURCE/PROOF_SOURCE L1179-L1197 cover neither the footnotes (L1202-L1205) nor the line "and C_{l,r} > 0 is a normalizing constant" (L1198) (Fix F22)
PASS def:tauR
PASS def:eventR
FAIL lem:2.18#tau-finite: the conclusion uses that R decreases only by steps -1 (so tau_r < infinity from eq:2.10) and nu(1,-1) = c > 0 (C_r >= c^r), i.e. def:Step and def:Weights.nu, neither of which is a DEP; STATEMENT_SOURCE/PROOF_SOURCE L1211-L1226 miss L1236 where "C_r = P[E(r)] in (0,1)" is asserted (Fix F23)
PASS lem:2.18#walk-set-equality
PASS lem:2.18#length-size
PASS lem:2.18#bijection-both-ways
PASS eq:2.17
PASS eq:2.18
FAIL lem:2.18: STATEMENT_SOURCE L1211-L1226 (copied from the frozen docstring) ends inside the display (2.16) and omits L1227-L1236, which carry the conclusion (2.16) and "C_r = P[E(r)] in (0,1)"; the DEPS lem:2.7 and lem:2.8 are indirect (through thm:2.5/cor:2.6, as the node's own NOTE admits) and L1241 does not use them (Fix F24)
PASS lem:2.19#classes
PASS lem:2.19#geodesic-prefix
PASS lem:2.19#cut-pieces-in-classes
PASS lem:2.19#glue-in-class
PASS lem:2.19#Phi
PASS eq:2.19
PASS eq:2.20
PASS eq:2.21
PASS lem:2.19#parts-defined
PASS def:leftPart_opt
PASS def:rightPart_opt
PASS lem:2.19#factorization
PASS lem:2.19.leftmost
FAIL lem:2.19#rightmost-mirror: conditional premise not discharged: the leftmost case is applied to the Omega*-map with boundary lengths (r,l), which needs the footnote-11 premise (positive total weight of M_{r,l} under Omega*, AUTO-12) there; it follows from the premise for (l,r) by the reflection of finite maps (C_{l,r}(Omega) = C_{r,l}(Omega*)), which the paper does not state; no SOURCE_GAP records it (Fix F25)
FAIL lem:2.19.rightmost: STATEMENT_SOURCE and the EDGE locators cite L1283-L1285, which is the graphic of Figure 4; the rightmost sentence is L1278-L1279 ("In addition, the same result holds verbatim if P is the rightmost XDP geodesic") and the statement it refers to is L1272-L1279; DEP def:XDPKind.dist is missing although the conclusion is conditioning on |P| = XDP distance (the leftmost node has it) (Fix F26)
PASS ext:sto67-llt
PASS ext:ros70
PASS ext:dz10-ldp
PASS ext:hoeffding
PASS ext:marcinkiewicz-zygmund
PASS ext:doob-lp-maximal
PASS ext:rw-oscillation
PASS lem:A.1#bundles
PASS eq:A.6
PASS lem:A.1#cone-containment
PASS lem:A.1#path-A4
FAIL eq:A.4: the node reads (A.4) "as proved, with the cone constraint tau_(1,r) > n", so it consumes eq:A.2 (the exit time), which the printed (A.3) does not; DEP eq:A.2 is missing (Fix F27)
FAIL eq:A.7: STATEMENT_SOURCE/PROOF_SOURCE L3226-L3232 starts inside part 1 of the path (L3225-L3226); (A.7) is the step count of part 2, L3228-L3232 (Fix F28)
FAIL eq:A.8: STATEMENT_SOURCE/PROOF_SOURCE L3233-L3237 runs into the start of part 3 (L3236-L3237); (A.8) is the landing point at L3233-L3235 (Fix F29)
FAIL eq:A.9: STATEMENT_SOURCE/PROOF_SOURCE L3238-L3246 starts in the text of part 3 (L3237-L3239); (A.9) is the step count of part 4, L3241-L3246 (Fix F30)
PASS lem:A.1#path-A5
PASS lem:A.1#cheap-parts
PASS lem:A.1#sublattice-period
PASS lem:A.1#pigeonhole-mass
PASS lem:A.1#connector-path
PASS lem:A.1#loop-padding
PASS lem:A.1#route-sto67
FAIL lem:A.1#route-pigeonhole: the re-route does not prove the owner's conclusion: pigeonhole plus connector gives (c/n) exp(-C sqrt(n)) for the return, not C/n, and the o(1/n) exit probability of lem:A.1#exit-prob cannot be subtracted afterwards from a quantity of order exp(-C sqrt(n))/n; the exit bound has to be used inside the route, on the i'-step pigeonhole piece (S2-P13(e): (A.13)-(A.14) subtract o(1/i) before the connector), so lem:A.1#exit-prob is a missing DEP of the route (Fix F31)
FAIL lem:A.1#part3-lower: SOURCE_CONCLUSION (probability at least C n^{-1}) is the paper route's output; the AUTO-11 route yields only c n^{-1} exp(-C sqrt(n)) and enforces the cone itself, so lem:A.1#A5-assembly cannot uniformly subtract lem:A.1#exit-prob afterwards; the NOTE's claim that the c/n factor is simply absorbed hides this (Fix F32)
PASS eq:A.10
PASS eq:A.10#route-ros70
FAIL eq:A.10#route-mz-doob: the route is declared "as the owner" in SOURCE_CONCLUSION, but its own TITLE/NOTE say it proves only the weaker E max <= C i^{(2+eta)/2} E abs(L)^{2+eta}; since (E L^2)^{(2+eta)/2} <= E abs(L)^{2+eta} (Jensen) this does not imply (A.10) as printed; the OR structure silently asserts equal strength (Fix F33)
PASS eq:A.11
PASS eq:A.12
PASS eq:A.13
PASS eq:A.14
PASS lem:A.1#exit-only-in-3
PASS lem:A.1#distance-to-boundary
PASS lem:A.1#exit-prob
PASS lem:A.1#A5-assembly
FAIL lem:A.1#small-n: the absorption of the finitely many small n into c1 via (A.4) is not in the source (L3221-L3223 only says "as long as n is sufficiently large so that k >= [n^alpha]"); S2-P13(b) records it as a bridge; node carries no SOURCE_GAP tag. (Also (A.4) as printed lacks the cone constraint, S2-P13(a).) (Fix F34)
PASS eq:A.5
PASS lem:A.1

## 2. Coverage verdicts

PASS inv:heading:L842
PASS inv:definition:2.9
FAIL inv:remark:2.10: DISPOSITION lacks the node rem:2.10#half-plane-backward introduced by the split of the half-plane claim (Fix new rem:2.10#half-plane-backward) (Fix F35)
PASS inv:eq:2.10
PASS inv:proposition:2.11
PASS inv:cite:L928:BG25
PASS inv:cite:L934:GHS20
PASS inv:cite:L939:She16
PASS inv:remark:2.12
PASS inv:cite:L943:BG25
PASS inv:cite:L966:KMSW19
PASS inv:eq:2.11
PASS inv:proof:L989
PASS inv:eq:2.12
PASS inv:eq:2.13
PASS inv:lemma:2.14
PASS inv:proof:L1071
PASS inv:lemma:2.15
FAIL inv:proof:L1120: SOURCE range L1120-L1138 stops before L1139-L1140, the last sentences of the proof of Lemma 2.15 (merging of the leftmost paths) (Fix F36)
PASS inv:heading:L1146
PASS inv:cite:L1154:BG25
PASS inv:cite:L1155:BG25
PASS inv:definition:2.16
PASS inv:definition:2.17
PASS inv:cite:L1203:KMSW19
FAIL inv:lemma:2.18: SOURCE range L1211-L1226 ends inside the display (2.16); the statement of Lemma 2.18 runs to L1236 ("C_r = P[E(r)] in (0,1)") (Fix F37)
PASS inv:eq:2.15
PASS inv:eq:2.16
PASS inv:proof:L1241
PASS inv:eq:2.17
PASS inv:eq:2.18
FAIL inv:lemma:2.19: SOURCE range L1272-L1285 includes the graphic of Figure 4 (L1281-L1300); the statement of Lemma 2.19 is L1272-L1279 (Fix F38)
PASS inv:figure:4
PASS inv:cite:L1303:BG25
PASS inv:cite:L1304:BG25
PASS inv:proof:L1308
PASS inv:eq:2.19
PASS inv:eq:2.20
PASS inv:eq:2.21
PASS inv:eq:A.1
PASS inv:eq:A.2
PASS inv:eq:A.3
PASS inv:lemma:A.1
PASS inv:eq:A.4
PASS inv:eq:A.5
PASS inv:proof:L3183
PASS inv:eq:A.6
PASS inv:eq:A.7
PASS inv:eq:A.8
PASS inv:eq:A.9
PASS inv:cite:L3251:Sto67
PASS inv:cite:L3258:Ros70
PASS inv:eq:A.10
PASS inv:eq:A.11
PASS inv:eq:A.12
PASS inv:eq:A.13
PASS inv:eq:A.14
PASS inv:remark:A.2
PASS inv:cite:L3293:DW15
PASS inv:cite:L3294:DW15
PASS inv:cite:L3297:DW15
PASS inv:cite:L3299:DW19
PASS inv:proof:L3302
PASS inv:proposition:3.16
PASS inv:eq:A.15
PASS inv:cite:L3329:She16
PASS inv:cite:L3331:DZ10
PASS inv:cite:L3334:DZ10
PASS inv:cite:L3336:GHS20
PASS inv:cite:L3338:GHS20
PASS inv:L890:rem2.10-lower
PASS inv:L894:rem2.10-upper
PASS inv:L896:rem2.10-degree
FAIL inv:L899:rem2.10-half-plane: DISPOSITION covers only the forward half after the split; the backward claim (L902-L904) is the new node rem:2.10#half-plane-backward (Fix F39)
PASS inv:L905:rem2.10-whole-plane
PASS inv:L908:rem2.10-boundary-paths
PASS inv:L927:prop2.11-planar-infinite
PASS inv:L929:prop2.11-sink-source
PASS inv:L934:prop2.11-proof-outline
PASS inv:L941:naming
PASS inv:L947:conventions
PASS inv:L953:edge-enumeration
PASS inv:L955:def1.4-equivalence
PASS inv:L957:betas
PASS inv:L963:mating-remark
PASS inv:L967:simple-path
PASS inv:L986:boundary-naming
PASS inv:L1048:dual-intro
PASS inv:L1063:dual-equivalences
PASS inv:L1105:fix-phi
PASS inv:L1112:lem2.15-intro
PASS inv:L1168:geodesic-unique
PASS inv:L1171:notation-recall
PASS inv:L1200:wd
PASS inv:L1205:footnote-11
PASS inv:L1238:lem2.18-note
PASS inv:L1267:geodesic-exists
PASS inv:L1303:lem2.19-reflection-remark
PASS inv:L3147:cone-notation
PASS inv:L3144:A-intro
PASS inv:L3197:A4-path
PASS inv:L3221:A5-path
PASS inv:L3250:A5-cheap-parts
PASS inv:L3251:A5-part3
PASS inv:L3254:A5-exit
PASS inv:L3288:A-distance
PASS inv:L3325:walk-local-limit
PASS inv:L3336:locality
PASS inv:L3342:combine
PASS inv:L927:local-topology
PASS inv:L930:plane-law

Missing item (no verdict line possible): the mechanical inventory misses the display (2.14) (EXTRACTION_SPEC.md section 7 asks to add such displays); see Fix F40 new inv:eq:2.14.

## 3. Fixes

Blocks that change only EDGE locators leave DEPS unchanged; blocks that change DEPS list the full EDGE set. All new or replaced EDGE text contains no pipe character other than the field separators.

### F1 def:2.9#forward-union
```text
EDGE: def:stage | source/paper.txt#def-2.9-forward@L859-L861 | the stages m_{n,j} are the finite KMSW maps of Z on [n,j]
EDGE: def:2.2 | source/paper.txt#def-2.9-forward@L862-L866 | missing-edge status and boundaries of the stages; a missing edge identified with a non-missing edge becomes non-missing
EDGE: def:KState.step | source/paper.txt#def-2.9-forward@L859-L861 | finite KMSW step of Definition 2.3 builds each stage
```

### F2 def:2.9#identification
Delete the EDGE line(s) to `lem:2.8`.
```text
PROOF_SOURCE: source/paper.txt#def-2.9-ident@L864-L876
DEPS: def:stage, def:KState.step
EDGE: def:stage | source/paper.txt#def-2.9-ident@L869-L872 | the maps being compared are stages
EDGE: def:KState.step | source/paper.txt#def-2.9-ident@L869-L872 | the face created at step t and its boundary paths come from Definition 2.3
```

### F3 def:stage
```text
STATEMENT_SOURCE: source/paper.txt#def-2.9@L854-L861
PROOF_SOURCE: source/paper.txt#def-2.9@L854-L861
EDGE: def:runSteps | source/paper.txt#def-2.9@L859-L861 | finite KMSW procedure applied to Z restricted to an interval
EDGE: def:KState.step | source/paper.txt#def-2.9@L859-L861 | the one-step map of Definition 2.3
```

### F4 rem:2.10#half-plane
Delete the EDGE line(s) to `def:2.9#identification`.
```text
TITLE: m_{n,infinity} is a half-plane infinite map with missing boundary edges
STATEMENT_SOURCE: source/paper.txt#rem-2.10-half@L899-L901
PROOF_SOURCE: source/paper.txt#rem-2.10-half@L899-L901
SOURCE_CONCLUSION: m_{n,infinity} is a half-plane infinite planar map with missing edges on its infinite lower-left boundary, whose boundary consists of the edges of the infinite lower-left boundary and of the infinite lower-right boundary
DEPS: rem:2.10#lower-boundaries, rem:2.10#finite-degree
EDGE: rem:2.10#lower-boundaries | source/paper.txt#rem-2.10-half@L899-L901 | the boundary of m_{n,infinity} consists of the infinite lower-left and lower-right boundaries
EDGE: rem:2.10#finite-degree | source/paper.txt#rem-2.10-half@L899-L901 | local finiteness and location of missing edges
NOTE: Remark 2.10 claim, forward half only; the backward half (L902-L904) is rem:2.10#half-plane-backward.
```

### F5 new rem:2.10#half-plane-backward
```text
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet (proposed record; orchestrator to merge)
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Similarly" paragraph of Remark 2.10, split from rem:2.10#half-plane (Fix F4); mirror of the forward claims, no SOURCE_GAP beyond those of its DEPS.
```

### F6 rem:2.10#whole-plane
```text
DEPS: rem:2.10#half-plane, rem:2.10#half-plane-backward, def:2.9#biinfinite-union, def:2.9#identification
EDGE: rem:2.10#half-plane | source/paper.txt#rem-2.10-whole@L905-L908 | the half-plane map m_{0,infinity} being glued
EDGE: rem:2.10#half-plane-backward | source/paper.txt#rem-2.10-whole@L905-L908 | the half-plane map m_{-infinity,0} being glued
EDGE: def:2.9#biinfinite-union | source/paper.txt#rem-2.10-whole@L905-L906 | whole-plane map as the union
EDGE: def:2.9#identification | source/paper.txt#rem-2.10-whole@L906-L908 | the gluing is the identification along the boundaries
```

### F7 def:betaL
```text
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx, prop:2.11#no-sink-no-source
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L959 | leftmost directed path from -infinity (slice A: beta_0^L)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L960 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L959 | vertices of the plane map
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#betas@L957-L959 | every vertex has an incoming edge, so the leftmost path from -infinity to lambda_n^- exists
```

### F8 def:betaR
```text
DEPS: def:1.2.lrpaths, def:2.11#edge-enumeration, def:Vtx, prop:2.11#no-sink-no-source
EDGE: def:1.2.lrpaths | source/paper.txt#betas@L957-L962 | rightmost directed path to infinity (slice A: beta_0^R)
EDGE: def:2.11#edge-enumeration | source/paper.txt#betas@L957-L962 | edges of M_{-infinity,infinity} are the lambda_t
EDGE: def:Vtx | source/paper.txt#betas@L957-L962 | vertices of the plane map
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#betas@L960-L962 | every vertex has an outgoing edge, so the rightmost path from lambda_n^+ to infinity exists
```

### F9 lem:2.13#right-induction
```text
NOTE: Induction on k; uses the vertex beta_n^R(k)^+ as a sink in all M_{-j,n}, j >= J(n,k). SOURCE_GAP: reviewer-B RB-1: the step at L1001-L1003 (the sets increase to an infinite set, hence one edge e with e^- = beta_n^R(k)^+ is in the boundary for all large j) uses that the boundaries are nested directed paths from lambda_n^+, i.e. each is an initial segment of the next; the paper states only the monotonicity of the sets (Lemma 2.7(3)).
```

### F10 lem:2.13#left-induction
```text
NOTE: Mirror of the right-hand induction. SOURCE_GAP: reviewer-B RB-1 (mirror): the step at L1017-L1020 (the sets increase to an infinite set, hence one edge e with e^+ = beta_n^L(k)^- is in the lower-left boundary for all large j) uses that the boundaries are nested directed paths ending at lambda_n^-, which the paper does not state (only monotonicity, Lemma 2.7(2)).
```

### F11 lem:2.13#no-crossing
```text
NOTE: Limit step (j -> infinity); the side determination is by (2.11) and Definitions 2.2 and 2.9. SOURCE_GAP: reviewer-B RB-2: (2.11) describes only the lower-left/lower-right boundaries of M_{n,j} (resp. upper-right/upper-left of M_{-j,n}); the claim at L1037-L1038 that every segment of the boundary of M_{n,j} (resp. M_{j,n}) avoids the path also covers the remaining two boundaries, with no argument in the paper (cf. rem:2.10#upper-boundaries-vanish).
```

### F12 def:Weights.IsPlaneLaw
```text
STATEMENT_SOURCE: source/paper.txt#prop-2.11-law@L930-L933
PROOF_SOURCE: source/paper.txt#prop-2.11-law@L930-L933
EDGE: def:2.11#conventions | source/paper.txt#prop-2.11-law@L930-L933 | root edge lambda_0 of the walk-built map
```

### F13 claim:2.13#dual-properties
```text
DEPS: def:Weights.dual, eq:2.13, asm:weights, eq:1.9, def:Weights.nu, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap
EDGE: def:Weights.dual | source/paper.txt#eq-2.13@L1063-L1065 | the dual weights
EDGE: eq:2.13 | source/paper.txt#eq-2.13@L1063-L1065 | the dual distribution
EDGE: asm:weights | source/paper.txt#eq-2.13@L1065-L1066 | assumptions (1.3)-(1.5) transfer
EDGE: eq:1.9 | source/paper.txt#eq-2.13@L1065-L1066 | (1.9) transfers: (L*,R*) = (-R,-L) in law
EDGE: def:Weights.nu | source/paper.txt#eq-2.13@L1063-L1065 | relation (1.7)-(1.8) between weights and step law
EDGE: prop:2.11.exists | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (first statement)
EDGE: prop:2.11.limit | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (second statement)
EDGE: prop:2.11.limit_properties | source/paper.txt#eq-2.13@L1066-L1067 | Proposition 2.11 for Omega* (third statement)
EDGE: lem:2.13.boundaries | source/paper.txt#eq-2.13@L1066-L1067 | Lemma 2.13 for Omega* (first part)
EDGE: lem:2.13.submap | source/paper.txt#eq-2.13@L1066-L1067 | Lemma 2.13 for Omega* (second part)
```

### F14 eq:A.3
Delete the EDGE line(s) to `eq:A.2`.
```text
DEPS: eq:A.1
EDGE: eq:A.1 | source/paper.txt#eq-A.3@L3164-L3167 | the walk S
NOTE: S2-P13(a): D_n(x) as printed has no cone constraint (tau_x > n); (A.4) as stated is weaker than what is proved and needed; the constraint is carried by eq:A.4 (as proved) and by eq:A.5.
```

### F15 eq:A.15
```text
STATEMENT_SOURCE: source/paper.txt#eq-A.15@L3312-L3319
PROOF_SOURCE: source/paper.txt#eq-A.15@L3312-L3319
```

### F16 prop:2.11.limit
Delete the EDGE line(s) to `ext:ghs20-prop3.16`.
```text
STATEMENT_SOURCE: source/paper.txt#prop-2.11@L925-L933
DEPS: asm:weights, prop:2.11#maps-local-limit, prop:2.11#limit-law, def:LocalMap, def:Weights.lawMnRooted, def:Weights.IsPlaneLaw, def:coneEvent
EDGE: asm:weights | source/paper.txt#prop-2.11@L918-L919 | standing assumption
EDGE: prop:2.11#maps-local-limit | source/paper.txt#prop-2.11-second@L3311-L3345 | convergence
EDGE: prop:2.11#limit-law | source/paper.txt#prop-2.11@L930-L933 | identification and independence
EDGE: def:LocalMap | source/paper.txt#prop-2.11@L927-L929 | the topology
EDGE: def:Weights.lawMnRooted | source/paper.txt#prop-2.11@L925-L929 | the rooted finite maps
EDGE: def:Weights.IsPlaneLaw | source/paper.txt#prop-2.11@L930-L933 | the limit law
EDGE: def:coneEvent | source/paper.txt#prop-2.11@L923-L925 | the event E(n_k,l,r) of the lower bound hypothesis
```

### F17 lem:2.15#mirror-paths
```text
STATEMENT_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
```

### F18 lem:2.15.left
```text
PROOF_SOURCE: source/paper.txt#lem-2.15-proof@L1131-L1140
```

### F19 def:IsLeftmostGeodesic
```text
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1267-L1270 | finite bipolar-oriented maps with a source and a sink (the only use, S2-P9)
```

### F20 def:IsRightmostGeodesic
```text
EDGE: def:IsBipolar | source/paper.txt#def-2.16@L1267-L1270 | finite bipolar-oriented maps with a source and a sink (the only use, S2-P9)
```

### F21 def:2.17#finite-mass
```text
TITLE: C_{l,r} is finite: C_{l,r} = P[E(r), L(tau_r) = l] <= C_r <= 1 (positivity is the footnote-11 premise, AUTO-12)
```

### F22 def:Weights.lawMLR
```text
STATEMENT_SOURCE: source/paper.txt#def-2.17@L1179-L1205
PROOF_SOURCE: source/paper.txt#def-2.17@L1179-L1205
```

### F23 lem:2.18#tau-finite
```text
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
PROOF_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
DEPS: eq:2.10, asm:weights, def:eventR, def:tauR, def:Step, def:Weights.nu
EDGE: eq:2.10 | source/paper.txt#lem-2.18@L1211-L1214 | R oscillates, hence hits -r
EDGE: asm:weights | source/paper.txt#lem-2.18@L1211-L1214 | (1.3), (1.4): some face has b >= 2 so P[E(r)] < 1
EDGE: def:eventR | source/paper.txt#lem-2.18@L1215-L1217 | E(r)
EDGE: def:tauR | source/paper.txt#lem-2.18@L1211-L1214 | tau_r
EDGE: def:Step | source/paper.txt#lem-2.18@L1211-L1214 | R decreases only by steps -1, so the hitting time of -r is finite when R oscillates
EDGE: def:Weights.nu | source/paper.txt#lem-2.18@L1236-L1236 | nu(1,-1) = c > 0: r consecutive (1,-1) steps give P[E(r)] >= c^r
```

### F24 lem:2.18
Delete the EDGE line(s) to `lem:2.8` and `lem:2.7`.
```text
STATEMENT_SOURCE: source/paper.txt#lem-2.18@L1211-L1236
DEPS: asm:weights, def:tauR, def:eventR, def:Mnlr, def:KReps, def:runSteps, lem:2.18#tau-finite, lem:2.18#bijection-both-ways, eq:2.18, cor:2.6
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
```

### F25 lem:2.19#rightmost-mirror
```text
NOTE: Carrier change (finite map to its reflection). S2-P12: the rightmost case also holds directly (classes swap). SOURCE_GAP: reviewer-B RB-3: applying the leftmost case to the Omega*-map needs positivity of the total Omega*-weight of M_{r,l} (AUTO-12), obtained from that of M_{l,r} by the reflection of finite maps (face types (a,b) -> (b,a)); the paper only says phi(M) is an Omega*-weighted map.
```

### F26 lem:2.19.rightmost
```text
STATEMENT_SOURCE: source/paper.txt#lem-2.19@L1272-L1279
DEPS: asm:weights, def:Weights.lawMLR, def:IsRightmostGeodesic, def:XDPKind.dist, lem:2.19#rightmost-mirror
EDGE: asm:weights | source/paper.txt#lem-2.19@L1272-L1272 | standing assumption
EDGE: def:Weights.lawMLR | source/paper.txt#lem-2.19@L1274-L1276 | the Boltzmann law
EDGE: def:IsRightmostGeodesic | source/paper.txt#lem-2.19@L1278-L1279 | the rightmost geodesic
EDGE: def:XDPKind.dist | source/paper.txt#lem-2.19@L1278-L1279 | |P| = XDP distance
EDGE: lem:2.19#rightmost-mirror | source/paper.txt#lem-2.19-proof@L1360-L1367 | proof by reflection
NOTE: Frozen anchor (rightmost case). The left/right parts of the rightmost case (Lean leftPartOfRightmost?/rightPartOfRightmost?/geodLen?) are not graph anchors; their source description is the generic L1276-L1278 sentence read for P rightmost.
```

### F27 eq:A.4
```text
DEPS: lem:A.1#path-A4, eq:A.3, eq:A.2
EDGE: lem:A.1#path-A4 | source/paper.txt#eq-A.4@L3197-L3220 | the explicit path of positive probability
EDGE: eq:A.3 | source/paper.txt#eq-A.4@L3173-L3174 | D_n(x)
EDGE: eq:A.2 | source/paper.txt#eq-A.4@L3197-L3220 | the proof shows the stronger statement with tau_(1,r) > n
```

### F28 eq:A.7
```text
STATEMENT_SOURCE: source/paper.txt#eq-A.7@L3228-L3232
PROOF_SOURCE: source/paper.txt#eq-A.7@L3228-L3232
EDGE: eq:A.6 | source/paper.txt#eq-A.7@L3228-L3232 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.7@L3228-L3232 | steps per bundle
```

### F29 eq:A.8
```text
STATEMENT_SOURCE: source/paper.txt#eq-A.8@L3233-L3235
PROOF_SOURCE: source/paper.txt#eq-A.8@L3233-L3235
EDGE: eq:A.6 | source/paper.txt#eq-A.8@L3233-L3235 | m
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.8@L3228-L3235 | displacement of bundles A and (1,-1) steps
```

### F30 eq:A.9
```text
STATEMENT_SOURCE: source/paper.txt#eq-A.9@L3241-L3246
PROOF_SOURCE: source/paper.txt#eq-A.9@L3241-L3246
EDGE: eq:A.6 | source/paper.txt#eq-A.9@L3241-L3246 | N
EDGE: lem:A.1#bundles | source/paper.txt#eq-A.9@L3241-L3246 | steps per bundle
```

### F31 lem:A.1#route-pigeonhole
```text
DEPS: lem:A.1#pigeonhole-mass, lem:A.1#connector-path, lem:A.1#loop-padding, lem:A.1#exit-prob
EDGE: lem:A.1#pigeonhole-mass | source/paper.txt#lem-A.1-proof@L3251-L3254 | P[S(i) = x] >= c/i for some x
EDGE: lem:A.1#connector-path | source/paper.txt#lem-A.1-proof@L3251-L3254 | return to z at cost exp(-C n^alpha)
EDGE: lem:A.1#loop-padding | source/paper.txt#lem-A.1-proof@L3251-L3254 | length matching
EDGE: lem:A.1#exit-prob | source/paper.txt#lem-A.1-proof@L3254-L3256 | o(1/n) exit probability applied to the pigeonhole piece (before the connector) to keep the cone constraint
NOTE: Route node; the pigeonhole bound is combined with the connector below the c/n scale. The cone constraint is enforced inside the route by subtracting the o(1/n) exit probability from c/i' before multiplying by the connector cost; the route therefore yields the cone-constrained bound c n^-1 exp(-C sqrt(n)) >= exp(-C n^alpha), not C n^-1.
```

### F32 lem:A.1#part3-lower
```text
NOTE: Probabilistic lower bound; both routes cite S2-P13(c),(e). Route-sto67 gives C n^{-1} for the unconstrained return, after which lem:A.1#A5-assembly subtracts the o(n^{-1}) exit probability. Route-pigeonhole gives only c n^{-1} exp(-C sqrt(n)) and already includes the exit bound (see its DEPS); under that route lem:A.1#A5-assembly must not subtract lem:A.1#exit-prob again (a subtraction of o(n^{-1}) from a quantity of order exp(-C sqrt(n))/n is invalid).
```

### F33 eq:A.10#route-mz-doob
```text
SOURCE_CONCLUSION: E max_{1<=j<=i} abs(S_1(j))^{2+eta} <= C_eta i^{(2+eta)/2} E abs(L)^{2+eta} (weaker than (A.10) as printed; it gives (A.11) with the term i^{(2+eta)(1/2-alpha)} E abs(L)^{2+eta} in place of (E L^2)^{(2+eta)/2}, which suffices for (A.13)-(A.14) because both exponents of (A.12) are unchanged)
NOTE: Route node (AUTO-11). The route proves a different (weaker) inequality than (A.10); its consumers (eq:A.11, eq:A.13, eq:A.14) must be read with this bound.
```

### F34 lem:A.1#small-n
```text
NOTE: Quantifier closure (constants c1, c2 not explicit in n, S2-P13(b)). SOURCE_GAP: S2-P13(b): the paper proves (A.5) only for n so large that k >= [n^alpha] and never treats the finitely many remaining n = m + kd; positivity for them comes from (A.4) read with the cone constraint tau_(1,r) > n (S2-P13(a)).
```

### F35 inv:remark:2.10
```text
DISPOSITION: NODE rem:2.10#lower-boundaries, rem:2.10#upper-boundaries-vanish, rem:2.10#finite-degree, rem:2.10#half-plane, rem:2.10#half-plane-backward, rem:2.10#whole-plane, lem:2.13.boundaries, lem:2.13.submap
```

### F36 inv:proof:L1120
```text
SOURCE: source/paper.txt#proof-2.15@L1120-L1140
```

### F37 inv:lemma:2.18
```text
SOURCE: source/paper.txt#lem-2.18@L1211-L1236
```

### F38 inv:lemma:2.19
```text
SOURCE: source/paper.txt#lem-2.19@L1272-L1279
```

### F39 inv:L899:rem2.10-half-plane
```text
SOURCE: source/paper.txt#rem-2.10-half@L899-L904
DISPOSITION: NODE rem:2.10#half-plane, rem:2.10#half-plane-backward
REASON: Remark 2.10: half-plane maps with missing edges (forward m_{n,infinity} L899-L901, backward m_{-infinity,n} L902-L904)
```

### F40 new inv:eq:2.14
```text
ITEM: inv:eq:2.14
KIND: display
SOURCE: source/paper.txt#eq-2.14@L1183-L1198
DISPOSITION: NODE def:Weights.lawMLR, def:2.17#finite-mass
REASON: display (2.14), the Boltzmann law of Definition 2.17 with c and the normalizing constant C_{l,r}, split across lines in the transcript
COVERAGE_STATUS: PROPOSED
EXTRACTOR: orchestrator/opus-5.5/session-1b1324ca
REVIEWER: -
```
