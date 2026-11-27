# Slice A topology review

REVIEWER: reviewer-A/sonnet
SCOPE: slice A (paper.txt L80-L841; KMSW19 v2 §2.2 L282-L380 and the cyclic-order passage L100-L125 for the externals). Records reviewed: the 79 nodes of DEPGRAPH.md and the 141 items of DEPGRAPH_COVERAGE.md whose EXTRACTOR is `extractor-A/sonnet`, including the AUTO-16 changes (Def 2.3 clauses as KIND definition; PROOF_SOURCE of the two SOURCE_GAP nodes claim:1.3.right-boundary and def:2.2#boundary-structure; normalized `@Ln-Ln` locators).
SPANS RE-READ: paper.txt L80-L841 in full (formulas of Lemma 2.7, (2.4)-(2.9) checked in busemann.pdf p.14-15), L2303-L2323, L2509-L2535, L2634-L2660 (proof locators of Thm 1.6, 1.7, Prop 1.8); kmsw19-v2.txt L60-L135, L240-L395; ERRATA.md; anchor-table.md and the statements of the 15 frozen files owned by slice A theorems (thm_1_6, thm_1_7_*, prop_1_8_*, thm_2_5, cor_2_6); neighbouring B/D/E records referenced by A edges (def:HalfPlane, lem:2.13.boundaries, prop:2.11#no-sink-no-source, thm:1.6#proof, thm:1.7.*#proof, prop:1.8.exists_y#proof).
MECHANICAL CHECKS (script): all 34 slice-A FROZEN_* fields equal anchor-table.md; no non-anchor has FROZEN_*; DEPS/ROUTES and EDGE lines match one-to-one; no dangling IDs; every slice-A node reaches a root; every slice-A node occurs in a coverage disposition; no cycle through the A subgraph.
TALLY: nodes 59 PASS / 20 FAIL (79); coverage items 140 PASS / 1 FAIL (141); 21 fixes (F1-F21) plus one new node (F8) and one item fix (F22).

Rulings on the AUTO-16 changes: (a) Def 2.3 clauses as KIND definition: ACCEPTED (they are clauses of a definition, no proof content), except that two of them carry a SOURCE_GAP tag (F11, F12). (b) PROOF_SOURCE of claim:1.3.right-boundary: ACCEPTED (L374-L376 is where the claim is asserted), but its DEPS are wrong (F7). PROOF_SOURCE of def:2.2#boundary-structure: ACCEPTED in kind but the span is too short (F10). (c) `@Ln-Ln` normalization is harmless; the real locator errors are in prop:1.8.iii/iv/v and def:Weights.lawZ, def:runSteps, which copy stale ranges from anchor-table.md (the frozen docstrings and the table cite L452/L474/L476 for Prop 1.8 (iii)/(iv)/(v); the true lines are L456, L480, L482; frozen files are not touched here).
Notes (PASS, no fix): thm:1.7.iii keeps DEP claim:1.3.right-boundary with locator L430-L431 (the paper's own proof-idea (3)); slice D's thm:1.7.iii#proof does not mention the claim, so the orchestrator may also add it there. Five anchors share the manifest ABI hash 039b70ad... (def:Step, def:Weights, ...); this is the manifest's value and was not altered.

## 1. Node verdicts

PASS asm:weights
PASS def:Weights
PASS def:Step
PASS def:Weights.nu
PASS eq:1.9
FAIL eq:1.9#rho: rho in (-1,0) is asserted "thanks to (1.3)" without argument, but the EDGE rationale supplies reasons the source does not give and there is no SOURCE_GAP; sources should be L258-L259 (Fix F4)
PASS def:IsBipolar
PASS def:XDPKind.dist
PASS def:1.2.facetype
PASS def:Mnlr
PASS def:Weights.lawMn
PASS def:1.2.lrpaths#cyclic-order
FAIL def:1.2.lrpaths: existence of the leftmost path to infinity (and of beta_0^L from -infinity) needs that every vertex has an outgoing (incoming) edge, i.e. prop:2.11#no-sink-no-source, which is not a DEP; def:Vtx EDGE cites the excluded forward reference L277-L282 instead of the use site L316-L317 (Fix F5)
PASS def:M0inf
PASS def:1.4#geometric
PASS def:IsBusemann
PASS def:BusemannExists
PASS def:BusemannAlong
PASS def:xk
FAIL claim:1.3.right-boundary: DEP def:2.2 is the wrong carrier (Definition 2.2 is for finite maps only, L591-593); the bridge to the infinite walk-built map is the identification of the lower-right boundary limit with {lambda_0} union beta_0^R, i.e. lem:2.13.boundaries; also dep on def:1.2.lrpaths (beta_0^R) missing (Fix F7)
FAIL def:beta0V: the leftmost path in M_{0,infinity} uses the unique leftmost outgoing edge at vertices of M_{0,infinity}, exactly the transfer flagged SOURCE_GAP in def:1.2.lrpaths#cyclic-order (S1-P11); that step is not a direct DEP (Fix F6)
PASS def:yVtx
PASS def:zVtx
FAIL thm:1.6: the sentence "In particular, there is always a directed path starting from each boundary vertex x_k" (L374-L375), which Definition 1.5(1) needs, has no node; add DEP on new node claim:1.3.xk-directed-path (Fixes F8, F9)
PASS thm:1.7.i
PASS thm:1.7.ii
PASS thm:1.7.iii
PASS thm:1.7.iv
PASS prop:1.8.exists_y
PASS prop:1.8.exists_z
PASS prop:1.8.i
PASS prop:1.8.ii
FAIL prop:1.8.iii: STATEMENT_SOURCE cites L452 (item (ii)); item (iii) is L456-L457 (Fix F1)
FAIL prop:1.8.iv: STATEMENT_SOURCE cites L474 (Figure 2 label); item (iv) is L480 (Fix F2)
FAIL prop:1.8.v: STATEMENT_SOURCE cites L476; item (v) is L482 (Fix F3)
PASS prop:1.8.law_z
PASS def:2.1
PASS def:2.2
FAIL def:2.2#boundary-structure: conclusion includes the simple-path claims of L578-L580 and L584-L586 but both sources cite only L568-L571; use L568-L586 (Fix F10)
PASS def:2.3#init
PASS def:2.3#case-1a
PASS def:2.3#case-1b
FAIL def:2.3#case-2a: definition clause is right (KIND definition accepted) but NOTE carries a "SOURCE_GAP:" tag on a node with PROOF_SOURCE "-": the item is an implicit placement convention (AUTO-2), not an unproved bridge; reword (Fix F11)
FAIL def:2.3#case-2b: same as def:2.3#case-2a (Fix F12)
PASS def:KState.step
FAIL def:runSteps: SOURCE_CONCLUSION (m = m_n of size n+1, inductive construction) is from L604-L608 and L679, not from L697-L698 (only the shift-invariance); cite L604-L698 (Fix F13)
PASS def:KReps
PASS def:ConeWalk
PASS def:coneEvent
FAIL def:Weights.lawZ: defining sentence (Z : Z -> Z^2 i.i.d. nu, Z(0)=(0,0)) is L711-L712; L697-L698 is the shift-invariance remark (Fix F14)
PASS def:Weights.lawN
PASS ext:kmsw19-bijection
PASS ext:kmsw19-cyclic-order
PASS thm:2.5#dictionary
PASS thm:2.5#marked-inj
PASS thm:2.5#marked-surj
FAIL thm:2.5#coord-formulas: EDGE to lem:2.7 cites the prerequisite statement (paper L790-L796), not the consumer use site in KMSW19 L357-L363 (Fix F16)
FAIL thm:2.5#reversal-symmetry: DEP thm:2.5#marked-inj is unnecessary: KMSW19 L368-L376 compares the sewn structures directly and never invokes injectivity (Fix F15)
FAIL thm:2.5#forward-first: EDGE to lem:2.7 cites paper L799-L801 (prerequisite text), not the consumer use site KMSW19 L364-L367 (Fix F17)
PASS thm:2.5#forward-second
PASS thm:2.5#forward
FAIL thm:2.5#injective: restriction of the marked injection to unmarked maps needs that the marking of a cone-walk image is the pair of poles (KMSW19 L332-L334; thm:2.5#forward), not a DEP (Fix F18)
PASS thm:2.5#surjective
PASS thm:2.5#route-cite
PASS thm:2.5#route-kmsw
PASS thm:2.5
PASS cor:2.6#image-in-M
PASS eq:2.4
PASS eq:2.5
FAIL cor:2.6#face-count: conclusion is stated through face types and f_{a,b}(m) (Def 1.2/1.3) but def:1.2.facetype is not a DEP (Fix F19)
PASS eq:2.6
PASS cor:2.6#compare-1.2
FAIL cor:2.6: statement uses the KMSW image (def:runSteps), the walk Z (def:Weights.lawZ) and nu (1.8) (def:Weights.nu) directly, none is a DEP (Fix F20)
PASS lem:2.7#induction-b
PASS lem:2.7#induction-a
PASS lem:2.7
PASS lem:2.8#reduction
FAIL lem:2.8#criterion: criterion (2.9) is about the active edges lambda_0, lambda_n of the procedure and their position on the upper-left boundary; def:runSteps / def:KState.step are not DEPs (Fix F21)
PASS lem:2.8

## 2. Coverage verdicts

PASS inv:heading:L80
PASS inv:heading:L81
PASS inv:cite:L90:LG13
PASS inv:cite:L95:BG25
PASS inv:cite:L96:BGW26b
PASS inv:definition:1.1
PASS inv:definition:1.2
PASS inv:cite:L119:BG25
PASS inv:cite:L122:BG25
PASS inv:cite:L137:BG25
PASS inv:cite:L137:BGW26a
PASS inv:cite:L140:BGW26b
PASS inv:cite:L150:BGW26b
PASS inv:cite:L155:BGW26a
PASS inv:cite:L156:BGW26a
PASS inv:cite:L161:BG25
PASS inv:cite:L162:BG25
PASS inv:cite:L165:BGW26b
PASS inv:cite:L168:BG25
PASS inv:cite:L168:BGW26b
PASS inv:L151:fn1
PASS inv:L155:fn2
PASS inv:heading:L173
PASS inv:L174:facetype
PASS inv:definition:1.3
PASS inv:eq:1.1
PASS inv:eq:1.2
PASS inv:eq:1.3
PASS inv:eq:1.4
PASS inv:cite:L217:KMSW19
PASS inv:L218:fn4
PASS inv:eq:1.5
PASS inv:L208:assumptions
PASS inv:cite:L231:BGW26b
PASS inv:eq:1.6
PASS inv:L237:c-positive
PASS inv:eq:1.7
PASS inv:eq:1.8
PASS inv:L253:moments
PASS inv:eq:1.9
PASS inv:L258:rho
PASS inv:eq:1.10
PASS inv:L263:encoding-overview
PASS inv:cite:L264:KMSW19
PASS inv:cite:L269:DMS21
PASS inv:cite:L271:DG20
PASS inv:cite:L274:DG20
PASS inv:cite:L276:BG25
PASS inv:cite:L279:BS01
PASS inv:cite:L281:GHS20
PASS inv:cite:L284:GHS20
PASS inv:L283:fn5
PASS inv:L277:minf-intro
PASS inv:figure:1
PASS inv:cite:L316:KMSW19
PASS inv:L316:lrpaths
PASS inv:cite:L324:KMSW19
PASS inv:cite:L326:KMSW19
PASS inv:L334:beta0LR
PASS inv:definition:1.4
PASS inv:lemma:2.13
PASS inv:definition:1.5
PASS inv:eq:1.11
PASS inv:eq:1.12
PASS inv:heading:L371
PASS inv:L372:xk
FAIL inv:L374:right-boundary: the sentence "In particular, there is always a directed path starting from each boundary vertex x_k" (L374-L375) is inside this item but is not in claim:1.3.right-boundary or any node (Fix F22, with new node F8)
PASS inv:L375:left-boundary-aside
PASS inv:theorem:1.6
PASS inv:cite:L382:BG25
PASS inv:L382:proof-outline
PASS inv:theorem:1.7
PASS inv:cite:L416:BG25
PASS inv:cite:L417:BGW26b
PASS inv:cite:L418:BG25
PASS inv:cite:L435:BGW26b
PASS inv:L458:fn7
PASS inv:L394:fn6
PASS inv:L437:beta0V
PASS inv:proposition:1.8
PASS inv:figure:2
PASS inv:L488:reflection-announcement
PASS inv:heading:L508
PASS inv:L509:notation
PASS inv:heading:L516
PASS inv:L517:section-overview
PASS inv:cite:L522:BG25
PASS inv:L522:convention
PASS inv:heading:L528
PASS inv:cite:L530:KMSW19
PASS inv:eq:2.1
PASS inv:L535:section-outline
PASS inv:cite:L540:KMSW19
PASS inv:definition:2.1
PASS inv:cite:L560:KMSW19
PASS inv:cite:L561:DMS21
PASS inv:cite:L563:KMSW19
PASS inv:L558:fn8
PASS inv:L568:four-segments
PASS inv:definition:2.2
PASS inv:L591:def22-remark
PASS inv:definition:2.3
PASS inv:L595:active-edge
PASS inv:eq:2.2
PASS inv:figure:3
PASS inv:remark:2.4
PASS inv:L697:shift-invariance
PASS inv:L697:general-bijection
PASS inv:cite:L699:KMSW19
PASS inv:cite:L700:BG25
PASS inv:cite:L701:KMSW19
PASS inv:theorem:2.5
PASS inv:cite:L702:KMSW19
PASS inv:L727:fn9
PASS inv:L709:encoding-intro
PASS inv:L711:walk-Z
PASS inv:eq:2.3
PASS inv:corollary:2.6
PASS inv:proof:L738
PASS inv:eq:2.4
PASS inv:eq:2.5
PASS inv:L735:c-bound
PASS inv:L770:face-correspondence
PASS inv:eq:2.6
PASS inv:L783:recall
PASS inv:lemma:2.7
PASS inv:eq:2.7
PASS inv:proof:L810
PASS inv:L814:lemma-2.8-intro
PASS inv:lemma:2.8
PASS inv:eq:2.8
PASS inv:proof:L832
PASS inv:eq:2.9
PASS inv:kmsw:L282:sec2.2-intro
PASS inv:kmsw:L335:thm1
PASS inv:kmsw:L352:thm2
PASS inv:kmsw:L357:coordinates
PASS inv:kmsw:L368:reversal
PASS inv:kmsw:L383:restrict-faces
PASS inv:kmsw:L385:thm3
PASS inv:kmsw:L100:cyclic-order

## 3. Fixes

### F1 prop:1.8.iii
```text
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iii@L456-L457
```

### F2 prop:1.8.iv
```text
STATEMENT_SOURCE: source/paper.txt#prop-1.8.iv@L480-L480
```

### F3 prop:1.8.v
```text
STATEMENT_SOURCE: source/paper.txt#prop-1.8.v@L482-L482
```

### F4 eq:1.9#rho
```text
STATEMENT_SOURCE: source/paper.txt#rho-range@L258-L259
PROOF_SOURCE: source/paper.txt#rho-range@L258-L259
EDGE: eq:1.9 | source/paper.txt#rho-range@L258-L259 | finite variances are needed for the correlation of L and R to exist
EDGE: asm:weights | source/paper.txt#rho-range@L258-L259 | "thanks to the assumption (1.3)" the correlation lies in (-1,0)
NOTE: SOURCE_GAP: the source asserts rho in (-1,0) "thanks to (1.3)" without giving the argument for rho > -1 or rho < 0. S3-P7: Lemma 3.11 needs abs(rho) < 1, i.e. (1.3) and not only (1.9). The definition (1.10) of gamma is EXCLUDED (R2). Expected consumers in slice C (Lemma 3.11, Prop 3.3); none in slice A.
```

### F5 def:1.2.lrpaths
```text
DEPS: def:Vtx, def:1.2.lrpaths#cyclic-order, prop:2.11#no-sink-no-source
EDGE: def:Vtx | source/paper.txt#lr-paths@L316-L317 | M_{-infinity,infinity} is the infinite map constructed in Definition 2.9 (slice B)
EDGE: def:1.2.lrpaths#cyclic-order | source/paper.txt#lr-paths@L316-L322 | existence of a unique leftmost outgoing edge at every vertex
EDGE: prop:2.11#no-sink-no-source | source/paper.txt#lr-paths@L320-L333 | the leftmost (rightmost) path can be continued forever to infinity, and reversed from -infinity, because every vertex has an outgoing and an incoming edge
```

### F6 def:beta0V
```text
DEPS: def:M0inf, def:xk, def:1.2.lrpaths, def:1.2.lrpaths#cyclic-order
EDGE: def:M0inf | source/paper.txt#beta-V@L437-L439 | the path lives in M_{0,infinity}
EDGE: def:xk | source/paper.txt#beta-V@L437-L444 | starting vertices x_0 and x_{-1}
EDGE: def:1.2.lrpaths | source/paper.txt#beta-V@L437-L439 | leftmost outgoing edge convention
EDGE: def:1.2.lrpaths#cyclic-order | source/paper.txt#beta-V@L437-L439 | unique leftmost outgoing edge at the vertices of M_{0,infinity} (boundary vertices, S1-P11)
```

### F7 claim:1.3.right-boundary
Delete the EDGE line to `def:2.2` (Definition 2.2 considers finite maps only, L591-L593).
```text
DEPS: def:M0inf, def:1.2.lrpaths, lem:2.13.boundaries
EDGE: def:M0inf | source/paper.txt#right-boundary@L375-L376 | statement about M_{0,infinity}
EDGE: def:1.2.lrpaths | source/paper.txt#right-boundary@L374-L376 | the right boundary is {lambda_0} union beta_0^R
EDGE: lem:2.13.boundaries | source/paper.txt#right-boundary@L374-L376 | lower-right boundaries of the stages increase to {lambda_0} union beta_0^R and consist of non-missing edges (2.11); forward dependence on Section 2.2
NOTE: SOURCE_GAP: the sentence (L374-L376) and its use at L430-L431 are asserted before Lemma 2.13 without proof; it rests on the KMSW construction (lower-right boundary edges are non-missing), the infinite union of Definition 2.9 and the identification (2.11) of Lemma 2.13 (slice B), none of which is argued at this place. Not listed in S1.
```

### F8 new claim:1.3.xk-directed-path
```text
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: "In particular, there is always a directed path starting from each boundary vertex x_k" is asserted as a consequence of the definition of x_k (outgoing edge) with no argument; Definition 1.5(1) needs such paths (arbitrarily long or infinite, as the source reads it is not specified). Reviewer-A does not supply the argument.
```

### F9 thm:1.6
```text
DEPS: thm:1.6#proof, asm:weights, def:BusemannExists, def:xk, def:BusemannAlong, claim:1.3.xk-directed-path
EDGE: thm:1.6#proof | source/paper.txt#thm-1.6-outline@L382-L390 | the proof (Section 4.2, slice D) goes through cut vertices (Prop 3.3) and coalescence (Lemma 4.4)
EDGE: asm:weights | source/paper.txt#assumptions@L208-L209 | standing assumption
EDGE: def:BusemannExists | source/paper.txt#thm-1.6@L380-L381 | conclusion is existence in the sense of Definition 1.5
EDGE: def:xk | source/paper.txt#thm-1.6@L379-L380 | x_k boundary vertices
EDGE: def:BusemannAlong | source/paper.txt#thm-1.6@L380-L381 | Busemann function of M_{0,infinity} along {x_k}
EDGE: claim:1.3.xk-directed-path | source/paper.txt#thm-1.6@L379-L381 | Definition 1.5(1) for u_k = x_k needs a directed path from each x_k
```

### F10 def:2.2#boundary-structure
```text
STATEMENT_SOURCE: source/paper.txt#four-segments@L568-L586
PROOF_SOURCE: source/paper.txt#four-segments@L568-L586
```

### F11 def:2.3#case-2a
```text
NOTE: S1-P4 / AUTO-2 (definition convention, not an unproved bridge): the placement of the y new missing edges (prepended to the upper-right boundary, closest-to-source convention) and their reference orientation are implicit in the text; the forced reading is adopted.
```

### F12 def:2.3#case-2b
```text
NOTE: S1-P4 / AUTO-2 (definition convention, not an unproved bridge): the x-s new missing edges are prepended to the lower-left boundary (at the source end of the right boundary of f_j); implicit in the text; forced reading. The chain of Remark 2.4 is excluded.
```

### F13 def:runSteps
```text
STATEMENT_SOURCE: source/paper.txt#def-runSteps@L604-L698
```

### F14 def:Weights.lawZ
```text
STATEMENT_SOURCE: source/paper.txt#def-Weights.lawZ@L711-L712
NOTE: The defining sentence is L711-L712 (Z : Z -> Z^2, i.i.d. nu, Z(0) = (0,0)); the anchor-table range L697-L698 is the shift-invariance remark.
```

### F15 thm:2.5#reversal-symmetry
delete the EDGE line(s) to `thm:2.5#marked-inj`
```text
DEPS: thm:2.5#dictionary
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L368-L376 | argument in the KMSW19 convention (moves f_{i,j}, m_e of the sewing construction)
```

### F16 thm:2.5#coord-formulas
```text
DEPS: lem:2.7, thm:2.5#dictionary
EDGE: lem:2.7 | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363 | the inductive coordinate formulas are the KMSW19 form of (2.7) of Lemma 2.7(1)
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L357-L363 | translation of coordinates and boundaries
```

### F17 thm:2.5#forward-first
```text
DEPS: thm:2.5#coord-formulas, lem:2.7
EDGE: thm:2.5#coord-formulas | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | the counts are read off the coordinate formula
EDGE: lem:2.7 | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm2-proof@L364-L367 | "precisely when": the lower-left boundary is increasing (Lemma 2.7(2)), so a missing edge stays missing
```

### F18 thm:2.5#injective
```text
DEPS: thm:2.5#marked-inj, thm:2.5#dictionary, thm:2.5#forward
EDGE: thm:2.5#marked-inj | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | restriction of an injection
EDGE: thm:2.5#dictionary | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1-proof@L337-L345 | translation to the paper convention
EDGE: thm:2.5#forward | source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt#thm1@L332-L334 | the image of a cone walk has no missing edges, so its start and active vertices are the poles and the unmarked map determines the marked one
```

### F19 cor:2.6#face-count
```text
DEPS: def:KState.step, thm:2.5, def:1.2.facetype
EDGE: def:KState.step | source/paper.txt#face-count@L770-L773 | cases (2)(a),(2)(b) add exactly one face f_j of type (y+1,x+1) per step (-x,y); cases (1) add none
EDGE: thm:2.5 | source/paper.txt#face-count@L770-L772 | the map m is the image of its walk
EDGE: def:1.2.facetype | source/paper.txt#face-count@L770-L772 | type (a,b) of a face and the counts f_{a,b}(m)
```

### F20 cor:2.6
```text
DEPS: cor:2.6#image-in-M, cor:2.6#compare-1.2, def:coneEvent, def:Weights.lawMn, asm:weights, def:runSteps, def:Weights.lawZ, def:Weights.nu
EDGE: cor:2.6#image-in-M | source/paper.txt#cor-2.6-proof@L738-L741 | support of the image
EDGE: cor:2.6#compare-1.2 | source/paper.txt#cor-2.6-conclusion@L781-L781 | final comparison with (1.2)
EDGE: def:coneEvent | source/paper.txt#cor-2.6@L719-L724 | conditioning event
EDGE: def:Weights.lawMn | source/paper.txt#cor-2.6@L724-L726 | target law
EDGE: asm:weights | source/paper.txt#cor-2.6@L719-L721 | weights satisfying (1.3)-(1.5)
EDGE: def:runSteps | source/paper.txt#cor-2.6@L724-L725 | the image M_n of Z restricted to [0,n-1] under the KMSW procedure
EDGE: def:Weights.lawZ | source/paper.txt#cor-2.6@L720-L724 | the walk Z with i.i.d. nu increments being conditioned
EDGE: def:Weights.nu | source/paper.txt#cor-2.6@L720-L721 | the step distribution nu of (1.8) and c of (1.7)
```

### F21 lem:2.8#criterion
```text
DEPS: def:2.2, def:2.2#boundary-structure, def:runSteps, def:KState.step
EDGE: def:2.2 | source/paper.txt#eq-2.9@L834-L838 | the four boundaries
EDGE: def:2.2#boundary-structure | source/paper.txt#eq-2.9@L834-L838 | boundaries as directed simple paths: upper-left path from lambda_0^- cannot return (acyclicity)
EDGE: def:runSteps | source/paper.txt#eq-2.9@L833-L838 | the map m_n and its first and last active edges lambda_0, lambda_n
EDGE: def:KState.step | source/paper.txt#eq-2.9@L833-L838 | position of the active edge on the upper-left boundary after each step
```

### F22 inv:L374:right-boundary
```text
DISPOSITION: NODE claim:1.3.right-boundary, claim:1.3.xk-directed-path
REASON: right boundary vertices all have outgoing edges along beta_0^R (used at L430-431) and the sentence that a directed path starts from each x_k (L374-L375, Definition 1.5(1))
```
