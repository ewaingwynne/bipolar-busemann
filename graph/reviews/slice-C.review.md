# Slice C topology review

REVIEWER: reviewer-C/sonnet
SCOPE: slice C (paper.txt L1369-L2030 = Section 3; Appendix B L3346-L3479; [BG25 v2] passages assigned to C, bg25-v2.txt L1911-L2622). Records reviewed: the 153 nodes of DEPGRAPH.md whose EXTRACTOR is `extractor-C/sonnet`; in DEPGRAPH_COVERAGE.md the 170 items whose EXTRACTOR is `extractor-C/sonnet` plus the 30 `cov:...` items of the orchestrator/merge (24 [BG25] passages, 5 standard externals, `cov:prop:4.1#proof`; the last is a slice-E proof region, reviewed only as to its mapping). The brief's counts (198 and 28) differ from the files: 170 and 30. Slices A, B (reviewed) and D, E records were read as context only, including the AUTO-16 merge changes (SOURCE_GAP PROOF_SOURCE prose, route PROOF_SOURCE records).
SPANS RE-READ: paper.txt L1369-L2030 and L3346-L3479 in full (formulas (B.1), (B.10), (3.1)-(3.5) checked for sense; the garbled lines were read against the line-by-line text); bg25-v2.txt L1905-L2192 (Lemmas 4.8-4.12, Props 4.3, Lemma 4.6) and L2193-L2640 (Section 4.3: Lemmas 4.13-4.15, Prop 4.7) in full; graph/EXTRACTION_SPEC.md; ERRATA.md AUTO-10 and AUTO-16; graph/INVENTORY.md items of slice C (graph/inventory.json); frozen statements of IsQuadrantLaw, CutVertex, ladderH, Weights_U, exists_unique_quadrantLaw, prop_3_3, lemma_3_11 (statement only); for the two adopted re-routes only review/plans/fluctuation-design.md L25-L27 and L121-L152; context records referenced by C edges (lem:2.7, def:2.3 cases, eq:1.9#rho, eq:2.10, thm:2.5 parts).
MECHANICAL CHECKS (script over the merged files): all 18 slice-C FROZEN_* fields (ID, ABI hash) equal graph/anchor-table.md and no non-anchor has a FROZEN_* value; DEPS/ROUTES and EDGE lines match one-to-one in all 153 nodes; no EDGE has a pipe character beyond the two field separators; no dangling DEPS/ROUTES target; no cycle in the merged graph (also none after the proposed fixes: the new edges point to nodes with no path back; the node of F33 depends only on eq:1.9, def:ladderH, def:Weights.nu); every non-anchor C node has a consumer; all 124 slice-C items of graph/inventory.json are present; every C node occurs in at least one coverage disposition and every NODE named by a C item exists. The line locators of every STATEMENT_SOURCE/PROOF_SOURCE of the paper were checked by printing the first and last line of each range (the defects are in the fixes below).
TALLY: nodes 121 PASS / 32 FAIL (153); coverage items 187 PASS / 13 FAIL (200); 33 node fixes (F1-F33, F33 a new node) and 13 coverage item fixes (C1-C13).

Rulings and notes (no fix required):
(a) Replacement-sentence edges. The assembly nodes bg25:prop4.3, bg25:prop4.7, lem:3.6, prop:3.3 and the route lem:3.12#route-paper carry direct edges for the replacements the paper names at its own sentences (L1846-L1849, L1852-L1855, L1856-L1860, L1864-L1892), although the child steps already depend on those targets. I accept these as use-site edges (the locator points at the paper sentence that invokes the replacement) and do not count them as merely transitive.
(b) Re-routes. lem:3.9#route-ladder-law: the cited design lines L25-L27 give exact two-sided bounds (x+1)/mu <= U(x) <= x+1 and the limit by Wald + truncation, so the route proves the owner's statement (the limit with c_U > 0), not something weaker; only an edge rationale is wrong (F31). lem:3.12#route-direct: the cited Part III (L121-L152) proves the owner's statement (sum = infinity), but only with a persistence bound that the route as modelled does not contain, so with its DEPS alone it proves nothing (F32, F33); this is the slice-B defect in a different place. Its other inputs (Doob, Paley-Zygmund, Holder, truncation, Tonelli) are below the step threshold or listed (ext:doob-lp-maximal).
(c) Lemma 3.11 hypotheses. SOURCE_HYPOTHESES says '(1.9) (and (1.3): S3-P7)'. The frozen statement takes W : Weights, so (1.3)-(1.5) are standing (asm:weights) and rho in (-1,0) is the source's own sentence at L257-L258; I read it as scope, not as an added ingredient, and PASS lem:3.11 on its hypotheses (it fails only on locators/rationale).
(d) bg25:lem4.9#regeneration with general U. The conditional law of the future given Z-hat|[0,n] and B_n is nu(p) U(l_m - x)/U(x) divided by 1/U(x), i.e. P-hat_(0,0) of the shifted walk, using Lemma 3.10 with s = l_m - x; the node and its SOURCE_GAP (S3-P9) are right.
(e) def:3.1#R-dominated: nu-hat_x[b >= t] <= nu[b >= t] holds (the only up-step (1,-1) has b = -1 and every a <= 0 step has b >= 0), so the sequential coupling gives R-hat_n <= R'_n; the SOURCE_GAP flag is right.
(f) The EDGE rationales of the merge replaced every pipe character in rationales by 'restricted to'; this is harmless except where the pipe stood for an absolute value (F25, F26, F28).
(g) Typos are read as corrected: S3-T1 (L1988, L-hat(j) >= 0 read as >= L-hat(0)) in eq:3.12, and S3-T2 (L1527, n >= j read as n > j) in def:3.1#left-boundary-infinite; both PASS.

## 1. Node verdicts

PASS ext:bd94-conditioned
PASS ext:fel71-wiener-hopf
PASS ext:fel71-renewal
PASS ext:cc08-lemma4.1
PASS ext:dw20-thm2
PASS ext:dw15
PASS ext:wald
PASS ext:bessel3
PASS ext:reflection-principle
PASS ext:strong-markov-walk
PASS ext:hewitt-savage
PASS ext:backward-martingale
PASS def:ladderH
FAIL eq:3.1#Tk-finite: STATEMENT_SOURCE/PROOF_SOURCE and the four EDGE locators cite L1393-L1398 (introduction of Z-hat as the one-sided walk); the sentence that asserts T_k finite almost surely, with its reason (zero mean, finite variance), is at L1410-L1414 (Fix F1)
PASS def:Weights.U
FAIL eq:3.2#U-basic: locators cite L1416, the line 'associated with H1 is'; the stated fact 'In particular, U(0) = 1' is at L1423 (STATEMENT_SOURCE, PROOF_SOURCE and both EDGE locators) (Fix F2)
PASS def:IsQuadrantLaw
FAIL eq:3.3#kernel-stochastic: AUTO-16 PROOF_SOURCE (and STATEMENT_SOURCE and three EDGE locators) cite L1423-L1426, a remark about U (U(0) = 1, the BG25 formula, linear growth); the prose that asserts that (3.3) is a transition function (the h-transform of P_z by U, 'the law of the time-homogeneous Markov chain ... with the transition function') is L1429-L1436 (Fix F3)
PASS eq:3.3#existence
PASS eq:3.3#uniqueness
PASS eq:3.3-3.4.wd
PASS eq:3.4
FAIL eq:3.3#markov-property: STATEMENT_SOURCE and both EDGE locators cite L1423-L1426 (remark on U); the 'time-homogeneous Markov chain' sentence is L1429-L1436 (PROOF_SOURCE L1980-L1983, where the property is invoked, is correct) (Fix F4)
PASS def:3.1
PASS def:3.1#boundaries
PASS def:3.1#lambda0-right-boundary
PASS def:3.1#lower-left-empty
PASS def:3.1#R-dominated
FAIL def:3.1#inf-R-minus-infty: EDGE to ext:rw-oscillation is a duplicate of eq:2.10, which already carries it (inf R = -infinity a.s. for the free walk) and is the displayed instance the sentence at L1504-L1506 uses; keep one edge (eq:2.10) (Fix F6)
PASS def:3.1#upper-right-empty
FAIL def:3.1#no-missing-edges-source-sink: EDGE to def:2.3#case-2b is wrong: the sentence at L1514-L1517 (no missing edge stays on the upper-right boundary forever) is a consequence of Case (1)(a) alone (the only case that turns an upper-right missing edge into an edge); Case (2)(b) only adds x-s new missing edges to the lower-left boundary and removes nothing from the upper-right boundary (Definition 2.3, L670-L675), so it is not a prerequisite (Fix F5)
PASS def:3.1#right-boundary-infinite
FAIL def:3.1#L-to-infinity: AUTO-16 PROOF_SOURCE (and STATEMENT_SOURCE) L1524-L1526 end one line before the asserted claim 'lim_{j->infinity} L-hat(j) = infinity' (L1527); the sentence runs L1524-L1527 (Fix F7)
PASS def:3.1#left-boundary-infinite
PASS def:CutVertex
FAIL def:3.2#separating: AUTO-16 PROOF_SOURCE/STATEMENT_SOURCE L1553-L1556 omit L1557 ('or removing v disconnects M'), the half of the equivalence that is asserted; the direction 'cut vertex => separating' for an arbitrary cut vertex v needs Lemma 3.8 (1 => 2: v = lambda_n^- with A_n and B_n) before lem:3.8#bwd-disconnect applies, but lem:3.8 is not a DEP (Fix F8)
PASS def:3.8#notation
PASS lem:3.8#fwd-step
FAIL lem:3.8#fwd-An: premise discharge: property 1 (the hypothesis of the node) says lambda_n^- is a cut vertex, i.e. lies on both boundaries (Definition 3.2); the proof starts from 'lambda_n^- lies on the right boundary of M-hat' (L1693-L1694) but the DEPS carry only the boundary-union claim, not def:CutVertex that turns the hypothesis into membership on the right boundary (Fix F9)
FAIL lem:3.8#fwd-Bn: same premise-discharge gap as lem:3.8#fwd-An: 'lambda_n^- also lies on the left boundary of M-hat' (L1707-L1710) is Definition 3.2 applied to property 1; def:CutVertex is not a DEP (Fix F10)
FAIL lem:3.8#bwd-case1b: missing direct dependency on the step set: A_n gives R-hat(n) <= R-hat(n-1) - 1, which forces the step (1,-1) (the only step with negative second coordinate, support of nu) and R-hat(n-1) a running minimum, i.e. an empty upper-right boundary, before 'checking the cases of Definition 2.3' selects Case (1)(b) (L1717-L1722); def:Step is not a DEP (Fix F11)
FAIL lem:3.8#bwd-disconnect: the passage from 'removing lambda_n^- disconnects M-hat' to 'lambda_n^- is a cut vertex' (L1736-L1737) is an asserted bridge: it is the unproved half of the 'Equivalently' sentence of Definition 3.2 (see def:3.2#separating); the node models it through the boundary claims but its NOTE does not carry the SOURCE_GAP marker (skill Phase 4) (Fix F12)
PASS lem:3.8#second
PASS lem:3.8
PASS bg25:lem4.9#Tm-def
PASS bg25:lem4.9#char
FAIL bg25:lem4.9#regeneration: STATEMENT_SOURCE/PROOF_SOURCE L1972-L1979 stop before the Markov-property sentence and the conclusion (L1979-L1985); the 'conditioning on {T_m = n} is conditioning on B_n' sentence is L1974-L1978; EDGE locators shift accordingly (Fix F13)
FAIL bg25:lem4.9: PROOF_SOURCE L1960-L1979 ends before the end of the proof (L1985); EDGE locator to #regeneration likewise (Fix F14)
PASS bg25:prop4.3#count-identity
PASS bg25:prop4.3#geometric
FAIL bg25:prop4.3#expectation-infinite: STATEMENT_SOURCE/PROOF_SOURCE/EDGE locators L2166-L2172 are the tail of the proof and the introduction of the proof of Lemma 4.6; the sentence 'But, Lemma 4.12 implies that E[#S] = infinity' is at L2161-L2164 (conclusion L2164-L2166) (Fix F15)
PASS prop:3.3#reduction
PASS bg25:prop4.3
PASS prop:3.3
PASS lem:3.9#EH1-finite
PASS eq:3.6
PASS eq:3.7
FAIL lem:3.9#route-paper: EDGE/DEP eq:3.6 is merely transitive: (3.7) is derived from (3.6) and already carries it, and the conclusion c_U = 1/E_0[H_1] in (0,infinity) is that of (3.7) (Fix F30)
FAIL lem:3.9#route-ladder-law: route statement/conclusion are those of Lemma 3.9 (limit, c_U > 0), and the cited design lines (L25-L27: P[H_1 = j] = P[a <= -j]/nu_1, E H_1 = sigma^2/(2 nu_1), (x+1)/mu <= U(x) <= x+1, (3.7) by Wald + truncation) give both bounds and the limit, so the route is not weaker; but the EDGE rationale to eq:3.2#U-basic attributes to that node the lower bound U(x) >= (x+1)/E[H_1], which eq:3.2#U-basic does not state (it states 1 <= U(x) <= floor(x)+1); the lower bound is part of the route's own exact-ladder-law computation (Fix F31)
PASS lem:3.9
FAIL lem:3.10: STATEMENT_SOURCE and the four EDGE locators L1793-L1799 cut the display (3.8) before its right-hand side U(s)/U(x) (L1800-L1801) (Fix F29)
PASS eq:3.9
PASS def:diffusiveWalk
FAIL def:conditionedLimitPath: STATEMENT_SOURCE L1812-L1820 is the statement up to the rescaled walk; the process (A, rho A + sqrt(1-rho^2) B) with A a 3d Bessel process and B independent is described at L1821-L1826 (Fix F27)
PASS lem:3.11#cone-assumptions
FAIL eq:B.1: EDGE rationale to eq:1.9#rho is garbled by the merge ('restricted to rho restricted to < 1'); it must say abs(rho) < 1 (the brief forbids the pipe character, so abs(...) is the notation) (Fix F25)
FAIL lem:3.11#T-normalized: STATEMENT_SOURCE/PROOF_SOURCE/EDGE locators L3361-L3362 are a blank line and the page number 52; the claim 'By (1.9), T(Z) has i.i.d. steps of zero mean and identity covariance matrix' is L3363-L3364 (Fix F24)
PASS lem:3.11#p-equals-1
PASS lem:3.11#moment-assumption
PASS lem:3.11#start-in-Kplus
PASS eq:B.2
PASS eq:B.3
PASS eq:B.4
PASS eq:B.5
PASS eq:B.6
PASS eq:B.7
PASS eq:B.8
PASS lem:3.11#tau-eta
FAIL eq:B.9: premise discharge: Wiener-Hopf (E_0[H_1] < infinity, L3451-L3453) and Wald are applied under (1.9) (zero mean, finite variance of L), the hypothesis of ext:fel71-wiener-hopf; eq:1.9 is not a DEP (the sibling step lem:3.9#EH1-finite carries it) (Fix F22)
FAIL lem:3.11#U-eq-ladder-Wald: unnecessary DEP/EDGE to eq:B.6: the identity U(x) = -C E_0[L(tau-bar^x)] follows from (B.8) and (B.9) alone; (B.6) is used by the consumer eq:B.2 (it translates the claim into U(x) = C V(...), L3432-L3436), which already has the edge; SOURCE_CONCLUSION 'which by (B.6) is (B.2)' belongs to eq:B.2 (Fix F23)
PASS lem:3.11#law-identification
PASS lem:3.11#start-shift
PASS lem:3.11#apply-dw20
PASS lem:3.11#limit-description
PASS eq:B.10
PASS lem:3.11#apply-T-prime
FAIL lem:3.11: STATEMENT_SOURCE L1812-L1820 stops before the identification of the limit (L1821-L1826: 2d BM of correlation rho conditioned on {a >= 0}, equivalently (A, rho A + sqrt(1-rho^2) B)), which is part of the conclusion; the EDGE to def:conditionedLimitPath cites L1812-L1820 (the limit is at L1821-L1826); EDGE rationale to eq:1.9#rho garbled by the merge (Fix F26)
PASS def:quadA
PASS def:quadB
PASS bg25:eq4.3#Fn
PASS bg25:lem4.12#cond-Bn
FAIL bg25:lem4.12#EN-prob: EDGE rationale to eq:1.9#rho is garbled by the merge ('restricted to rho restricted to < 1') (Fix F28)
PASS bg25:lem4.12#EN-implies-Fn
PASS bg25:eq4.5#lower-bound
PASS bg25:lem4.12#dyadic-sum
PASS lem:3.12#route-paper
FAIL lem:3.12#route-direct: the route as modelled does not prove its owner's statement: the cited design record (L121-L152) uses, in Step 2 (E L-hat_n <= 2 C_d C0 sqrt n via P[T > j] <= C0 j^{-1/2}) and in Step 3(i) (the QV lower bound v0 (n - 2 U(x1) C0 sqrt n)), an elementary persistence bound for the free walk L (called F1 in the record, 'elementary persistence bound' in AUTO-10); no DEP supplies it (eq:2.10 gives only oscillation, Doob is a different input, eq:3.4/eq:3.9 give E[1/U(L-hat_j)] = P[T > j] but not its size). Without it the divergence of sum_n P[A_n and B_n] does not follow from the DEPS; a sorry-free Lean route would have to assume or prove it with no node to carry it. The extra EDGE to eq:2.10 is not needed by the cited steps (it is replaced by the persistence bound; delete it) (Fix F32)
PASS lem:3.12
PASS def:IsQMostGeodesic
PASS def:3.5#unique-if-exists
PASS bg25:lem4.6#Tm-cutvertices
PASS bg25:lem4.6#path-visits-cut
PASS bg25:lem4.6#finite-geodesics
PASS bg25:lem4.6#consistency
PASS bg25:lem4.6#glue
PASS lem:3.6#rightmost-case
PASS lem:3.6
PASS def:qSideMap
PASS bg25:eq4.7
PASS prop:3.7#tauR-finite
PASS bg25:eq4.8
FAIL bg25:eq4.8#mk-to-infinity: locators L2610-L2616 (STATEMENT_SOURCE, PROOF_SOURCE, four EDGEs) fall in the closing words of the proof and the heading of BG25 Section 5; the argument 'T_m < infinity, (4.8) and tau_k^R -> infinity imply m_k -> infinity' is at L2598-L2606 (L2601-L2604) (Fix F16)
PASS bg25:lem4.13#El-r
PASS bg25:lem4.13#markov-past-future
PASS bg25:lem4.13#walk-law
PASS bg25:lem4.13#boltzmann
PASS bg25:lem4.13
PASS bg25:eq4.9
PASS bg25:lem4.14#geodesic-in-submap
PASS bg25:lem4.14#apply-lem2.19
PASS bg25:lem4.14
PASS bg25:eq4.10
PASS bg25:lem4.15#Zprime-determines
PASS bg25:lem4.15#monotone
PASS bg25:eq4.11
PASS bg25:eq4.12
PASS bg25:lem4.15#tail-invariance
PASS bg25:lem4.15#hewitt-savage
PASS bg25:lem4.15
PASS bg25:prop4.7#Ms-def
PASS bg25:eq4.13#Ek
PASS bg25:prop4.7#on-Ek-determined
PASS bg25:eq4.14
FAIL bg25:prop4.7#martingale-limit: locators L2590-L2598 are the T_m / min{L,-R} >= m_k deduction; the sentence 'By Lemma 4.15 and the backward martingale convergence theorem ...' is L2585-L2587 (Fix F17)
FAIL bg25:prop4.7#P-Ek-to-1: locators L2598-L2622 run into BG25 Section 5; the argument (A_{T_m} and B_{T_{m-1}} give the +1 increments, then m_k -> infinity, then P[E_k] -> 1) is L2587-L2606 (Fix F18)
FAIL bg25:prop4.7#finite-s-independence: locators L2590-L2620 cut across the martingale sentence and run into Section 5; the limit k -> infinity in (4.14) and the conclusion E[X^L X^R] = E[X^L] E[X^R] are L2604-L2609 (Fix F19)
FAIL bg25:prop4.7#s-to-infinity: locators L2620-L2622 are the heading of BG25 Section 5; 'As s -> infinity, M^L_s and M^R_s increase to M^L and M^R ... Sending s -> infinity now concludes the proof' is L2609-L2614 (Fix F20)
PASS prop:3.7#sides-defined
PASS prop:3.7#rightmost-case
FAIL bg25:prop4.7: PROOF_SOURCE and the EDGE locator to #s-to-infinity end at L2622 (BG25 Section 5 heading); the proof of Proposition 4.7 ends at L2614 (Fix F21)
PASS prop:3.7
PASS def:IsBead
PASS def:firstBead
PASS def:3.13#first-bead-is-bead
PASS lem:3.14#T-def
PASS lem:3.14#D-from-T
PASS lem:3.14#D-implies-events
PASS lem:3.14#events-imply-D
PASS lem:3.14#T-edge-count
PASS eq:3.12
PASS eq:3.13
PASS eq:3.14
PASS lem:3.14

## 2. Coverage verdicts

PASS cov:ext:doob-lp-maximal
PASS inv:heading:L1370
PASS inv:cite:L1380:BG25
PASS inv:cite:L1382:BG25
PASS inv:cite:L1385:BG25
PASS inv:cite:L1387:BG25
PASS inv:heading:L1391
PASS inv:cite:L1399:BD94
PASS inv:cite:L1400:BD94
PASS inv:eq:3.1
PASS inv:cite:L1412:BD94
PASS inv:eq:3.2
PASS inv:cite:L1422:BD94
PASS inv:cite:L1424:BG25
PASS inv:eq:3.3
PASS inv:eq:3.4
PASS inv:definition:3.1
PASS inv:cite:L1464:BD94
PASS inv:cite:L1466:BD94
PASS inv:cite:L1534:BG25
PASS inv:definition:3.2
PASS inv:proposition:3.3
PASS inv:remark:3.4
PASS inv:cite:L1572:AG21
PASS inv:cite:L1578:DMS21
PASS inv:definition:3.5
PASS inv:lemma:3.6
PASS inv:proposition:3.7
PASS inv:cite:L1623:BG25
PASS inv:cite:L1627:BBGW26
PASS inv:heading:L1633
PASS inv:cite:L1635:BG25
PASS inv:cite:L1637:BG25
PASS inv:lemma:3.8
PASS inv:eq:3.5
PASS inv:cite:L1681:BG25
PASS inv:proof:L1685
PASS inv:cite:L1748:BG25
PASS inv:cite:L1750:BG25
PASS inv:cite:L1755:BG25
PASS inv:cite:L1757:BG25
PASS inv:cite:L1758:BG25
PASS inv:cite:L1760:BG25
PASS inv:cite:L1763:BG25
PASS inv:lemma:3.9
PASS inv:proof:L1771
PASS inv:cite:L1780:Fel71
PASS inv:eq:3.6
PASS inv:cite:L1787:Fel71
PASS inv:eq:3.7
PASS inv:cite:L1791:BG25
PASS inv:lemma:3.10
PASS inv:cite:L1793:CC08
PASS inv:eq:3.8
PASS inv:eq:3.9
PASS inv:cite:L1809:BG25
PASS inv:lemma:3.11
PASS inv:proof:L1829
PASS inv:cite:L1829:DW20
PASS inv:cite:L1836:DW20
PASS inv:cite:L1838:BG25
FAIL inv:lemma:3.12: the disposition lists both routes of Lemma 3.12 but not the node that the repaired direct route needs (F33), so a node of the slice would again have no coverage item (Fix C13)
PASS inv:eq:3.10
PASS inv:proof:L1846
PASS inv:cite:L1846:BG25
PASS inv:cite:L1847:BG25
PASS inv:cite:L1849:BG25
PASS inv:proof:L1852
PASS inv:cite:L1852:BG25
PASS inv:cite:L1853:BG25
PASS inv:cite:L1854:BG25
PASS inv:proof:L1856
PASS inv:cite:L1856:BG25
PASS inv:cite:L1857:BG25
PASS inv:heading:L1861
PASS inv:proof:L1864
PASS inv:cite:L1865:BG25
PASS inv:cite:L1867:BG25
PASS inv:cite:L1872:BG25
PASS inv:cite:L1873:BG25
PASS inv:cite:L1884:BG25
PASS inv:cite:L1885:BG25
PASS inv:cite:L1888:BG25
PASS inv:cite:L1889:BG25
PASS inv:cite:L1891:BG25
PASS inv:heading:L1896
PASS inv:figure:5
PASS inv:definition:3.13
PASS inv:lemma:3.14
PASS inv:eq:3.11
PASS inv:proof:L1944
PASS inv:eq:3.12
PASS inv:eq:3.13
PASS inv:eq:3.14
PASS inv:cite:L3348:DW20
PASS inv:cite:L3349:DW20
PASS inv:proof:L3353
PASS inv:cite:L3353:DW20
PASS inv:eq:B.1
PASS inv:cite:L3365:DW20
PASS inv:cite:L3366:DW15
PASS inv:cite:L3371:MP10
PASS inv:cite:L3372:DW20
PASS inv:cite:L3374:DW20
PASS inv:cite:L3375:DW20
PASS inv:cite:L3376:DW15
PASS inv:cite:L3381:DW20
PASS inv:cite:L3382:DW15
PASS inv:cite:L3383:DW15
PASS inv:cite:L3387:DW15
PASS inv:cite:L3396:DW15
PASS inv:eq:B.2
PASS inv:eq:B.3
PASS inv:cite:L3411:DW15
PASS inv:eq:B.4
PASS inv:eq:B.5
PASS inv:eq:B.6
PASS inv:eq:B.7
PASS inv:eq:B.8
PASS inv:cite:L3452:Fel71
PASS inv:eq:B.9
PASS inv:cite:L3458:DW20
PASS inv:cite:L3463:DW20
PASS inv:cite:L3468:RY99
PASS inv:eq:B.10
FAIL inv:L1393:Tk-finite: SOURCE L1393-L1398 is the introduction of Z-hat; the finiteness statement is L1410-L1414 (same defect as eq:3.1#Tk-finite) (Fix C1)
FAIL inv:L1416:U-basic: SOURCE L1416-L1418 does not contain 'In particular, U(0) = 1' (L1423) (same defect as eq:3.2#U-basic) (Fix C2)
FAIL inv:L1423:kernel-law: SOURCE L1423-L1426 is the remark on U, not the sentence asserting that (3.3) is a transition function (L1429-L1436) (same defect as eq:3.3#kernel-stochastic) (Fix C3)
PASS inv:L1448:R-law-differs
PASS inv:L1453:no-missing-claim
PASS inv:L1472:structure-claims
PASS inv:L1485:lambda0-right
PASS inv:L1493:remark-lower-left
PASS inv:L1504:remark-R-domination
PASS inv:L1510:remark-upper-right
PASS inv:L1520:remark-right-boundary
PASS inv:L1524:remark-left-boundary
PASS inv:L1537:expectation
FAIL inv:L1553:cut-equivalent: SOURCE L1553-L1556 omits L1557 ('or removing v disconnects M-hat'), the asserted half of the equivalence (Fix C4)
PASS inv:L1564:role-3.3
PASS inv:L1583:easy-consequence
PASS inv:L1595:def35-clear
PASS inv:L1630:roadmap
PASS inv:L1740:reduction
PASS inv:L1757:adapt-roadmap
PASS inv:L1760:U-intro
PASS inv:L1791:lem310-intro
PASS inv:L1872:change-1
PASS inv:L1876:change-1-edge
PASS inv:L1884:change-2
PASS inv:L1888:change-3
PASS inv:L1889:change-4
PASS inv:L1891:change-5
PASS inv:L1893:rightmost
PASS inv:L1896:sec34-intro
PASS inv:L1918:bead-example
PASS inv:L1923:first-bead
PASS inv:L1949:T-def
PASS inv:L1958:implies-events
PASS inv:L1973:converse
PASS inv:L1980:T-edges
PASS inv:L2007:face-step
PASS inv:L3347:appB-intro
PASS inv:L3361:T-normalized
PASS inv:L3365:p-equals-1
PASS inv:L3374:Kplus
PASS inv:L3378:law-identification
PASS inv:L3430:U-eq
PASS inv:L3447:tau-eta
PASS inv:L3456:limit
PASS inv:L3470:T-prime
FAIL cov:ext:wald: SOURCE L1771-L1779 is the Wiener-Hopf sentence of the proof of Lemma 3.9, which does not invoke Wald; the source's invocation of Wald's identity is in Appendix B at L3453-L3457 (B.9); Wald at L1771-L1779 occurs only in the adopted re-route (Fix C5)
FAIL cov:ext:strong-markov-walk: SOURCE L1393-L1395 is not the use site (the 'T_k almost surely finite' parenthesis is L1410-L1412) (Fix C6)
PASS cov:ext:hewitt-savage
FAIL cov:ext:backward-martingale: SOURCE L2590-L2598 is not where backward martingale convergence is invoked; the sentence is L2585-L2587 (Fix C7)
PASS cov:bg25:lem4.9#Tm-def
PASS cov:bg25:lem4.9#char
FAIL cov:bg25:lem4.9#regeneration: SOURCE L1972-L1979 stops before the Markov-property sentence and conclusion (L1979-L1985) (Fix C8)
PASS cov:bg25:eq4.8
FAIL cov:bg25:eq4.8#mk-to-infinity: SOURCE L2610-L2616 is the end of the proof and the Section 5 heading; the argument is L2598-L2606 (Fix C9)
PASS cov:bg25:lem4.13#El-r
PASS cov:bg25:lem4.13#markov-past-future
PASS cov:bg25:lem4.13#walk-law
PASS cov:bg25:eq4.9
PASS cov:bg25:lem4.14#geodesic-in-submap
PASS cov:bg25:lem4.14
PASS cov:bg25:eq4.10
PASS cov:bg25:lem4.15#monotone
PASS cov:bg25:eq4.11
PASS cov:bg25:eq4.12
PASS cov:bg25:lem4.15#tail-invariance
PASS cov:bg25:lem4.15#hewitt-savage
PASS cov:bg25:prop4.7#Ms-def
PASS cov:bg25:eq4.13#Ek
PASS cov:bg25:prop4.7#on-Ek-determined
PASS cov:bg25:eq4.14
FAIL cov:bg25:prop4.7#martingale-limit: SOURCE L2590-L2598 is the T_m / m_k deduction; the martingale sentence is L2585-L2587 (Fix C10)
FAIL cov:bg25:prop4.7#finite-s-independence: SOURCE L2590-L2620 runs into Section 5; the step is L2604-L2609 (Fix C11)
FAIL cov:bg25:prop4.7#s-to-infinity: SOURCE L2620-L2622 is the Section 5 heading; the step is L2609-L2614 (Fix C12)
PASS cov:prop:4.1#proof

## 3. Fixes

### F1 eq:3.1#Tk-finite

```
STATEMENT_SOURCE: source/paper.txt#eq-3.1@L1410-L1414
PROOF_SOURCE: source/paper.txt#eq-3.1@L1410-L1414
EDGE: eq:1.9 | source/paper.txt#eq-3.1@L1410-L1412 | zero mean and finite variance of the steps of L
EDGE: ext:rw-oscillation | source/paper.txt#eq-3.1@L1410-L1412 | a non-degenerate mean-zero walk goes below every level, so each T_{k+1} < infinity
EDGE: ext:strong-markov-walk | source/paper.txt#eq-3.1@L1410-L1412 | iteration over k (T_{k+1} - T_k is the first strict descent of the post-T_k walk)
EDGE: def:ladderH | source/paper.txt#eq-3.1@L1410-L1412 | T_k is the k-th ladder epoch
```

### F2 eq:3.2#U-basic

```
STATEMENT_SOURCE: source/paper.txt#eq-3.2@L1423-L1423
PROOF_SOURCE: source/paper.txt#eq-3.2@L1423-L1423
EDGE: def:Weights.U | source/paper.txt#eq-3.2@L1423-L1423 | definition of U
EDGE: def:ladderH | source/paper.txt#eq-3.2@L1423-L1423 | H_0 = 0 and H_k >= k for the strict ladder heights
```

### F3 eq:3.3#kernel-stochastic

```
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
PROOF_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
EDGE: def:Weights.U | source/paper.txt#eq-3.3@L1429-L1436 | harmonic function
EDGE: def:Weights.nu | source/paper.txt#eq-3.3@L1429-L1436 | marginal nu_L of the first coordinate
EDGE: ext:bd94-conditioned | source/paper.txt#eq-3.3@L1422-L1422 | [BD94, Section 2]: U is the harmonic function of the conditioning
EDGE: eq:3.2#U-basic | source/paper.txt#eq-3.3@L1429-L1436 | U(x1) in (0,infinity) so that the ratio is defined
```

### F4 eq:3.3#markov-property

```
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3@L1429-L1436 | P-hat_z is the law of a time-homogeneous Markov chain
EDGE: eq:3.3-3.4.wd | source/paper.txt#eq-3.3@L1429-L1436 | the chain is well-defined
```

### F5 def:3.1#no-missing-edges-source-sink

delete the EDGE line(s) to `def:2.3#case-2b`

```
DEPS: def:3.1#lower-left-empty, def:3.1#upper-right-empty, def:2.3#case-1a, def:2.9
EDGE: def:3.1#lower-left-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | no lower-left missing edges
EDGE: def:3.1#upper-right-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | upper-right boundary empty infinitely often
EDGE: def:2.3#case-1a | source/paper.txt#def-3.1-remark@L1514-L1517 | Definition 2.3: a missing edge cannot stay on the upper-right boundary forever (cases of the procedure)
EDGE: def:2.9 | source/paper.txt#def-3.1-remark@L1516-L1519 | infinite union of the stages
```

### F6 def:3.1#inf-R-minus-infty

delete the EDGE line(s) to `ext:rw-oscillation`

```
DEPS: eq:2.10, def:3.1#R-dominated
EDGE: eq:2.10 | source/paper.txt#def-3.1-remark@L1504-L1506 | inf R = -infinity a.s. for the free walk (zero mean, finite variance)
EDGE: def:3.1#R-dominated | source/paper.txt#def-3.1-remark@L1506-L1510 | transfers inf R = -infinity from R to R-hat
```

### F7 def:3.1#L-to-infinity

```
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1527
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1527
```

### F8 def:3.2#separating

```
STATEMENT_SOURCE: source/paper.txt#def-3.2@L1554-L1557
PROOF_SOURCE: source/paper.txt#def-3.2@L1554-L1557
DEPS: def:CutVertex, lem:3.8#bwd-disconnect, lem:3.8
EDGE: def:CutVertex | source/paper.txt#def-3.2@L1554-L1557 | the definition being characterized
EDGE: lem:3.8#bwd-disconnect | source/paper.txt#def-3.2@L1554-L1557 | proved only for v = lambda-hat_n^- inside Lemma 3.8 (one direction)
EDGE: lem:3.8 | source/paper.txt#def-3.2@L1554-L1557 | every cut vertex v other than the source is some lambda_n^- with property 1 of Lemma 3.8, hence A_n and B_n, which is the hypothesis of lem:3.8#bwd-disconnect
```

### F9 lem:3.8#fwd-An

```
DEPS: lem:3.8#fwd-step, def:3.1#right-boundary-infinite, def:2.3#case-1b, lem:2.7, def:quadA, def:CutVertex
EDGE: lem:3.8#fwd-step | source/paper.txt#lem-3.8-proof@L1692-L1693 | step is (1,-1)
EDGE: def:3.1#right-boundary-infinite | source/paper.txt#lem-3.8-proof@L1692-L1694 | lambda_n lies on the right boundary of M-hat, the union of the M-hat_{0,n}
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1694-L1700 | checking the cases of Definition 2.3 forces Case (1)(b)
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1700-L1706 | Lemma 2.7(1) converts the boundary count to A_n
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1700-L1706 | A_n of (3.5)
EDGE: def:CutVertex | source/paper.txt#lem-3.8-proof@L1693-L1694 | property 1 (cut vertex) gives that lambda_n^- lies on the right boundary of M-hat
```

### F10 lem:3.8#fwd-Bn

```
DEPS: def:3.1#boundaries, def:2.3#case-1b, lem:2.7, def:quadB, def:3.1#left-boundary-infinite, def:CutVertex
EDGE: def:3.1#boundaries | source/paper.txt#lem-3.8-proof@L1706-L1709 | lambda_n^- lies on the left boundary
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1708-L1711 | Definition 2.3 and 2.9
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1710-L1712 | Lemma 2.7(1)
EDGE: def:quadB | source/paper.txt#lem-3.8-proof@L1710-L1712 | B_n of (3.5)
EDGE: def:3.1#left-boundary-infinite | source/paper.txt#lem-3.8-proof@L1706-L1709 | the left boundary consists of the edges that stay on the upper-left boundary
EDGE: def:CutVertex | source/paper.txt#lem-3.8-proof@L1707-L1710 | property 1 (cut vertex) gives that lambda_n^- lies on the left boundary of M-hat
```

### F11 lem:3.8#bwd-case1b

```
DEPS: lem:2.7, def:2.3#case-1b, def:quadA, def:Step
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1714-L1727 | Lemma 2.7(1) and (4)
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1717-L1722 | checking the cases of Definition 2.3
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1714-L1716 | A_n
EDGE: def:Step | source/paper.txt#lem-3.8-proof@L1717-L1720 | A_n forces the step (1,-1) (only step with second coordinate -1), so that Case (1) of Definition 2.3 applies
```

### F12 lem:3.8#bwd-disconnect

```
NOTE: SOURCE_GAP: S3-P5 (the source concludes "so lambda-hat_n^- is a cut vertex" from "removing lambda-hat_n^- disconnects M-hat" via the unproved equivalence of Definition 3.2; modelled here through the boundary-membership claims). Limit interchange j -> infinity (increasing union).
```

### F13 bg25:lem4.9#regeneration

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
EDGE: eq:3.3#markov-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1979-L1982 | Markov property at the deterministic time n
EDGE: lem:3.10 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | P-hat_x[Z restricted to [0,m] = p, L-hat >= x forever] = nu(p) U(l_m - x)/U(x) needs (3.8) for general s = l_m - x, not only s = 0
EDGE: eq:3.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | P-hat_x[L-hat >= x forever] = 1/U(x)
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1978 | conditioning on {T_m = n} equals conditioning on B_n
EDGE: def:IsQuadrantLaw | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | shifted walk under B_n is again of the form (3.3)-(3.4) from (0,0)
```

### F14 bg25:lem4.9

```
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1985
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1953 | T_m
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1971 | characterization of {T_m = n}
EDGE: bg25:lem4.9#regeneration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985 | law of the future
```

### F15 bg25:prop4.3#expectation-infinite

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2166
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2166
EDGE: lem:3.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | replaces BG25 Lemma 4.12
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | A_n
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | B_n
```

### F16 bg25:eq4.8#mk-to-infinity

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
EDGE: prop:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | T_m < infinity for every m
EDGE: prop:3.7#tauR-finite | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | tau_k^R finite
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | definition of m_k
EDGE: def:Step | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | tau_k^R >= k, so tau_k^R -> infinity (steps of R-hat >= -1)
```

### F17 bg25:prop4.7#martingale-limit

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587 | F_k decreasing, intersection trivial
EDGE: ext:backward-martingale | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587 | backward martingale convergence theorem
```

### F18 bg25:prop4.7#P-Ek-to-1

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2606
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2606
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2593 | step at T_m is (1,-1) (A_{T_m}) and B_{T_{m-1}} holds, so L-hat(T_m) >= L-hat(T_{m-1}) + 1 and -R-hat(T_m) >= -R-hat(T_{m-1}) + 1
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2593 | second statement: step (1,-1) at cut-vertex times
EDGE: bg25:eq4.8#mk-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2606 | m_k -> infinity
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2590 | strict running minimum of R-hat at T_m (A_{T_m}), replaces (4.2) by (3.5)
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2588-L2593 | B_{T_{m-1}}
```

### F19 bg25:prop4.7#finite-s-independence

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
EDGE: bg25:eq4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2606-L2609 | (4.14) on E_k
EDGE: bg25:prop4.7#martingale-limit | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2606-L2609 | k -> infinity limit in (4.14)
EDGE: bg25:prop4.7#P-Ek-to-1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2606 | 1_{E_k} -> 1 in probability
```

### F20 bg25:prop4.7#s-to-infinity

```
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
EDGE: bg25:prop4.7#finite-s-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | independence at every s
EDGE: bg25:prop4.7#Ms-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | monotone exhaustion by finite sets
EDGE: def:qSideMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | the pair (M-hat^L, M-hat^R) as random rooted maps
```

### F21 bg25:prop4.7

```
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2614
EDGE: bg25:prop4.7#s-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2614 | final conclusion
EDGE: bg25:lem4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2575 | [BG25, Lemma 4.14] with change (4)
EDGE: bg25:lem4.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2570 | [BG25, Lemma 4.13] with changes (2),(3)
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | [BG25, Lemma 4.15] with change (5)
EDGE: prop:3.7#tauR-finite | source/paper.txt#prop-3.7-proof@L1872-L1882 | change (1): tau_k^R of (4.7) finite
EDGE: bg25:lem4.9 | source/paper.txt#prop-3.7-proof@L1872-L1873 | [BG25, Lemma 4.9] remains unchanged
```

### F22 eq:B.9

```
DEPS: lem:3.11#tau-eta, ext:fel71-wiener-hopf, ext:wald, eq:B.8, eq:1.9
EDGE: lem:3.11#tau-eta | source/paper.txt#app-B@L3447-L3450 | tau-bar^x = T_{eta_x}
EDGE: ext:fel71-wiener-hopf | source/paper.txt#app-B@L3450-L3453 | E_0[H_1] < infinity, [Fel71, XVIII.5]
EDGE: ext:wald | source/paper.txt#app-B@L3453-L3457 | Wald's identity at eta_x (a stopping time of the ladder sequence with E[eta_x] = U(x) finite)
EDGE: eq:B.8 | source/paper.txt#app-B@L3453-L3457 | E_0[eta_x] = U(x) < infinity
EDGE: eq:1.9 | source/paper.txt#app-B@L3451-L3453 | L has i.i.d. steps of zero mean and finite variance by (1.9): the premise of the Wiener-Hopf finiteness of E_0[H_1] and of Wald
```

### F23 lem:3.11#U-eq-ladder-Wald

delete the EDGE line(s) to `eq:B.6`

```
SOURCE_CONCLUSION: U(x) = -C E_0[L(tau-bar^x)] for every x in Z>=0, with C = C(Omega) = 1/E_0[H_1] > 0
DEPS: eq:B.8, eq:B.9
EDGE: eq:B.8 | source/paper.txt#app-B@L3445-L3447 | U(x) = E_0[eta_x]
EDGE: eq:B.9 | source/paper.txt#app-B@L3453-L3457 | -E_0[L(tau-bar^x)] = E_0[eta_x] E_0[H_1]
```

### F24 lem:3.11#T-normalized

```
STATEMENT_SOURCE: source/paper.txt#app-B@L3363-L3364
PROOF_SOURCE: source/paper.txt#app-B@L3363-L3364
EDGE: eq:B.1 | source/paper.txt#app-B@L3363-L3364 | definition of T
EDGE: eq:1.9 | source/paper.txt#app-B@L3363-L3364 | zero mean, finite variances
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3363-L3364 | correlation rho used to decorrelate
```

### F25 eq:B.1

```
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3356-L3360 | abs(rho) < 1 (rho in (-1,0), (1.3)) is needed to divide by sqrt(1 - rho^2) (S3-P7)
EDGE: eq:1.9 | source/paper.txt#app-B@L3356-L3360 | sigma_L, sigma_R
```

### F26 lem:3.11

```
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1812-L1826
EDGE: def:diffusiveWalk | source/paper.txt#lem-3.11@L1812-L1818 | the re-scaled walk
EDGE: def:conditionedLimitPath | source/paper.txt#lem-3.11@L1821-L1826 | the limit
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.11@L1812-L1814 | P-hat_(0,0)
EDGE: lem:3.11#apply-T-prime | source/paper.txt#app-B@L3470-L3475 | final conversion
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3353-L3360 | abs(rho) < 1 (rho in (-1,0)) is used to define T and T-prime (S3-P7)
```

### F27 def:conditionedLimitPath

```
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1821-L1826
EDGE: ext:bessel3 | source/paper.txt#lem-3.11@L1823-L1826 | the Bessel process A
EDGE: eq:1.9#rho | source/paper.txt#lem-3.11@L1823-L1826 | rho in (-1,0)
```

### F28 bg25:lem4.12#EN-prob

```
EDGE: lem:3.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2108-L2116 | replaces BG25 Lemma 4.11: the limit has positive probability within eps of every continuous f from (0,0) (support of (A, rho A + sqrt(1-rho^2) B))
EDGE: eq:1.9#rho | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2108-L2116 | abs(rho) < 1 so that B is not degenerate and the support of the limit is the whole half-plane region (S3-P7/P8)
```

### F29 lem:3.10

```
STATEMENT_SOURCE: source/paper.txt#lem-3.10@L1793-L1801
EDGE: ext:cc08-lemma4.1 | source/paper.txt#lem-3.10@L1793-L1801 | cited statement
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.10@L1793-L1801 | the law P-hat_(x,y)
EDGE: def:Weights.U | source/paper.txt#lem-3.10@L1793-L1801 | U
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.10@L1793-L1801 | U(x) > 0
```

### F30 lem:3.9#route-paper

delete the EDGE line(s) to `eq:3.6`

```
DEPS: eq:3.7
EDGE: eq:3.7 | source/paper.txt#lem-3.9-proof@L1787-L1790 | conclusion of the proof
```

### F31 lem:3.9#route-ladder-law

```
EDGE: ext:wald | source/paper.txt#lem-3.9-proof@L1771-L1779 | identities for E[H_1] from the exact ladder law
EDGE: eq:1.9 | source/paper.txt#lem-3.9-proof@L1771-L1779 | variance and mean of nu
EDGE: def:ladderH | source/paper.txt#lem-3.9-proof@L1771-L1775 | ladder heights
EDGE: def:Weights.U | source/paper.txt#lem-3.9-proof@L1771-L1790 | renewal function
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.9-proof@L1771-L1790 | upper bound U(x) <= floor(x)+1 only; the lower bound U(x) >= (x+1)/E[H_1] is derived inside the route from the exact ladder law
EDGE: def:Weights.nu | source/paper.txt#lem-3.9-proof@L1771-L1779 | nu_1 = nu(1,-1)
```

### F32 lem:3.12#route-direct

delete the EDGE line(s) to `eq:2.10`; the new node is `### F33 new lem:3.12#persistence-bound`

```
DEPS: def:IsQuadrantLaw, eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, def:quadA, def:quadB, def:Weights.nu, eq:1.9, ext:doob-lp-maximal, lem:3.12#persistence-bound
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
EDGE: lem:3.12#persistence-bound | source/paper.txt#lem-3.12@L1839-L1845 | Steps 2 and 3(i) of the cited design record: the bound E L-hat_n <= C sqrt n (Step 2) and the lower bound on the quadratic variation (Step 3(i)) both use P[T > j] <= C0 j^{-1/2}
```

### F33 new lem:3.12#persistence-bound

```
NODE: lem:3.12#persistence-bound
KIND: step
TITLE: Persistence bound P[T > n] <= C0 n^{-1/2} for the first strict descent time of L (direct route of Lemma 3.12)
STATEMENT_SOURCE: source/paper.txt#lem-3.12@L1839-L1845
PROOF_SOURCE: review/plans/fluctuation-design.md#part-III-lemma-3.12@L121-L152
CONTRACT_ID: C.lem.3.12.persistence-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L is the first coordinate of the encoding walk, with i.i.d. steps of zero mean and finite variance (1.9)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: there is a constant C0 = C0(Omega) such that, for the first strict descent time T = T_1 of L from 0 (3.1), P[T > n] <= C0 n^{-1/2} for all n >= 1
CONSTANT_SCOPE: C0 depends only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, def:ladderH, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#lem-3.12@L1839-L1845 | zero mean and finite variance of the steps of L
EDGE: def:ladderH | source/paper.txt#lem-3.12@L1839-L1845 | T is the first strict descent epoch T_1 of (3.1)
EDGE: def:Weights.nu | source/paper.txt#lem-3.12@L1839-L1845 | the step law (a <= 1, nu_1 = nu(1,-1) > 0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Ingredient (F1) of the pinned design record (Steps 1-3 of Part III), named 'elementary persistence bound' in ERRATA AUTO-10; part of the adopted re-route only (not a source claim). Consumers: lem:3.12#route-direct.
```

### C1 inv:L1393:Tk-finite

```
SOURCE: source/paper.txt#L1393-Tk-finite@L1410-L1414
```

### C2 inv:L1416:U-basic

```
SOURCE: source/paper.txt#L1416-U-basic@L1423-L1423
```

### C3 inv:L1423:kernel-law

```
SOURCE: source/paper.txt#L1423-kernel-law@L1429-L1436
```

### C4 inv:L1553:cut-equivalent

```
SOURCE: source/paper.txt#L1553-cut-equivalent@L1554-L1557
```

### C5 cov:ext:wald

```
SOURCE: source/paper.txt#lem-3.9-proof@L3450-L3457
```

### C6 cov:ext:strong-markov-walk

```
SOURCE: source/paper.txt#eq-3.1@L1410-L1412
```

### C7 cov:ext:backward-martingale

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
```

### C8 cov:bg25:lem4.9#regeneration

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
```

### C9 cov:bg25:eq4.8#mk-to-infinity

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
```

### C10 cov:bg25:prop4.7#martingale-limit

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
```

### C11 cov:bg25:prop4.7#finite-s-independence

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
```

### C12 cov:bg25:prop4.7#s-to-infinity

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
```

### C13 inv:lemma:3.12

```
DISPOSITION: NODE lem:3.12, lem:3.12#route-paper, lem:3.12#route-direct, lem:3.12#persistence-bound
```
