# Global root-closure review

REVIEWER: reviewer-global/sonnet
SCOPE: all 35 theorem roots of graph/anchor-table.md traced backward through the merged DEPGRAPH.md (557 nodes) and DEPGRAPH_COVERAGE.md (597 items); task 5 records (9 PROPOSED nodes, 2 PROPOSED coverage items, the AUTO-17 changes listed in graph/GLOBAL_REVIEW_NOTES.md, and the two adopted re-routes that contain them).
SPANS RE-READ: paper.txt L175-L260, L288-L510, L510-L1368 (Sections 1-2.3), L1369-L2030 (Section 3), L2031-L2700 (Sections 4.1-4.4), L3144-L3345 (Appendix A), L3346-L3479 (Appendix B); bg25-v2.txt L2739-L2890 (proof of Theorem 1.4); ERRATA.md in full; the cited lines of review/plans/local-limit-design.md (L20-L80) and review/plans/fluctuation-design.md (L25-L165, all lines cited by the routes and re-route-only steps). Not read: Lean bodies, Internal/, Infrastructure/, tools/ref/, STATUS.md, the rest of review/plans/. Sections 4.5 (L2700-L3143) and KMSW19 section 2 were not re-read; the slice E and slice A reviews are relied on for them (stated here as a limit of this review).
DEPTH: backward traces were done node by node for thm:1.6, thm:1.7.i-iv, prop:1.8.v, prop:1.8.exists_y/exists_z/law_z (closure and premises), prop:3.3 (including lem:3.12 both routes), lem:3.11, lem:2.14, lem:4.12, prop:4.1 (law-statement routes); for the other roots the root record, its assembly records and the closure shape were checked against the source, with the nodes deeper in the closure spot-checked (14 random EDGE locators against the source text).

MECHANICAL CHECKS (Python, read-only):
- 557 nodes, no duplicate IDs; 597 coverage items; every inventory item (392) has a coverage item; every NODE disposition resolves; every node occurs in some disposition; 165 EXCLUDED items, all with reasons of the kinds the spec allows (R2 exclusions, attribution, figures, headings, feeds no root).
- No dangling DEPS/ROUTES/ROUTE_FOR; DEPS and EDGE IDs agree one-to-one for every node (557/557); every EDGE has exactly three fields; no `|` inside a rationale.
- Every route node is listed in its owner's ROUTES and its ROUTE_FOR is the owner; no non-route node has ROUTE_FOR.
- No cycle in DEPS union ROUTES.
- FROZEN_*: exactly 91 nodes carry them, the set equals the header FROZEN_ANCHORS; all 91 equal the manifest (file, decl, ABI hash, contract id and version); the 35 roots are `theorem|proposition|lemma|corollary` kinds; every non-anchor has `-` in all four FROZEN_* fields.
- All STATEMENT_SOURCE, PROOF_SOURCE and EDGE locators parse and lie inside their file.
- Reachability: all 557 nodes reach a root. Counting DEPS only (routes excluded) 74 nodes are reached only through ROUTES; every one of them lies in the closure of an alternative route (listed in section 3).

TALLY: roots 33 PASS / 2 FAIL (35); task 5 records 17 PASS / 4 FAIL (21 lines in section 2, 6 of them coverage items); 12 fixes (F1-F12), of which 2 are new nodes (F4, F6).

Identity: all 35 roots match the manifest and the cited rulings (R4, AUTO-5, AUTO-8, AUTO-12, AUTO-14); the four source-statement fields of each root were reconstructed from the paper text and agree with the node (the only differences are the stated rulings: for-every-measurable-version, existence of every x_k, positive-total-weight premise, a.s.-defined conjuncts).

## 1. Root verdicts

PASS thm:1.6
PASS thm:1.7.i
PASS thm:1.7.ii
PASS thm:1.7.iii
PASS thm:1.7.iv
PASS prop:1.8.exists_y
PASS prop:1.8.exists_z
PASS prop:1.8.i
PASS prop:1.8.ii
PASS prop:1.8.iii
PASS prop:1.8.iv
FAIL prop:1.8.v: the application of Proposition 3.7 (conditional on the map being the quadrant map) is made inside M-hat_{0,inf}; the premise "(M-hat_{0,inf}, lambda_0) has the law of the quadrant map" (Prop 4.1, n = 0) is not a DEP of the application node prop:1.8.v#apply-prop-3.7; it is only reached through arg:4.9 (Fix F1)
PASS prop:1.8.law_z
PASS thm:2.5
PASS cor:2.6
PASS prop:2.11.exists
PASS prop:2.11.limit
PASS prop:2.11.limit_properties
PASS lem:2.13.boundaries
PASS lem:2.13.submap
PASS lem:2.14
PASS lem:2.15.right
PASS lem:2.15.left
PASS lem:2.18
PASS lem:2.19.leftmost
PASS lem:2.19.rightmost
PASS eq:3.3-3.4.wd
PASS prop:3.3
PASS lem:3.6
PASS prop:3.7
PASS lem:3.11
PASS lem:3.14
PASS prop:4.1
FAIL lem:4.12: same defect as prop:1.8.v: lem:4.12#independence-sides applies Prop 3.7 to M-hat_{0,inf} without Prop 4.1 as a premise-supplying DEP (Fix F2)
PASS lem:4.7

Notes on the PASS roots that carry a caveat (no fix needed, recorded for the orchestrator):
- thm:1.6 / thm:1.7.*: the unproved bridge "one sequence {w_j} reached from every x_k, k in Z" (Def 1.5(1)) is modelled by the SOURCE_GAP node thm:1.6#common-sequence; the proof in BG25 and the paper only treats k in [-K,K]. Correctly not supplied. DEPS from thm:1.6#all-K and thm:1.6#uniqueness to it are right.
- thm:1.7.iii: X(k)-X(k-1) <= -1 needs x_{k-1} -> x_k to be a non-missing edge of M_{0,inf}, true only for k >= 1 (thm:1.7.iii#edge); consistent with the statement.
- thm:1.7.iv: the only use of (1.3)-(1.4) in Section 4 (Remark 4.0) is at thm:1.7.iv#weights-witness, and asm:weights is a DEP of the assembly. The first bead of M-hat_{0,inf} is transferred to the quadrant law through prop:4.1 (thm:1.7.iv#bead-positive): premise supplied at the application.
- prop:3.3: the closure includes every def:3.1 claim (no missing edges, inf R-hat = -infinity, L-hat -> infinity, left and right boundary), so the notion "cut vertex" is defined before Lemma 3.8 is applied. Lemma 3.12 has two routes; the paper route carries the S3-P8 SOURCE_GAP (support theorem, P[E_N] > 0 for each N), and the direct route is defective as modelled (F5-F8). The root still stands on the paper route plus its documented gap; the direct route needs F5-F8 before it can be relied on.
- lem:3.11 reaches ext:dw20-thm2, ext:dw15, ext:wald, ext:fel71-wiener-hopf, ext:bessel3, ext:reflection-principle; (1.3) enters through eq:1.9#rho.
- lem:2.14: closure contains prop:2.11.exists/limit for Omega and, through claim:2.13#dual-properties, the same results for Omega*; the transfer of the constants c1, c2, alpha to E(n_k, r, l) under nu* is modelled (lem:2.14#probability-transfer).
- lem:2.15.left depends on lem:2.14 and on the Omega* instance of lem:2.15.right; lem:2.19.rightmost on lem:2.19.leftmost for Omega*; no cycle.
- prop:4.1: the two-statement structure is right (independence statement via the reflection at tau_1; law statement with the AND-ed R-coordinate step and an OR over the first-coordinate routes). The paper route depends on ext:ber93, whose statement no auditor has read (section 5).

## 2. Reviewer-added records

PASS claim:1.3.xk-directed-path
PASS lem:A.1#A5-route-paper
FAIL lem:A.1#A5-route-truncation: its ingredient lem:A.1#pigeonhole-mass is the untruncated Chebyshev pigeonhole under nu (PROOF_SOURCE: paper L3251-L3254), but the design (M3, M5, L60-L65) needs the pigeonhole under the truncated law nu_y with the same x* used for the no-excursion event, and then the change of measure back to nu through nu(B_y)^{i'} (M5). Neither the truncated pigeonhole nor the transfer step is a DEP, so the DEPS do not prove the owner (Fix F3, F4, F5)
PASS lem:A.1#truncation-drift
PASS lem:A.1#no-excursion
PASS lem:A.1#A5-assembly
PASS lem:A.1#part3-lower
PASS eq:A.10
PASS ext:sto67-llt
PASS rem:2.10#half-plane-backward
FAIL lem:3.12#persistence-bound: PROOF_SOURCE L121-L152 is the use site (Steps 2 and 3(i) of Part III); the proof of P[T > n] <= C0 n^{-1/2} is Lemma F1, L40-L53 of fluctuation-design.md, which also uses Wald for the stopped walk (S2, L33-L34); ext:wald is not a DEP (Fix F8)
PASS thm:1.6#common-sequence
FAIL prop:4.1#bcomb-ladder-law: the cited proof (design Lemma F4, L65-L72) uses "by F2, sigma_e < infinity a.s." (the skip-free-up walk reaches every level above, from limsup L = +infinity); this is ext:rw-oscillation, which is not a DEP (eq:3.1#Tk-finite gives only the descending epochs) (Fix F9)
FAIL lem:3.12#route-direct: the proof in Part III uses (K1), (K2), (K3), (K4) of Part II (design L97-L107), all of which rest on the subadditivity U(x+y) <= U(x) + U(y) (design Lemma F5(c), L78-L80) giving abs(U(x+a) - U(x)) <= abs(a)+1; this fact is neither a DEP nor inside eq:3.2#U-basic (only U(0) = 1, U nondecreasing, U(x) <= floor(x)+1). The EDGE locators cite the paper statement L1839-L1845 instead of the design lines where each ingredient is used, and PROOF_SOURCE L121-L152 omits L94-L109 (Fix F6, F7)
PASS prop:4.1#law-route-bcomb
PASS inv:eq:A.10
PASS inv:cite:L3251:Sto67
PASS inv:L3251:A5-part3
PASS cov:ext:doob-lp-maximal
PASS inv:eq:2.14
PASS cov:ext:wald

Reasons for the PASS verdicts that were not trivial:
- lem:A.1#A5-route-paper: its DEPS are the former DEPS of the assembly; they prove the owner as printed (cheap parts, part 3 by the LLT route, exit probability o(1/n) from (A.13)-(A.14), exit only in part 3); small n is handled by lem:A.1#small-n in eq:A.5.
- lem:A.1#truncation-drift and #no-excursion: the stated bounds are those of M1-M2 and M4 (L57-L64); the window 1/(2+eta) < gamma < alpha - 1/2 is non-empty exactly because of the lemma's alpha range. Hoeffding at fixed times plus a union bound is a legitimate replacement for the maximal inequality; ext:hoeffding is a DEP.
- lem:A.1#part3-lower / eq:A.10: each now has one route (route-sto67, eq:A.10#route-ros70), the paper's, and the notes say the re-route lives at the assembly. No orphan: no node mentions the removed ids (route-pigeonhole, route-mz-doob, ext:marcinkiewicz-zygmund).
- claim:1.3.xk-directed-path and thm:1.6#common-sequence: both are correct SOURCE_GAP nodes; neither adds an argument. The first has DEPS def:xk, def:M0inf; the infinite-length requirement is supplied in the consumer chain by prop:2.11.limit_properties (no sink), which thm:1.6#common-sequence has as a DEP.
- rem:2.10#half-plane-backward: faithful to the "Similarly" paragraph (L902-L904); the infinite upper-right boundary needs inf R(-n) = -infinity (eq:2.10) and Lemma 2.7(1), (3), (4), and the union over starting times uses the identification (def:2.9#identification); DEPS match.
- prop:4.1#law-route-bcomb: as the route of a first-coordinate law statement it proves what the owner needs (the AND-ed R-coordinate step is separate); its closure contains bcomb-identity, bcomb-weights, and (via bcomb-identity) bcomb-ladder-law, which is FAIL for F9 only.
- inv:eq:2.14: display (2.14) is at L1183-L1198 (split across lines); the two nodes named are def:Weights.lawMLR and its well-definedness step. cov:ext:doob-lp-maximal: source L1839-L1845 is the Lemma 3.12 statement, the only place the route that invokes Doob is attached; acceptable, but the external's own record is wrong (F10).

## 3. Other findings

O1 (unreachable nodes). None. All 557 nodes reach a root. 74 nodes are reached only through ROUTES; each is legitimately kept as an alternative: prop:4.1#law-route-ber93 closure 53, prop:4.1#law-route-bcomb 49 (the two overlap with the common closure), lem:A.1#A5-route-paper 20, lem:A.1#A5-route-truncation 15, lem:3.12#route-paper 14, thm:2.5 routes 5, prop:2.11 routes 15, lem:3.9 routes 6, lem:A.1#route-sto67 3, eq:A.10#route-ros70 2, lem:3.12#route-direct 3.

O2 (conjunctive template edge). prop:2.11#maps-local-limit has DEPS ext:ghs20-prop3.16. DEPS is conjunctive, so the general-weights local limit then formally requires the uniform-triangulation theorem [GHS20, Prop 3.16], which is a template of the argument, not an input. The slice B reviewer kept the edge because spec section 5 lists the node. Recommended: delete the edge (Fix F12) and mark the node's coverage as "feeds no root" (spec section 1), or keep it as a documented template reference outside DEPS. This is a decision for the orchestrator, not a topology failure of any root.

O3 (ext:doob-lp-maximal is misstated). The only consumer is lem:3.12#route-direct, which uses the weak-type maximal inequality P[max_{j<=n} M_j >= lambda] <= E[M_n]/lambda for a non-negative submartingale (design Step 2, L131-L132), not the L^p form recorded in the node; the NOTE ("AUTO-11 route for [Ros70]") is stale after AUTO-17 (Fix F10).

O4 (lem:3.9#route-ladder-law has the same missing ingredient as F9). Its DEPS do not include ext:rw-oscillation or ext:strong-markov-walk although the exact ladder law proof (design Lemma F4 and F3, L61-L72) uses upward first-passage finiteness and i.i.d. ladder increments; its PROOF_SOURCE L25-L27 is the decision paragraph D3, not the proofs (L65-L90, Lemma F4 and F5(d), (e)). The owner lem:3.9 is not on any root's PROOF path except the paper route of lem:3.12 (OR with route-direct); marked as a fix because the same defect is a FAIL elsewhere (Fix F11).

O5 (premise at the application of a conditional result, global pattern). Proposition 3.7 is stated for the quadrant map. It is applied at three places in the proofs: lem:4.5#four-tuple (premise supplied by bg25:lem5.2, whose law-hat step depends on prop:4.1: correct), prop:1.8.v#apply-prop-3.7 and lem:4.12#independence-sides (premise not a DEP, F1, F2). The paper does not state the premise at the last two places; S4-P8 already flags the neighbouring distance comparison. The fixes add the DEP and keep the existing SOURCE_GAP.

O6 (EDGE locator convention for design-record routes). The EDGE lines of lem:3.12#route-direct all cite paper.txt#lem-3.12@L1839-L1845, the statement of the owner, for ingredients that are used in the design record. For routes whose PROOF_SOURCE is a CORPUS record the use site is a design-record line; F7 replaces them. The other adopted routes (lem:A.1#A5-route-truncation, prop:4.1#law-route-bcomb, prop:4.1#bcomb-*) already do this.

O7 (coverage). No exclusion contradicts a proof dependence: the exclusions of Remark 2.4 first paragraph, "(inv:L1876:change-1-edge) although not needed in the proof", the BD94 attributions (ext:bd94-conditioned is still a node), and the figures were checked. The first paragraph of Remark 2.4 is excluded as an explanation; the consequence used (not every left boundary vertex has an outgoing edge, hence the enumeration {x_k}) is carried by def:xk and AUTO-3/AUTO-8.

O8 (ext:wald coverage item). cov:ext:wald is named by its first use-site L3450-L3457 (Appendix B), though the item id mentions lem-3.9-proof; harmless.

## 4. Fixes

### F1 prop:1.8.v#apply-prop-3.7

```
DEPS: prop:3.7, prop:4.1, prop:1.8.v#sides-of-P0, prop:1.8.v#X-determined, prop:1.8.v#Y-determined
EDGE: prop:3.7 | source/paper.txt#proof-prop-1.8-v@L2648-L2649 | 'Property (v) then follows from the q-most case of Proposition 3.7'
EDGE: prop:4.1 | source/paper.txt#proof-prop-1.8-v@L2640-L2649 | Proposition 3.7 is a statement about the quadrant map: that (M-hat_{0,inf}, lambda_0) has the law of the quadrant map is Prop 4.1 with n = 0, which discharges the premise of the application
EDGE: prop:1.8.v#sides-of-P0 | source/paper.txt#proof-prop-1.8-v@L2643-L2646 | the two families lie on the two sides of P^q_{x_0}
EDGE: prop:1.8.v#X-determined | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | X on [0,inf) determined by P^q_{x_k}
EDGE: prop:1.8.v#Y-determined | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | Y determined by P^q_{y_k}
NOTE: SOURCE_GAP: S4-P8(ii),(iii): applying Prop 3.7 needs (ii) that distances and q-most geodesics computed inside the right (resp. left) side M^R (resp. M^L) of P^q_{x_0} equal those in M-hat (a detour through the other side cannot be shorter than the segment of P^q_{x_0} it replaces) and (iii) that y_k and beta_0 are functions of M^L (the left boundary is shared). All true; (ii) is the step needing a sentence. The paper does not say that the premise of Prop 3.7 (the law of M-hat_{0,inf} is the quadrant law) is Prop 4.1; the DEP on prop:4.1 records it (global review F1).
```

### F2 lem:4.12#independence-sides

```
DEPS: prop:3.7, prop:4.1, lem:4.12#slices-on-sides
EDGE: prop:3.7 | source/paper.txt#lem-4.12@L2691-L2692 | 'The final claim then follows from the q-most case of Proposition 3.7'
EDGE: prop:4.1 | source/paper.txt#lem-4.12@L2688-L2692 | Prop 3.7 is applied to M-hat_{0,inf}; its premise that this map has the law of the quadrant map is Prop 4.1 with n = 0
EDGE: lem:4.12#slices-on-sides | source/paper.txt#lem-4.12@L2689-L2691 | G^q_k, H^q_k lie on opposite sides
NOTE: SOURCE_GAP: S4-P8(ii),(iii): distances and q-most geodesics in M^R (resp. M^L) agree with those in M-hat, and y_k, beta_0 are functions of M^L; needed to see that G_k (resp. H_k) is a function of M^R (resp. M^L). The premise of Prop 3.7 (M-hat_{0,inf} has the quadrant law) is not stated at this place in the paper; the DEP on prop:4.1 records it (global review F2).
```

### F3 lem:A.1#pigeonhole-mass

```
TITLE: Truncated pigeonhole (M3): some x* with abs(x*) <= (K1 + C) sqrt(n) has P_{nu_y}[S^y(i') = x*] >= 1/(18 K1^2 i')
STATEMENT_SOURCE: review/plans/local-limit-design.md#middle-phase-M3@L60-L61
PROOF_SOURCE: review/plans/local-limit-design.md#middle-phase-M3@L60-L61
SOURCE_HYPOTHESES: second moments finite (1.9); nu_y the truncated law of lem:A.1#truncation-drift with y = floor(n^gamma); i' >= 1; K1^2 = 4 E abs(X)^2
SOURCE_QUANTIFIERS: n >= n0
SOURCE_CONCLUSION: under nu_y, P[abs(S^y(i') - i' m_y)_2 <= K1 sqrt(i')] >= 1/2 by Chebyshev; the box has at most 9 K1^2 i' lattice points, so some x* in Z^2 has P_{nu_y}[S^y(i') = x*] >= 1/(18 K1^2 i') and abs(x*) <= K1 sqrt(i') + i' abs(m_y) <= (K1 + C) sqrt(n)
DEPS: eq:1.9, def:Weights.nu, lem:A.1#truncation-drift
EDGE: eq:1.9 | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | variance of the truncated step bounded by 2 E abs(X)^2 for n >= n0
EDGE: def:Weights.nu | review/plans/local-limit-design.md#middle-phase-M1@L57-L58 | the law nu and its truncation nu_y
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | mean m_y of nu_y and the bound i' abs(m_y) <= C sqrt(n) used for abs(x*)
NOTE: Re-route-only (AUTO-17). Changed after the global review: the former record proved the pigeonhole under nu, which cannot be combined with the o(1/n) no-excursion bound (that bound holds only under the truncated law).
```

### F4 new lem:A.1#truncated-transfer

```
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-17), not in the paper. Carries the measure change between the truncated and the true step law that the design performs in M5.
```

### F5 lem:A.1#A5-route-truncation

```
DEPS: lem:A.1#cheap-parts, lem:A.1#exit-only-in-3, lem:A.1#distance-to-boundary, lem:A.1#truncation-drift, lem:A.1#pigeonhole-mass, lem:A.1#no-excursion, lem:A.1#truncated-transfer, lem:A.1#connector-path, lem:A.1#loop-padding
EDGE: lem:A.1#cheap-parts | review/plans/local-limit-design.md#middle-phase@L52-L54 | phases 1, 2, 4, 5 are the paper's
EDGE: lem:A.1#exit-only-in-3 | review/plans/local-limit-design.md#middle-phase@L52-L54 | the cone constraint can only fail in phase 3
EDGE: lem:A.1#distance-to-boundary | review/plans/local-limit-design.md#middle-phase@L53-L54 | distance >= qm/4 from the boundary before phase 3
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L59 | truncated law nu_y and its drift
EDGE: lem:A.1#pigeonhole-mass | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | a point x* with mass >= 1/(18 K1^2 i') under nu_y
EDGE: lem:A.1#no-excursion | review/plans/local-limit-design.md#middle-phase-M4@L62-L64 | no excursion of size q/2 under nu_y
EDGE: lem:A.1#truncated-transfer | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | free segment of i' steps from z to z + x* inside the cone, probability >= 1/(40 K1^2 n)
EDGE: lem:A.1#connector-path | review/plans/local-limit-design.md#middle-phase-M6@L66-L67 | exact-length connector back to z
EDGE: lem:A.1#loop-padding | review/plans/local-limit-design.md#middle-phase-M6@L66-L67 | residue/length matching of the connector
```

### F6 new lem:3.12#U-subadditive

```
NODE: lem:3.12#U-subadditive
KIND: step
TITLE: The renewal function U is subadditive, U(x+y) <= U(x) + U(y); hence abs(U(x+a) - U(x)) <= U(abs(a)) <= abs(a) + 1 (direct route of Lemma 3.12)
STATEMENT_SOURCE: review/plans/fluctuation-design.md#lemma-F5-c@L78-L80
PROOF_SOURCE: review/plans/fluctuation-design.md#lemma-F5-c@L78-L80
CONTRACT_ID: C.lem.3.12.U-subadditive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U(x) = sum_{k>=0} P_0[H_k <= x] as in (3.2); the ladder increments H_k - H_{k-1} are i.i.d. (strong Markov at the epochs T_k); integers x, y >= 0, a with x + a >= 0
SOURCE_QUANTIFIERS: x, y in Z>=0; a in Z
SOURCE_CONCLUSION: U(x+y) <= U(x) + U(y), proved by the stopping index eta_x = inf{k : H_k > x} and the fresh renewal sequence after it; consequently abs(U(x+a) - U(x)) <= U(abs(a)) <= abs(a) + 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.U, def:ladderH, eq:3.2#U-basic, eq:3.1#Tk-finite, ext:strong-markov-walk
EDGE: def:Weights.U | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | U as the expected number of ladder heights at most x
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder heights H_k
EDGE: eq:3.2#U-basic | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | U(abs(a)) <= abs(a) + 1
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder epochs are a.s. finite so that eta_x is a finite stopping index
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder increments after eta_x form a fresh renewal sequence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-10), not in the paper. Ingredient of (K1), (K2), (K3), (K4) of the cited design record, hence of the direct route of Lemma 3.12.
```

### F7 lem:3.12#route-direct

```
PROOF_SOURCE: review/plans/fluctuation-design.md#part-II-III@L94-L152
DEPS: def:IsQuadrantLaw, eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, def:quadA, def:quadB, def:Weights.nu, eq:1.9, ext:doob-lp-maximal, lem:3.12#persistence-bound, lem:3.12#U-subadditive
EDGE: def:IsQuadrantLaw | review/plans/fluctuation-design.md#H1@L94-L96 | law of Z-hat
EDGE: eq:3.4 | review/plans/fluctuation-design.md#H2-K5@L108-L109 | occupation identities E-hat[1/U(L-hat_j)] = P[T > j] from the prefix density
EDGE: eq:3.9 | review/plans/fluctuation-design.md#H4@L114-L116 | P-hat[B_n given F_n] = 1/U(L-hat_n)
EDGE: lem:3.10 | review/plans/fluctuation-design.md#H3@L110-L113 | general s
EDGE: eq:3.2#U-basic | review/plans/fluctuation-design.md#Step1@L125-L128 | 1/U(x) >= 1/(x+1): no c_U needed (S3-P6)
EDGE: def:quadA | review/plans/fluctuation-design.md#Step1@L125-L126 | A_n
EDGE: def:quadB | review/plans/fluctuation-design.md#Step1@L125-L126 | B_n
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#H2-K1-K4@L98-L107 | a <= 1 with a = 1 iff b = -1, and non-degeneracy
EDGE: eq:1.9 | review/plans/fluctuation-design.md#Step3-ii@L137-L138 | zero mean and (2+eta)-moments in the truncated fourth-moment step
EDGE: ext:doob-lp-maximal | review/plans/fluctuation-design.md#Step2@L131-L132 | Doob maximal inequality for the non-negative submartingale L-hat
EDGE: lem:3.12#persistence-bound | review/plans/fluctuation-design.md#Step2-3@L131-L136 | E-hat L-hat_n <= C sqrt(n) (Step 2) and the quadratic-variation lower bound (Step 3(i)) both use P[T > j] <= C0 j^{-1/2}
EDGE: lem:3.12#U-subadditive | review/plans/fluctuation-design.md#H2-K1-K4@L98-L107 | abs(w_x(a) - 1) <= U(abs(a))/U(x) and w_x(1) <= 3 need the subadditivity of U
```

### F8 lem:3.12#persistence-bound

```
STATEMENT_SOURCE: review/plans/fluctuation-design.md#lemma-F1@L40-L41
PROOF_SOURCE: review/plans/fluctuation-design.md#lemma-F1@L40-L53
DEPS: eq:1.9, def:ladderH, def:Weights.nu, ext:wald
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F1@L48-L52 | zero mean and finite variance of the steps of L in the stopped second-moment identity
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F1@L40-L41 | T is the first strict descent epoch T_1 of (3.1)
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F1@L43-L47 | the step law (a <= 1, nu_1 = nu(1,-1) > 0): L_i > 0 iff L_i >= 1
EDGE: ext:wald | review/plans/fluctuation-design.md#lemma-F1@L48-L52 | E L_{sigma_1 wedge n} = 0 and E L_{sigma_1 wedge n}^2 = sigma^2 E[sigma_1 wedge n] for the bounded stopping time
NOTE: Ingredient (F1) of the pinned design record (proof at L40-L53; used at Steps 2 and 3(i) of Part III, L131-L136); part of the adopted re-route only (not a source claim). Consumers: lem:3.12#route-direct. Changed after the global review: locators moved to the proof of Lemma F1; ext:wald added.
```

### F9 prop:4.1#bcomb-ladder-law

```
DEPS: def:Weights.nu, def:Step, eq:1.9, def:ladderH, def:Weights.lawN, eq:3.1#Tk-finite, ext:strong-markov-walk, ext:rw-oscillation
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | h(j) = P[a <= -j]/nu_1 from the L-marginal of nu and nu_1 = nu(1,-1)
EDGE: def:Step | review/plans/fluctuation-design.md#part-IV-b-comb@L157-L158 | L has steps <= 1 (upward skip-free)
EDGE: eq:1.9 | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | zero mean gives sum_j h(j) = E[a^-]/nu_1 = 1
EDGE: def:ladderH | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder heights H_k
EDGE: def:Weights.lawN | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | the walk L on [0,inf) started from 0
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder epochs are a.s. finite, so H_k are defined
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder epochs are stopping times: H_k - H_{k-1} are i.i.d.
EDGE: ext:rw-oscillation | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | the Green-function computation uses that the upward skip-free mean-zero walk reaches every level above its start almost surely (limsup L = +infinity, design F2)
```

### F10 ext:doob-lp-maximal

```
TITLE: Doob maximal inequality for non-negative submartingales
STATEMENT_SOURCE: external:standard#doob-maximal
SOURCE_CONCLUSION: for a non-negative submartingale (M_j) and lambda > 0, lambda P[max_{j<=n} M_j >= lambda] <= E[M_n]
NOTE: Standard result invoked by the adopted direct route of Lemma 3.12 (Step 2: L-hat is a non-negative submartingale). Its only consumer is lem:3.12#route-direct (AUTO-17: no longer used in Appendix A). The id keeps the old name lp-maximal to avoid renaming the consumer and the coverage item cov:ext:doob-lp-maximal; the global review changed the statement to the weak-type form actually used.
```

### F11 lem:3.9#route-ladder-law

```
PROOF_SOURCE: review/plans/fluctuation-design.md#lemmas-F3-F5@L61-L90
DEPS: ext:wald, eq:1.9, def:ladderH, def:Weights.U, eq:3.2#U-basic, def:Weights.nu, eq:3.1#Tk-finite, ext:strong-markov-walk, ext:rw-oscillation
EDGE: ext:wald | review/plans/fluctuation-design.md#lemma-F5-d-e@L82-L90 | Wald for the stopping index eta_x gives mu U(x) = E H_{eta_x}
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | mean zero and variance of nu
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | ladder heights
EDGE: def:Weights.U | review/plans/fluctuation-design.md#lemma-F5@L75-L76 | renewal function
EDGE: eq:3.2#U-basic | review/plans/fluctuation-design.md#lemma-F5-a@L76-L77 | upper bound U(x) <= floor(x)+1 only; the lower bound U(x) >= (x+1)/E[H_1] is derived from the exact ladder law and Wald
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | nu_1 = nu(1,-1) and the L-marginal
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | ladder epochs a.s. finite
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | H_k - H_{k-1} are i.i.d. copies of H_1
EDGE: ext:rw-oscillation | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | first passage above every level is a.s. finite (design F2)
```

### F12 prop:2.11#maps-local-limit

delete the EDGE line(s) to `ext:ghs20-prop3.16` (recommended, an orchestrator decision; see O2).

```
DEPS: prop:2.11#shift-rooting, prop:2.11#walk-local-limit, prop:2.11#locality, prop:2.11#locally-planar-infinite, def:LocalMap
NOTE: Assembly step. [GHS20, Prop 3.16] is the template of the argument (uniform triangulation case), not an input; it is not a DEP (global review F12). If the template edge is kept instead, ext:ghs20-prop3.16 stays a conjunctive prerequisite for the general-weights local limit.
```

## 5. Unresolved questions

Q1 (Definition 1.5(1) for K = Z). The paper's proof of Theorem 1.6 changes only (1.2) to (1.12) and never addresses clause (1), the existence of one sequence of distinct vertices {w_j} reached from every x_k, k in Z, for all sufficiently large j; BG25's Theorem 1.4 has no such clause, and its proof treats only [-K, K]. The graph keeps the SOURCE_GAP node thm:1.6#common-sequence. Does the author intend clause (1) to mean one sequence for all k, and is a diagonal choice over K (using that the cut vertices v_m(K) are reached from every x_k, |k| <= K, and that the map has no sink) acceptable as the missing argument? The same sentence appears with "reached from x_k or x_k'" in BG25 where "from both" is meant.

Q2 ([Ber93] statement). Nobody has read [Ber93, Theorems 2.3, 2.4(i)] (S4-Q4). The paper route of the law statement of Proposition 4.1 depends on this external after sign reversal and on the duality computation (4.13)-(4.14). The B-comb re-route (now with F9) is the only version the audit has checked. Does the author accept the re-route as the formalization target, or can the author confirm the [Ber93] statement as used?

Q3 (premise of Proposition 3.7 at Proposition 1.8(v) and Lemma 4.12). The paper applies Proposition 3.7 inside M-hat_{0,inf} without stating that its premise is Proposition 4.1 and without stating that distances and q-most geodesics inside the right (left) side coincide with those in M-hat (S4-P8). Is the sentence meant as printed, and should it be reported to the authors as an omitted argument?

Q4 (literal route to Lemma 3.12). BG25's Lemma 4.12 proof, with Lemma 3.11 inserted, needs P[E_N] > 0 for every N >= 100 and a support theorem for the limit process (S3-P8). Neither is stated in the paper. The graph keeps the SOURCE_GAP and the direct re-route (AUTO-10) as the alternative; after F5-F8 the direct route is the one the audit fully controls. Does the author accept that Lemma 3.12 is formalized by the direct route only?

Q5 (conjunctive template edge, O2). Should ext:ghs20-prop3.16 stay a prerequisite of prop:2.11#maps-local-limit (spec section 5 lists it as canonical) or be dropped from DEPS (F12)?

Q6 (metadata errata M-1, M-2). The frozen docstring and manifest locators of prop_1_8_iii/iv/v (stale lines L452, L474, L476), stage, lemma_2_18, lemma_2_19_rightmost and prop_2_11_limit remain incorrect; the graph uses the corrected lines. These wait for the next author packet.
