# Slice E topology review

REVIEWER: reviewer-E/sonnet
SCOPE: slice E (paper.txt L2541-L3143 = Section 4.4 (reflected objects, Argument 4.9, Lemma 4.10, the proofs of Prop 1.8, (4.6), Def 4.11, Lemma 4.12) and Section 4.5 (the proof of Prop 4.1: first statement via the reflection, Lemma 4.13 with (4.7)-(4.12), the law statement)). Records reviewed: the 91 nodes of DEPGRAPH.md and the 59 items of DEPGRAPH_COVERAGE.md whose EXTRACTOR is `extractor-E/sonnet` (counts agree with the brief), plus the orchestrator item `cov:prop:4.1#proof`. The AUTO-16 changes (the paper-route PROOF_SOURCE of `prop:4.1#law-route-ber93`, the adopted re-route `prop:4.1#law-route-bcomb`) are reviewed like any other record.
SPANS RE-READ: paper.txt L2541-L3143 in full, line by line (the numbered lines were printed and every STATEMENT_SOURCE, PROOF_SOURCE and EDGE locator was compared with them); the Prop 1.8 statement (L437-L486); graph/EXTRACTION_SPEC.md; graph/REVIEWER_BRIEF.md; review/source-audit/S4.md (P1-P10, Q1-Q4, sections 3-6); ERRATA.md (AUTO-10, AUTO-16, AUTO-17, E-cand-4); graph/anchor-table.md rows of `lem:4.12` and `def:sliceH`; the statements (not proofs) of BipolarBusemann/Frozen/Anchors/lemma_4_12.lean and Frozen/Quadrant/sliceH.lean; for the adopted re-route exactly review/plans/fluctuation-design.md L153-L165 and S4 section 5; context records (def:betaV/betaL/betaR/beta0V/yVtx/zVtx, def:hatMap, def:4.1#beta-in-Mn, prop:4.1, claim:2.13#dual-properties, def:Weights.dual, def:ladderH, def:Weights.U, def:IsQuadrantLaw, eq:3.3-3.4.wd, def:3.1, def:Step, def:Weights.nu, eq:1.9, lem:3.9#route-ladder-law, lem:4.3#finite, eq:3.1#Tk-finite, ext:rw-oscillation, ext:strong-markov-walk). No Internal/, Infrastructure/, plans (other than L153-L165), tools/ref, proof body, STATUS.md or Lean status was read.
MECHANICAL CHECKS (script over the merged files): the 2 anchor nodes (lem:4.12, def:sliceH) have FROZEN_FILE/DECL/ANCHOR_ID/ABI and CONTRACT_ID/VERSION equal to graph/anchor-table.md; the 89 non-anchor E nodes have `-` in every FROZEN_* field; DEPS/ROUTES and EDGE targets agree one-to-one in all 91 nodes; no dangling target; no EDGE has a pipe beyond the two separators; every E node except the root `lem:4.12` has a consumer; no cycle in the whole merged graph (checked by DFS, in particular none through arg:4.9#IS-4 -> prop:4.1); every inventory item of slice E (35) is present in the coverage file, every E node occurs in at least one item, every NODE named by an item exists. Line locators were checked by reading the cited lines.
TALLY: nodes 73 PASS / 18 FAIL (91); coverage items 58 PASS / 2 FAIL (60); 19 fixes (F1-F18 node fixes, F19 a new node) and 2 coverage fixes (C1, C2).

Rulings and notes (no fix required):
(a) The adopted re-route `prop:4.1#law-route-bcomb` is judged against its owner `prop:4.1#law-statement`. As modelled it FAILS for three reasons. (1) Ingredient missing: the B-comb identity needs the exact law of the descending ladder height of the upward skip-free walk L, P[H_1=j]=P[a<=-j]/nu_1 (design L159 "with h(j)=P[a<=-j]/nu1 (F4)"), together with H_k being a sum of i.i.d. copies; no node in the route's closure supplies it (the only graph occurrence is inside the route node `lem:3.9#route-ladder-law` of slice C, which cannot be a prerequisite). It is a new re-route-only step (F19), exactly as in the slice-B AUTO-17 correction. The upward skip-freeness of L (def:Step) is also used by B-comb (one admissible up-step per level, design L158) and was not a DEP. (2) Source: the two re-route-only steps `bcomb-weights` and `bcomb-identity` cite the paper's law proof L3075-L3140 as STATEMENT/PROOF_SOURCE, but the paper contains neither the weight bookkeeping nor B-comb; per AUTO-16(c)/AUTO-17 they cite the pinned design record (L157-L162). (3) Statement consistency: `bcomb-weights` produces the prefix law of the full walk Z-hat (weights nu(p) with p a path in Step^n), while `bcomb-identity` and the route conclude about the first coordinate only; the design (L156 "Claim: Z^ ~ P^_(0,0)", L162) argues the full walk, so the node conclusions are aligned to it (the first-coordinate marginal follows by summing over R). With F15-F17 and F19 the route, read from design L153-L165, proves the first-coordinate law (indeed the full law) of Z-hat, i.e. everything its owner needs from a route. It needs nothing of (4.13), (4.14) or [Ber93], as the design remarks (L165), and it correctly keeps Lemma 4.13 (stopping times, finiteness, forced step) as inputs.
(b) The paper route `prop:4.1#law-route-ber93` with the AUTO-16 PROOF_SOURCE L3075-L3140 is correct: it ends at the first-coordinate law (L3138-L3140), the R-coordinate being the separate AND-ed step `prop:4.1#law-R-coordinate`; locators and DEPS check against L3075-L3140. PASS.
(c) Argument 4.9 as nodes (IS-4, IS-5, S4-P5/P6). The chain properties-of-hat -> strong-markov-forward -> dual-weights-version -> reflection-identity/IS-4 -> reflect-dictionary -> strong-markov-back -> IS-5 -> arg:4.9 is a faithful exposure of the eight transported objects of S4-P6; IS-4 depends on prop:4.1 (law of M-hat at tau_1) and prop:4.1 does not depend on Argument 4.9, so there is no cycle. The failures there are locators only (the paper's sentences are two lines earlier than cited).
(d) Typos read as corrected: Lemma 4.10 "for each k in Z" is k in Z>=0 (E-cand-4/S4-T2); theta-bar pair depends on (k,k') (S4-P9(i)); Prop 1.8(ii) "stationary" read as identically distributed (S4-T3).
(e) The one-sentence roadmap L2542-L2544 and the labelling sentence L2593-L2595 carry no claim and are not in the inventory; no item is needed.
(f) Statement fields: `lem:4.12` and `def:sliceH` were reconstructed from the raw statements (L2666-L2692) and the frozen files; no premise is added, dropped or reordered (the a.s.-defined conjunct of lem:4.12 is the ruled strengthening AUTO-14 and is faithful to the frozen statement). The assembly nodes `prop:1.8.*#proof` take the printed statements (with S4-T3). For `eq:4.7`, `eq:4.9`, `lem:4.13`, `eq:4.13` and `eq:4.14` the fields match the raw displays.

## 1. Node verdicts

FAIL def:4.4#barred-objects: item (2) of L2563-L2564 introduces the barred counterpart of beta_k^R, but def:betaR is not a DEP (only def:betaV, for beta_k) (Fix F1)
PASS def:4.4#beta-V-identities
PASS arg:4.9#paths-from-x-in-hat
FAIL arg:4.9#properties-of-hat: locators L2599-L2601 and the EDGE locators to thm:1.6/1.7 (L2599-L2600) miss the sentence: 'Theorems 1.6 and 1.7' is at the end of L2598 and the claim runs L2598-L2599 (L2600 already starts the strong-Markov sentence) (Fix F2)
FAIL arg:4.9#strong-markov-forward: locators L2601-L2604 point into the dual-weights sentence; the strong-Markov sentence 'It then follows from Lemma 4.3 ... M-hat_{tau_1}' is L2599-L2600 (Fix F3)
FAIL arg:4.9#dual-weights-version: locators L2604-L2607 start in the middle of the sentence 'Since the dual set of weights ... further hold for M-hat-bar' which is L2602-L2605 (Fix F4)
FAIL arg:4.9#reflection-identity: STATEMENT/PROOF_SOURCE L2607-L2609 is the invocation ('Because phi(M-hat)=M-hat-bar, applying the reflection symmetry'); the identities phi(x_1)=x-bar_1, phi(beta_1^V)=beta-bar_0^R, phi(beta_0^R)=beta-bar_1^V, phi(M-hat_{tau_1})=M-hat-bar_{tau-bar_1} are asserted at L2585-L2592 (Fix F5)
PASS arg:4.9#IS-4
PASS arg:4.9#reflect-dictionary
PASS arg:4.9#strong-markov-back
PASS arg:4.9#IS-5
PASS arg:4.9#paths-from-y-in-hat
PASS arg:4.9#q-flip
PASS arg:4.9
PASS lem:4.10#unique-from-y
PASS lem:4.10#coalescence-from-y
PASS lem:4.10
PASS prop:1.8.exists_y#proof
PASS prop:1.8.i#proof
PASS prop:1.8.ii#proof
PASS prop:1.8.iii#proof
PASS prop:1.8.iv#proof
PASS prop:1.8.v#geodesics-in-hat
PASS prop:1.8.v#sides-of-P0
PASS prop:1.8.v#X-determined
PASS prop:1.8.v#Y-determined
PASS prop:1.8.v#apply-prop-3.7
PASS prop:1.8.v#proof
PASS prop:1.8.z#hat-tau-minus-1
PASS prop:1.8.z#paths-from-z
PASS prop:1.8.exists_z#proof
PASS prop:1.8.law_z#identify
PASS prop:1.8.law_z#proof
PASS eq:4.6#smallest-numbers
PASS eq:4.6
PASS def:sliceH
PASS lem:4.12#slices-defined
PASS lem:4.12#G-iid
PASS lem:4.12#H-iid
PASS lem:4.12#slices-on-sides
PASS lem:4.12#independence-sides
PASS lem:4.12
PASS prop:4.1#stationarity-reduction
PASS prop:4.1#IS-3prime-shift
PASS prop:4.1#halves-independent
PASS prop:4.1#IS-1
PASS prop:4.1#IS-2
FAIL prop:4.1#IS-3-equivariance: the conclusion that phi(beta-bar_0^R) is the leftmost path beta_{tau_1} 'from x_1' needs lambda_{tau_1}^- = x_1, which is Lemma 4.3 (as in def:4.4#beta-V-identities); lem:4.3 is not a DEP (Fix F6)
PASS prop:4.1#reflect-independence
FAIL prop:4.1#hatprime-left-boundary: (i) span L2770-L2778 stops before the claim that the right boundary phi(beta-bar_0^R)=beta_{tau_1} consists of all missing edges of M_0^L (L2779-L2781); (ii) 'from -inf to lambda_{tau_1}^- = lambda_0^+ = x_1' (L2770-L2773) uses Lemma 4.3 and def:betaL (beta^L_{tau_1}), neither a DEP (Fix F7)
PASS prop:4.1#hatprime-measurable
PASS prop:4.1#hat-right-boundary
FAIL prop:4.1#hat-measurable: span L2806-L2810 omits the opening clause 'As a result, with no missing edges, M-hat_{tau_1} is the submap of' (L2804) (Fix F8)
PASS prop:4.1#IS-3-factorisation
PASS prop:4.1#independence-at-tau1
PASS prop:4.1#independence-from-tau1-to-0
PASS prop:4.1#independence-statement
PASS eq:4.7
FAIL lem:4.13#finite: finiteness of N_k^L and of N_{k+1}^R uses oscillation of the mean-zero walks L and R (ext:rw-oscillation, as in eq:3.1#Tk-finite and lem:4.3#finite) and, for hitting R(n)=threshold exactly, that R is downward skip-free (def:Step; the node's own NOTE says so); neither is a DEP (Fix F9)
FAIL lem:4.13#P1-step: (i) 'Because L(j) >= L(N_k^R)' for N_k^R <= j <= N_k^L-1 is the definition (4.7) of N_k^L; eq:4.7 is not a DEP; (ii) the EDGE to def:M0inf cites L2960-L2962, but 'which has beta_0^L as its left boundary' is L2964 (Fix F10)
PASS lem:4.13#P2-step
FAIL lem:4.13#P4-step: 'R(j) >= R(N_k^L-1) for N_k^L <= j <= N_{k+1}^R-1' and the forced step (1,-1) use that R is downward skip-free (def:Step; the node NOTE says 'used exactly here'); def:Step is not a DEP (Fix F11)
FAIL lem:4.13#P3-no-crossing: EDGE to lem:4.13#P2-step cites L3025-L3040 (the splitting of beta_0), but Property 2 is invoked at L3044-L3045 ('it lies in M_{-inf,N_k^L-1} by Property 2'); the invocation of the last paragraph for beta_after is L3046 (Fix F12)
FAIL lem:4.13#P3-step: EDGE locators to P2-step (L3025-L3040) and P4-step (L3009-L3012) are not the use site; the sentence 'any edge in beta_0 either lies in M_{-inf,N_k^L-1} or lies in M_{N_{k+1}^R,inf}' is L3059-L3060; the face F_k / lambda_{N_k^L} in E(F_k) sentence is L3054-L3055 (Fix F13)
PASS lem:4.13#induction
PASS eq:4.10
PASS eq:4.8
PASS eq:4.9
PASS eq:4.11
PASS eq:4.12
FAIL lem:4.13#partition-of-times: EDGE locators to lem:4.13#finite, def:2.9 and def:2.11#edge-enumeration (L2946-L2948) and to def:hatMap/def:hatMap_prime (L2948-L2950) precede the text: 'However, S1 u S2 = E(M_{0,inf}) by the infinite KMSW procedure in Definition 2.9' starts at L2949 and 'by the definitions of M-hat and M-hat-prime' is L2950-L2951 (Fix F14)
PASS lem:4.13#first-statement
PASS lem:4.13#second-statement
PASS lem:4.13#built-from-Zhat
PASS lem:4.13
PASS prop:4.1#law-reduction
PASS prop:4.1#law-pieces-iid
PASS prop:4.1#ber93-flip-description
PASS prop:4.1#ber93-thm24
PASS eq:4.13
PASS prop:4.1#ber93-thm23
PASS eq:4.14
PASS prop:4.1#law-route-ber93
FAIL prop:4.1#bcomb-weights: adopted re-route step: STATEMENT/PROOF_SOURCE cite the paper's L3075-L3080, which contains no weight bookkeeping; the argument is design L157-L162 (AUTO-16(c)/AUTO-17). Direct uses named in the node (Z-hat of (4.9), finiteness of all N_k so that discarded excursions have probability 1, strong Markov at N_k^R) are not DEPS (Fix F15)
FAIL prop:4.1#bcomb-identity: adopted re-route step: (i) PROOF_SOURCE is the paper though B-comb is design L157-L159; (ii) missing ingredient: the exact law of the strict descending ladder height of L, P[H=j]=P[a<=-j]/nu_1, with H_k a sum of i.i.d. copies (design L159, F4) has no node (new node F19); (iii) upward skip-freeness of L (def:Step) is used for 'exactly one admissible up-step per level' and is not a DEP; (iv) the conclusion is about L-hat only while the DEP bcomb-weights yields the law of the walk Z-hat (Fix F16)
FAIL prop:4.1#law-route-bcomb: as modelled by its DEPS the route does not prove its owner: its closure lacks the ladder-height law (F19) and def:Step, its re-route-only steps cite the paper instead of the design record (F15, F16), and its conclusion (first coordinate only) is not what its steps prove (the full walk Z-hat) (Fix F17)
PASS prop:4.1#law-R-coordinate
PASS prop:4.1#law-statement
FAIL prop:4.1#proof: STATEMENT_SOURCE and PROOF_SOURCE L2541-L3143 span the whole of Section 4.4; the proof of Prop 4.1 is Section 4.5, L2697-L3143 (Fix F18)
PASS ext:ber93
PASS ext:fel71-duality

## 2. Coverage verdicts

PASS inv:heading:L2541
PASS inv:figure:10
PASS inv:argument:4.9
PASS inv:lemma:4.10
PASS inv:proof:L2634
PASS inv:cite:L2658:BG25
PASS inv:cite:L2664:BBGW26
PASS inv:eq:4.6
PASS inv:definition:4.11
PASS inv:lemma:4.12
PASS inv:proof:L2688
PASS inv:heading:L2697
PASS inv:cite:L2700:BG25
PASS inv:figure:11
PASS inv:proof:L2725
PASS inv:cite:L2825:GHS26
PASS inv:cite:L2825:BG25
PASS inv:lemma:4.13
PASS inv:cite:L2836:Ber93
PASS inv:eq:4.7
PASS inv:figure:12
PASS inv:eq:4.8
PASS inv:eq:4.9
PASS inv:proof:L2891
PASS inv:eq:4.10
PASS inv:eq:4.11
PASS inv:eq:4.12
FAIL inv:proof:L3064: the law-statement region lists the two routes but not the new re-route-only step prop:4.1#bcomb-ladder-law required by the topology review (Fix C1)
PASS inv:cite:L3080:Ber93
PASS inv:cite:L3084:Ber93
PASS inv:cite:L3085:Ber93
PASS inv:cite:L3086:Ber93
PASS inv:eq:4.13
PASS inv:cite:L3100:Fel71
PASS inv:eq:4.14
PASS inv:L2546:barred-objects
PASS inv:L2554:fix-q
PASS inv:L2573:beta-V-identities
PASS inv:L2619:q-flip
PASS inv:L2640:prop-1.8-v
PASS inv:L2650:prop-1.8-last
PASS inv:L2699:section-4.5-intro
PASS inv:L2720:reflection-recall
PASS inv:L2737:interpretation
PASS inv:L2749:apply-reflection
PASS inv:L2758:measurable-claim
PASS inv:L2770:hatprime-boundary
PASS inv:L2790:hat-boundary
PASS inv:L2811:independence-conclusion
PASS inv:L2817:second-statement-idea
PASS inv:L2882:lem413-remarks
PASS inv:L2894:four-properties
PASS inv:L2929:properties-imply-lemma
PASS inv:L2958:property-1
PASS inv:L2972:property-2
PASS inv:L2988:property-4
PASS inv:L3007:property-3
PASS inv:L3075:Lhat-description
PASS inv:L3138:law-conclusion
FAIL cov:prop:4.1#proof: SOURCE L2541-L3143 spans all of Section 4.4; the proof of Prop 4.1 is L2697-L3143, matching the corrected node prop:4.1#proof (Fix C2)

## 3. Fixes

In fix blocks an `EDGE:` line replaces the existing EDGE line to the same target; a `DEPS:` line gives the full new list. Locators are `source/paper.txt#<anchor>@Lx-Ly` as in the records.

### F1 def:4.4#barred-objects
```
DEPS: def:Weights.dual, claim:2.13#dual-properties, lem:2.14, def:LocalMap.mirror, def:xk, def:betaV, def:betaR, def:hatMap, def:tauK
EDGE: def:betaR | source/paper.txt#sec-4.4-intro@L2562-L2564 | barred counterpart of beta_k^R
```

### F2 arg:4.9#properties-of-hat
```
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2598-L2599
PROOF_SOURCE: source/paper.txt#arg-4.9@L2598-L2599
EDGE: arg:4.9#paths-from-x-in-hat | source/paper.txt#arg-4.9@L2597-L2598 | XDP distances from x_k, k >= 0, are computed inside M-hat_{0,inf}
EDGE: thm:1.6 | source/paper.txt#arg-4.9@L2598-L2598 | Theorem 1.6
EDGE: thm:1.7.i | source/paper.txt#arg-4.9@L2598-L2598 | Theorem 1.7(i)
EDGE: thm:1.7.ii | source/paper.txt#arg-4.9@L2598-L2598 | Theorem 1.7(ii)
EDGE: thm:1.7.iii | source/paper.txt#arg-4.9@L2598-L2598 | Theorem 1.7(iii)
EDGE: thm:1.7.iv | source/paper.txt#arg-4.9@L2598-L2598 | Theorem 1.7(iv)
EDGE: lem:4.4 | source/paper.txt#arg-4.9@L2598-L2599 | results of the last subsection
EDGE: lem:4.7 | source/paper.txt#arg-4.9@L2598-L2599 | results of the last subsection
EDGE: lem:4.8 | source/paper.txt#arg-4.9@L2598-L2599 | results of the last subsection
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2598-L2599 | M-hat_{0,inf}
```

### F3 arg:4.9#strong-markov-forward
```
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2599-L2600
PROOF_SOURCE: source/paper.txt#arg-4.9@L2599-L2600
EDGE: lem:4.3#stopping-time | source/paper.txt#arg-4.9@L2599-L2600 | tau_1 is an a.s. finite stopping time of Z on [0,inf)
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2599-L2600 | 'It then follows from Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#arg-4.9@L2600-L2600 | strong Markov property of Z at tau_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#arg-4.9@L2599-L2600 | M-hat_{n,inf} is the same measurable functional of the shifted walk for every n
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2598-L2600 | the properties being transferred
```

### F4 arg:4.9#dual-weights-version
```
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2602-L2605
PROOF_SOURCE: source/paper.txt#arg-4.9@L2602-L2605
EDGE: claim:2.13#dual-properties | source/paper.txt#arg-4.9@L2602-L2603 | Omega* satisfies (1.3)-(1.5), nu* of (2.13)
EDGE: def:Weights.dual | source/paper.txt#arg-4.9@L2602-L2603 | dual weights
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2602-L2605 | the Omega*-map is the reflected Omega-map (law equality), SOURCE_GAP S4-P6(4)
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2602-L2605 | barred objects of the Omega*-map
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2602-L2603 | properties transferred (for Omega*)
EDGE: arg:4.9#strong-markov-forward | source/paper.txt#arg-4.9@L2602-L2605 | the forward transfer for Omega*
```

### F5 arg:4.9#reflection-identity
```
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2585-L2592
PROOF_SOURCE: source/paper.txt#arg-4.9@L2585-L2592
EDGE: def:4.4#beta-V-identities | source/paper.txt#arg-4.9@L2577-L2587 | beta_1^V = beta_{tau_1}
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2585-L2588 | barred objects
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2585-L2587 | phi(lambda_0) = lambda-bar_0 and phi exchanges leftmost and rightmost
EDGE: def:LocalMap.mirror | source/paper.txt#arg-4.9@L2585-L2592 | phi acts as mirror
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2585-L2592 | lambda_{tau_1} = beta_0^R(1): the root of M-hat_{tau_1,inf}
EDGE: def:xk | source/paper.txt#arg-4.9@L2585-L2587 | phi(x_1) = x-bar_1
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2585-L2592 | M-hat_{tau_1,inf}
```

### F6 prop:4.1#IS-3-equivariance
```
DEPS: def:LocalMap.mirror, lem:2.14, def:betaL, def:betaR, def:betaV, def:tauK, def:xk, lem:4.3
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2751-L2753 | lambda_{tau_1}^- = x_1, so beta_{tau_1} is the leftmost path from x_1
```

### F7 prop:4.1#hatprime-left-boundary
```
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2781
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2781
DEPS: def:4.1#simple-boundary, lem:2.13#no-crossing, prop:4.1#IS-3-equivariance, def:betaV, def:betaL, def:hatMap_prime, lem:4.3
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2773-L2781 | positions of phi(beta-bar_0^L), lambda_0, phi(beta-bar_0^R) and the missing edges of M_0^L
EDGE: def:betaL | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | beta^L_{tau_1}, leftmost path from -inf
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2770-L2773 | lambda_{tau_1}^- = lambda_0^+ = x_1
```

### F8 prop:4.1#hat-measurable
```
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2804-L2810
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2804-L2810
EDGE: prop:4.1#hat-right-boundary | source/paper.txt#prop-4.1-first-proof@L2803-L2804 | its boundaries are measurable with respect to M_0^R
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2804-L2810 | M-hat_{tau_1,inf}, no missing edges
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#prop-4.1-first-proof@L2804-L2810 | no missing edges in M-hat
```

### F9 lem:4.13#finite
```
DEPS: eq:1.9, eq:4.7, ext:strong-markov-walk, ext:rw-oscillation, def:Step
EDGE: ext:rw-oscillation | source/paper.txt#lem-4.13-proof@L2891-L2893 | zero mean walks L and R oscillate, so N_k^L (level below L(N_k^R)) and the level R(N_k^L-1)-1 are reached
EDGE: def:Step | source/paper.txt#lem-4.13@L2885-L2889 | R has steps in Z>=-1 so the level R(N_k^L-1)-1 is hit exactly (paper asserts skip-freeness in the remark after the statement)
```

### F10 lem:4.13#P1-step
```
DEPS: lem:2.7, def:2.2, def:M0inf, def:betaV, def:1.2.lrpaths, eq:4.7
EDGE: def:M0inf | source/paper.txt#lem-4.13-proof@L2964-L2965 | beta_0^L is the left boundary of M_{0,inf}
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2958-L2958 | j <= N_k^L - 1 gives L(j) >= L(N_k^R) by the definition of N_k^L
```

### F11 lem:4.13#P4-step
```
DEPS: lem:4.13#P2-step, lem:2.7, def:2.3#case-1b, eq:4.7, def:2.2, def:Step
EDGE: def:Step | source/paper.txt#lem-4.13-proof@L2991-L3004 | R downward skip-free: R(j) >= R(N_k^L-1) before the first hit of R(N_k^L-1)-1, and the last step is (1,-1)
```

### F12 lem:4.13#P3-no-crossing
```
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3044-L3045 | beta_before lies in M_{-inf,N_k^L-1} (Property 2)
```

### F13 lem:4.13#P3-step
```
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3059-L3060 | edges of beta_0 before lambda^+_{N_k^L-1} lie in M_{-inf,N_k^L-1}
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L3059-L3060 | edges of beta_0 after lambda^+_{N_k^L-1} lie in M_{N_{k+1}^R,inf}
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.13-proof@L3054-L3055 | the face F_k and lambda_{N_k^L} in E(F_k)
```

### F14 lem:4.13#partition-of-times
```
EDGE: lem:4.13#finite | source/paper.txt#lem-4.13-proof@L2949-L2950 | N_k -> infinity so that the time intervals cover Z>=0
EDGE: eq:4.11 | source/paper.txt#lem-4.13-proof@L2949-L2953 | S_1 in E(M-hat)
EDGE: eq:4.12 | source/paper.txt#lem-4.13-proof@L2949-L2953 | S_2 in E(M-hat' minus beta_0)
EDGE: def:2.9 | source/paper.txt#lem-4.13-proof@L2949-L2950 | S_1 u S_2 = E(M_{0,inf}) by the infinite KMSW procedure
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.13-proof@L2949-L2950 | {lambda_j} enumerates the non-missing edges
EDGE: def:hatMap | source/paper.txt#lem-4.13-proof@L2950-L2951 | definition of M-hat_{0,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.13-proof@L2950-L2951 | definition of M-hat'_{0,inf}
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#lem-4.13-proof@L2950-L2953 | E(M-hat) and E(M-hat' minus beta_0) are disjoint (shared boundary beta_0 only)
```

### F15 prop:4.1#bcomb-weights
```
STATEMENT_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
DEPS: prop:4.1#law-pieces-iid, lem:4.13#second-statement, eq:4.7, eq:4.9, lem:4.13#finite, ext:strong-markov-walk, def:Weights.nu
EDGE: prop:4.1#law-pieces-iid | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L161 | pieces and floors; N_k^L depends on L alone; discarded segments contribute probability 1
EDGE: lem:4.13#second-statement | review/plans/fluctuation-design.md#part-IV-b-comb@L161-L162 | the replacing step is the forced (1,-1) at N_{k+1}^R
EDGE: eq:4.7 | review/plans/fluctuation-design.md#part-IV-b-comb@L155-L156 | the floors and the exit time N_k^L
EDGE: eq:4.9 | review/plans/fluctuation-design.md#part-IV-b-comb@L156-L156 | Z-hat is the concatenation of the excursions
EDGE: lem:4.13#finite | review/plans/fluctuation-design.md#part-IV-b-comb@L155-L156 | all N_k a.s. finite, so discarded excursions have probability 1
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L160 | strong Markov at N_k^R: pieces are i.i.d.
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L162 | nu_1 = nu(1,-1) and the weights nu(p)
```

### F16 prop:4.1#bcomb-identity
delete the EDGE line(s) to `eq:1.9` (the zero-mean computation now lives in the new node prop:4.1#bcomb-ladder-law).
```
STATEMENT_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
SOURCE_CONCLUSION: for upward skip-free L the admissible sets S correspond bijectively to subsets of levels (exactly one admissible time t(f) = 1 + max{t : l_t < f} per level f), so sum_S prod h(f_i - f_{i-1}) = sum_k P[H_1 + ... + H_k <= l_n] = U(l_n) with P[H = j] = h(j); consequently the prefix law of the walk Z-hat is P[Z-hat|[0,n] = p] = nu(p) U(l_n) for every path p with nonnegative first coordinate (the prefix form (3.4) of P-hat_{(0,0)}); in particular the first coordinate has path law nu_L(p) U(l_n)
DEPS: prop:4.1#bcomb-weights, prop:4.1#bcomb-ladder-law, def:ladderH, def:Weights.U, def:Step, def:Weights.nu, def:IsQuadrantLaw
EDGE: prop:4.1#bcomb-weights | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L162 | the weight formula nu(p) sum_S prod h
EDGE: prop:4.1#bcomb-ladder-law | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | P[H=j] = h(j) and H_k a sum of i.i.d. copies
EDGE: def:ladderH | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder heights H_k
EDGE: def:Weights.U | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | U(x) = sum_k P[H_k <= x]
EDGE: def:Step | review/plans/fluctuation-design.md#part-IV-b-comb@L158-L158 | L is upward skip-free: exactly one admissible up-step per level
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | h(j) = P[a <= -j]/nu_1 defined from the L-marginal and nu_1
EDGE: def:IsQuadrantLaw | review/plans/fluctuation-design.md#part-IV-b-comb@L162-L162 | target: prefix law nu(p) U(l_n) of (3.4)
```

### F17 prop:4.1#law-route-bcomb
```
SOURCE_CONCLUSION: the law of L-hat under P equals the marginal law of the first coordinate under P-hat_{(0,0)}; indeed the prefix laws of the whole walk Z-hat equal those of P-hat_{(0,0)} (nu(p) U(l_n)), of which the first-coordinate statement is the marginal
NOTE: ERRATA AUTO-10 / S4-Q4: re-route keeping the statement; modelled by its top-level inputs via the pinned design record L153-L165 (CORPUS, AUTO-16). Closure: bcomb-weights (B-law), bcomb-ladder-law (F4 of the design: exact ladder-height law), bcomb-identity (B-comb); needs nothing of (4.13), (4.14), ext:ber93, ext:fel71-duality.
```

### F18 prop:4.1#proof
```
STATEMENT_SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
PROOF_SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
```

### F19 new prop:4.1#bcomb-ladder-law
```
NODE: prop:4.1#bcomb-ladder-law
KIND: step
TITLE: B-comb route: exact law of the strict descending ladder height of the upward skip-free walk L: P[H_1 = j] = P[a <= -j]/nu_1, a probability law h, and H_k is a sum of k i.i.d. copies
STATEMENT_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L159
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L159
CONTRACT_ID: E.step.4_1.bcomb_ladder_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); (H_k) the strict descending ladder heights of L|[0,inf) (3.1); a the first coordinate of a step; nu_1 = nu(1,-1)
SOURCE_QUANTIFIERS: j in Z>=1; k in Z>=0
SOURCE_CONCLUSION: since L has steps in Z<=1 (a = +1 only for the step (1,-1)) and zero mean, h(j) := P[a <= -j]/nu_1 satisfies sum_{j>=1} h(j) = E[a^-]/nu_1 = 1 and P[H_1 = j] = h(j) for j >= 1; the increments H_k - H_{k-1} are i.i.d. with law h, so P[H_k <= x] = P[H_1 + ... + H_k <= x] for i.i.d. copies and U(x) = sum_{k>=0} P[H_1 + ... + H_k <= x] (design F4; the same exact ladder law as the route node lem:3.9#route-ladder-law of slice C, which is not a prerequisite)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Weights.nu, def:Step, eq:1.9, def:ladderH, def:Weights.lawN, eq:3.1#Tk-finite, ext:strong-markov-walk
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | h(j) = P[a <= -j]/nu_1 from the L-marginal of nu and nu_1 = nu(1,-1)
EDGE: def:Step | review/plans/fluctuation-design.md#part-IV-b-comb@L157-L158 | L has steps <= 1 (upward skip-free)
EDGE: eq:1.9 | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | zero mean gives sum_j h(j) = E[a^-]/nu_1 = 1
EDGE: def:ladderH | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder heights H_k
EDGE: def:Weights.lawN | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | the walk L on [0,inf) started from 0
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder epochs are a.s. finite, so H_k are defined
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder epochs are stopping times: H_k - H_{k-1} are i.i.d.
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-10/AUTO-16/AUTO-17), not in the paper. The design record cites this law as F4 without proof in L153-L165; the orchestrator should pin the F4 line range as the PROOF_SOURCE. Supplies the ingredient the B-comb identity needs and that the extractor left out.
```

### C1 inv:proof:L3064
```
DISPOSITION: NODE prop:4.1#law-statement, prop:4.1#law-reduction, prop:4.1#law-pieces-iid, prop:4.1#law-R-coordinate, prop:4.1#law-route-ber93, prop:4.1#law-route-bcomb, prop:4.1#ber93-flip-description, prop:4.1#ber93-thm24, prop:4.1#ber93-thm23, prop:4.1#bcomb-weights, prop:4.1#bcomb-ladder-law, prop:4.1#bcomb-identity
```

### C2 cov:prop:4.1#proof
```
SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
```
