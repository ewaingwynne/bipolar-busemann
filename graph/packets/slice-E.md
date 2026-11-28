# Slice E packet (source-topology extraction): paper.txt L2541-L3143

## Nodes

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
DEPS: def:Weights.dual, claim:2.13#dual-properties, lem:2.14, def:LocalMap.mirror, def:xk, def:betaV, def:betaR, def:hatMap, def:tauK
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
EDGE: def:betaR | source/paper.txt#sec-4.4-intro@L2562-L2564 | barred counterpart of beta_k^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1 / S4-P6(1): Lemma 4.2 is stated for vertices reachable from lambda_0^- = x_0; the extension to paths from x_k (k >= 1) needs the concatenation x_0 -> x_k along {lambda_0} u beta_0^R, and the edge-level form lem:4.2#edge-level. Neither is written.

NODE: arg:4.9#properties-of-hat
KIND: step
TITLE: Argument 4.9: for k >= 0, Theorems 1.6, 1.7 and the results of Section 4.3 are properties of M-hat_{0,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2598-L2599
PROOF_SOURCE: source/paper.txt#arg-4.9@L2598-L2599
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(2): 'can be stated as properties of M-hat_{0,inf}' is literally true only for the parts that see k >= 0 (existence of X|[0,inf), Lemma 4.4 for k >= 0, Lemmas 4.7/4.8 and Thm 1.7(i)-(iii) for k >= 1, (iv) for X(1)); Lemma 4.5 is not a property of M-hat (its M^L_{x_k} contains the part of M_{0,inf} outside M-hat).

NODE: arg:4.9#strong-markov-forward
KIND: step
TITLE: Argument 4.9: (M-hat_{tau_1,inf}, lambda_{tau_1}) has the law of (M-hat_{0,inf}, lambda_0), so the properties also hold for M-hat_{tau_1,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2599-L2600
PROOF_SOURCE: source/paper.txt#arg-4.9@L2599-L2600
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
EDGE: lem:4.3#stopping-time | source/paper.txt#arg-4.9@L2599-L2600 | tau_1 is an a.s. finite stopping time of Z on [0,inf)
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2599-L2600 | 'It then follows from Lemma 4.3'
EDGE: ext:strong-markov-walk | source/paper.txt#arg-4.9@L2600-L2600 | strong Markov property of Z at tau_1
EDGE: prop:4.1#IS-3prime-shift | source/paper.txt#arg-4.9@L2599-L2600 | M-hat_{n,inf} is the same measurable functional of the shifted walk for every n
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2598-L2600 | the properties being transferred
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(3): the transported object is the rooted quadrant class; the paper does not say that the statement is a law equality of Phi(theta_{tau_1} Z) and Phi(Z).

NODE: arg:4.9#dual-weights-version
KIND: step
TITLE: Argument 4.9: Omega* satisfies (1.3)-(1.5), so the properties hold for the reflected quadrant class M-hat-bar_{tau-bar_1,inf}
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2602-L2605
PROOF_SOURCE: source/paper.txt#arg-4.9@L2602-L2605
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
EDGE: claim:2.13#dual-properties | source/paper.txt#arg-4.9@L2602-L2603 | Omega* satisfies (1.3)-(1.5), nu* of (2.13)
EDGE: def:Weights.dual | source/paper.txt#arg-4.9@L2602-L2603 | dual weights
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2602-L2605 | the Omega*-map is the reflected Omega-map (law equality), SOURCE_GAP S4-P6(4)
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2602-L2605 | barred objects of the Omega*-map
EDGE: arg:4.9#properties-of-hat | source/paper.txt#arg-4.9@L2602-L2603 | properties transferred (for Omega*)
EDGE: arg:4.9#strong-markov-forward | source/paper.txt#arg-4.9@L2602-L2605 | the forward transfer for Omega*
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P6(4): needs Lemma 2.14 again as a law equality; the class mirror(m) has law mu_{Omega*} and the geometric functional M-hat_{tau_1,inf} of a class equals the walk-built one a.s. under mu_{Omega*}.

NODE: arg:4.9#reflection-identity
KIND: step
TITLE: Argument 4.9: phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} (as unrooted maps with boundaries)
STATEMENT_SOURCE: source/paper.txt#arg-4.9@L2585-L2592
PROOF_SOURCE: source/paper.txt#arg-4.9@L2585-L2592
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
EDGE: def:4.4#beta-V-identities | source/paper.txt#arg-4.9@L2577-L2587 | beta_1^V = beta_{tau_1}
EDGE: def:4.4#barred-objects | source/paper.txt#arg-4.9@L2585-L2588 | barred objects
EDGE: lem:2.14 | source/paper.txt#arg-4.9@L2585-L2587 | phi(lambda_0) = lambda-bar_0 and phi exchanges leftmost and rightmost
EDGE: def:LocalMap.mirror | source/paper.txt#arg-4.9@L2585-L2592 | phi acts as mirror
EDGE: lem:4.3 | source/paper.txt#arg-4.9@L2585-L2592 | lambda_{tau_1} = beta_0^R(1): the root of M-hat_{tau_1,inf}
EDGE: def:xk | source/paper.txt#arg-4.9@L2585-L2587 | phi(x_1) = x-bar_1
EDGE: def:hatMap | source/paper.txt#arg-4.9@L2585-L2592 | M-hat_{tau_1,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: prop:3.7, prop:4.1, prop:1.8.v#sides-of-P0, prop:1.8.v#X-determined, prop:1.8.v#Y-determined
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.7 | source/paper.txt#proof-prop-1.8-v@L2648-L2649 | 'Property (v) then follows from the q-most case of Proposition 3.7'
EDGE: prop:1.8.v#sides-of-P0 | source/paper.txt#proof-prop-1.8-v@L2643-L2646 | the two families lie on the two sides of P^q_{x_0}
EDGE: prop:1.8.v#X-determined | source/paper.txt#proof-prop-1.8-v@L2646-L2647 | X on [0,inf) determined by P^q_{x_k}
EDGE: prop:1.8.v#Y-determined | source/paper.txt#proof-prop-1.8-v@L2647-L2648 | Y determined by P^q_{y_k}
EDGE: prop:4.1 | source/paper.txt#proof-prop-1.8-v@L2640-L2649 | Proposition 3.7 is a statement about the quadrant map: that (M-hat_{0,inf}, lambda_0) has the law of the quadrant map is Prop 4.1 with n = 0, which discharges the premise of the application
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(ii),(iii): applying Prop 3.7 needs (ii) that distances and q-most geodesics computed inside the right (resp. left) side M^R (resp. M^L) of P^q_{x_0} equal those in M-hat (a detour through the other side cannot be shorter than the segment of P^q_{x_0} it replaces) and (iii) that y_k and beta_0 are functions of M^L (the left boundary is shared). All true; (ii) is the step needing a sentence. The paper does not say that the premise of Prop 3.7 (the law of M-hat_{0,inf} is the quadrant law) is Prop 4.1; the DEP on prop:4.1 records it (global review F1).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
CONTRACT_VERSION: 3
SOURCE_HYPOTHESES: q in {L,R} fixed (left : Bool); XDP in {LDP, SDP}; k in Z>=1; (4.6)
SOURCE_QUANTIFIERS: k in Z>=1
SOURCE_CONCLUSION: H^q_k is the (directed) submap of M_{0,inf} consisting of the vertices, edges and faces lying between P^q_{y_{k-1}}[1, theta-bar_k^-] and P^q_{y_k}[1, theta-bar_k], including the vertices and edges on these geodesic segments (unrooted class; external face on the right of the first edge of P^q_{y_{k-1}}); called a q-most XDP geodesic slice
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/sliceH.lean
FROZEN_DECL: BipolarBusemann.sliceH
FROZEN_ANCHOR_ID: def.sliceH.v3
FROZEN_ABI_SHA256: ed2cea3de4ad4e2472fbf7d2e2994b83de8338300490ed9a6217a7119b55eb9e
DEPS: eq:4.6, lem:4.10, def:M0inf, def:yVtx, def:IsQMostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6 | source/paper.txt#def-4.11@L2676-L2679 | theta-bar_k^-, theta-bar_k
EDGE: lem:4.10 | source/paper.txt#def-4.11@L2676-L2679 | geodesics P^q_{y_k}
EDGE: def:M0inf | source/paper.txt#def-4.11@L2676-L2679 | ambient map M_{0,inf}
EDGE: def:yVtx | source/paper.txt#def-4.11@L2676-L2679 | vertices y_k
EDGE: def:IsQMostGeodesic | source/paper.txt#def-4.11@L2676-L2679 | q-most geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: prop:3.7, prop:4.1, lem:4.12#slices-on-sides
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.7 | source/paper.txt#lem-4.12@L2691-L2692 | 'The final claim then follows from the q-most case of Proposition 3.7'
EDGE: lem:4.12#slices-on-sides | source/paper.txt#lem-4.12@L2689-L2691 | G^q_k, H^q_k lie on opposite sides
EDGE: prop:4.1 | source/paper.txt#lem-4.12@L2688-L2692 | Prop 3.7 is applied to M-hat_{0,inf}; its premise that this map has the law of the quadrant map is Prop 4.1 with n = 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P8(ii),(iii): distances and q-most geodesics in M^R (resp. M^L) agree with those in M-hat, and y_k, beta_0 are functions of M^L; needed to see that G_k (resp. H_k) is a function of M^R (resp. M^L). The premise of Prop 3.7 (M-hat_{0,inf} has the quadrant law) is not stated at this place in the paper; the DEP on prop:4.1 records it (global review F2).

NODE: lem:4.12
KIND: theorem
TITLE: Lemma 4.12: the slices G^q_k, k >= 1, are i.i.d.; the slices H^q_k, k >= 1, are i.i.d.; the two families are independent
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L2686-L2687
PROOF_SOURCE: source/paper.txt#lem-4.12-proof@L2688-L2692
CONTRACT_ID: paper.lemma_4_12
CONTRACT_VERSION: 3
SOURCE_HYPOTHESES: Weights W (asm:weights); XDP in {LDP, SDP}; q in {L,R} (left : Bool); all maps coupled through the walk Z (L2039-2071)
SOURCE_QUANTIFIERS: XDP; q; k in Z>=1 (families)
SOURCE_CONCLUSION: almost surely all slices G^q_k, H^q_k, k >= 1, are defined (anchor conjunct, AUTO-14); {G^q_k}_{k>=1} are independent and identically distributed; {H^q_k}_{k>=1} are independent and identically distributed; the two families {G^q_k}_{k>=1} and {H^q_k}_{k>=1} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_4_12.lean
FROZEN_DECL: BipolarBusemann.lemma_4_12
FROZEN_ANCHOR_ID: thm.lemma_4_12.v3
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: def:LocalMap.mirror, lem:2.14, def:betaL, def:betaR, def:betaV, def:tauK, def:xk, lem:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:LocalMap.mirror | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | reflection exchanges leftmost and rightmost
EDGE: lem:2.14 | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | phi(lambda-bar_0) = lambda_0
EDGE: def:betaL | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | leftmost path from -inf (barred version)
EDGE: def:betaR | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | rightmost path to infinity (barred version)
EDGE: def:betaV | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | beta_{tau_1} leftmost from lambda_{tau_1}^- = x_1
EDGE: def:tauK | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | tau_1 per (4.2)
EDGE: def:xk | source/paper.txt#prop-4.1-first-proof@L2749-L2754 | x_0, x_1
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2751-L2753 | lambda_{tau_1}^- = x_1, so beta_{tau_1} is the leftmost path from x_1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 4a: (M_0^L, M_0^R) = (mirror pi_1 Spl, mirror pi_2 Spl)(mirror m); mirror_* mu_Omega = mu_{Omega*} and IS-2 for Omega*.

NODE: prop:4.1#hatprime-left-boundary
KIND: step
TITLE: beta^L_{tau_1} is measurable with respect to M_0^L: it does not cross phi(beta-bar_0^L) u {lambda_0}, does not touch beta_{tau_1} in the interior, and lies weakly left of the infinite simple path phi(beta-bar_0^L) u {lambda_0} u phi(beta-bar_0^R)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2781
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2781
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
DEPS: def:4.1#simple-boundary, lem:2.13#no-crossing, prop:4.1#IS-3-equivariance, def:betaV, def:betaL, def:hatMap_prime, lem:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#simple-boundary | source/paper.txt#prop-4.1-first-proof@L2772-L2774 | 'by a similar argument as the one below (4.1)': beta^L_n u beta_n simple, beta^L_n does not touch beta_n in the interior
EDGE: lem:2.13#no-crossing | source/paper.txt#prop-4.1-first-proof@L2772-L2776 | non-crossing of boundary paths
EDGE: prop:4.1#IS-3-equivariance | source/paper.txt#prop-4.1-first-proof@L2773-L2781 | positions of phi(beta-bar_0^L), lambda_0, phi(beta-bar_0^R) and the missing edges of M_0^L
EDGE: def:betaV | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | beta_{tau_1}
EDGE: def:hatMap_prime | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | M-hat'_{tau_1,inf}
EDGE: def:betaL | source/paper.txt#prop-4.1-first-proof@L2770-L2772 | beta^L_{tau_1}, leftmost path from -inf
EDGE: lem:4.3 | source/paper.txt#prop-4.1-first-proof@L2770-L2773 | lambda_{tau_1}^- = lambda_0^+ = x_1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Verified sound in S4-P4: beta_0^R is weakly right of beta_{tau_1} (rightmost vs leftmost from the same vertex) and meets phi(beta-bar_0^L) u {lambda_0} only at x_1.

NODE: prop:4.1#hat-measurable
KIND: step
TITLE: (M-hat_{tau_1,inf}, lambda_{tau_1}) = a(M_0^R): the submap of M_0^R minus {lambda_0} weakly left of phi(beta-bar_0^L) u {lambda_0} u beta_0^R, with no missing edges
STATEMENT_SOURCE: source/paper.txt#prop-4.1-first-proof@L2804-L2810
PROOF_SOURCE: source/paper.txt#prop-4.1-first-proof@L2804-L2810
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
EDGE: prop:4.1#hat-right-boundary | source/paper.txt#prop-4.1-first-proof@L2803-L2804 | its boundaries are measurable with respect to M_0^R
EDGE: def:hatMap | source/paper.txt#prop-4.1-first-proof@L2804-L2810 | M-hat_{tau_1,inf}, no missing edges
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#prop-4.1-first-proof@L2804-L2810 | no missing edges in M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: eq:1.9, eq:4.7, ext:strong-markov-walk, ext:rw-oscillation, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#lem-4.13-proof@L2891-L2893 | L and R both have zero mean and finite variance by (1.9)
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2891-L2893 | the stopping times
EDGE: ext:strong-markov-walk | source/paper.txt#lem-4.13-proof@L2891-L2893 | iterating the finiteness at the successive stopping times
EDGE: ext:rw-oscillation | source/paper.txt#lem-4.13-proof@L2891-L2893 | zero mean walks L and R oscillate, so N_k^L (level below L(N_k^R)) and the level R(N_k^L-1)-1 are reached
EDGE: def:Step | source/paper.txt#lem-4.13@L2885-L2889 | R has steps in Z>=-1 so the level R(N_k^L-1)-1 is hit exactly (paper asserts skip-freeness in the remark after the statement)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: lem:2.7, def:2.2, def:M0inf, def:betaV, def:1.2.lrpaths, eq:4.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-4.13-proof@L2958-L2960 | Lemma 2.7(1): sizes of the boundaries from L(j) >= L(N_k^R)
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L2958-L2962 | upper-left boundary of M_{N_k^R,j}
EDGE: def:M0inf | source/paper.txt#lem-4.13-proof@L2964-L2965 | beta_0^L is the left boundary of M_{0,inf}
EDGE: def:betaV | source/paper.txt#lem-4.13-proof@L2962-L2970 | definition of beta_0: leftmost, cannot be crossed from right to left
EDGE: def:1.2.lrpaths | source/paper.txt#lem-4.13-proof@L2960-L2970 | beta_0^L
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2958-L2958 | j <= N_k^L - 1 gives L(j) >= L(N_k^R) by the definition of N_k^L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
DEPS: lem:4.13#P2-step, lem:2.7, def:2.3#case-1b, eq:4.7, def:2.2, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L2988-L2990 | 'By the last two paragraphs, lambda^+_{N_k^L-1} in beta_0'
EDGE: lem:2.7 | source/paper.txt#lem-4.13-proof@L2990-L2997 | Lemma 2.7(1),(2): the upper-right boundary is increasing and keeps its size
EDGE: def:2.3#case-1b | source/paper.txt#lem-4.13-proof@L2998-L3004 | checking the cases of Definition 2.3: Case (1)(b) since R(N_{k+1}^R) = R(N_k^L - 1) - 1
EDGE: eq:4.7 | source/paper.txt#lem-4.13-proof@L2997-L3004 | R(N_{k+1}^R) = R(N_k^L - 1) - 1
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L2990-L2997 | upper-right boundary and its east ending point
EDGE: def:Step | source/paper.txt#lem-4.13-proof@L2991-L3004 | R downward skip-free: R(j) >= R(N_k^L-1) before the first hit of R(N_k^L-1)-1, and the last step is (1,-1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3044-L3045 | beta_before lies in M_{-inf,N_k^L-1} (Property 2)
EDGE: lem:2.13.submap | source/paper.txt#lem-4.13-proof@L3036-L3046 | cases (i),(ii) by Lemma 2.13
EDGE: lem:2.13#no-crossing | source/paper.txt#lem-4.13-proof@L3036-L3046 | one-sidedness of M_{-inf,n} and M_{n,inf}
EDGE: def:2.1 | source/paper.txt#lem-4.13-proof@L3012-L3016 | edges of M_k do not start from the east ending point (Definitions 2.1, 2.2)
EDGE: def:2.2 | source/paper.txt#lem-4.13-proof@L3012-L3016 | east ending point of the upper-right boundary
EDGE: def:IsBipolar | source/paper.txt#lem-4.13-proof@L3046-L3052 | (iii) 'by basic properties of bipolar-oriented planar maps'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
EDGE: lem:4.13#P2-step | source/paper.txt#lem-4.13-proof@L3059-L3060 | edges of beta_0 before lambda^+_{N_k^L-1} lie in M_{-inf,N_k^L-1}
EDGE: lem:4.13#P4-step | source/paper.txt#lem-4.13-proof@L3059-L3060 | edges of beta_0 after lambda^+_{N_k^L-1} lie in M_{N_{k+1}^R,inf}
EDGE: def:M0inf | source/paper.txt#lem-4.13-proof@L3053-L3055 | beta_0^L is the left boundary of M_{0,inf}
EDGE: def:2.3#case-2b | source/paper.txt#lem-4.13-proof@L3054-L3055 | the face F_k and lambda_{N_k^L} in E(F_k)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
EDGE: lem:4.13#finite | source/paper.txt#lem-4.13-proof@L2949-L2950 | N_k -> infinity so that the time intervals cover Z>=0
EDGE: eq:4.11 | source/paper.txt#lem-4.13-proof@L2949-L2953 | S_1 in E(M-hat)
EDGE: eq:4.12 | source/paper.txt#lem-4.13-proof@L2949-L2953 | S_2 in E(M-hat' minus beta_0)
EDGE: def:2.9 | source/paper.txt#lem-4.13-proof@L2949-L2950 | S_1 u S_2 = E(M_{0,inf}) by the infinite KMSW procedure
EDGE: def:2.11#edge-enumeration | source/paper.txt#lem-4.13-proof@L2949-L2950 | {lambda_j} enumerates the non-missing edges
EDGE: def:hatMap | source/paper.txt#lem-4.13-proof@L2950-L2951 | definition of M-hat_{0,inf}
EDGE: def:hatMap_prime | source/paper.txt#lem-4.13-proof@L2950-L2951 | definition of M-hat'_{0,inf}
EDGE: def:4.1#flags-and-boundaries | source/paper.txt#lem-4.13-proof@L2950-L2953 | E(M-hat) and E(M-hat' minus beta_0) are disjoint (shared boundary beta_0 only)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route of the source. Depends on the external theorem [Ber93] (ext:ber93), which the audit could not read (S4-Q4, section 8).

NODE: prop:4.1#bcomb-weights
KIND: step
TITLE: B-comb route: weight bookkeeping: P[L-hat|[0,n] = p] = nu_L(p) times the sum over admissible forced-step sets S of the product of h(f_i - f_{i-1})
STATEMENT_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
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
DEPS: prop:4.1#law-pieces-iid, lem:4.13#second-statement, eq:4.7, eq:4.9, lem:4.13#finite, ext:strong-markov-walk, def:Weights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#law-pieces-iid | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L161 | pieces and floors; N_k^L depends on L alone; discarded segments contribute probability 1
EDGE: lem:4.13#second-statement | review/plans/fluctuation-design.md#part-IV-b-comb@L161-L162 | the replacing step is the forced (1,-1) at N_{k+1}^R
EDGE: eq:4.7 | review/plans/fluctuation-design.md#part-IV-b-comb@L155-L156 | the floors and the exit time N_k^L
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L162 | nu_1 = nu(1,-1) and the weights nu(p)
EDGE: eq:4.9 | review/plans/fluctuation-design.md#part-IV-b-comb@L156-L156 | Z-hat is the concatenation of the excursions
EDGE: lem:4.13#finite | review/plans/fluctuation-design.md#part-IV-b-comb@L155-L156 | all N_k a.s. finite, so discarded excursions have probability 1
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L160 | strong Markov at N_k^R: pieces are i.i.d.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route AUTO-10 (Prop 4.1's law statement via the B-comb/B-law identity, no [Ber93]); NOT in the paper. Modelled from S4 section 5 (a source audit, not a design plan) by its top-level inputs only. S4: needs from Lemma 4.13 exactly what the paper proves (stopping-time structure, finiteness, the forced step, the KMSW side); the R-coordinate being nu_{R|L} given L-hat is prop:4.1#law-R-coordinate. Weight bookkeeping verified exactly (S4 section 5, quadrant.py lhat).

NODE: prop:4.1#bcomb-identity
KIND: step
TITLE: B-comb route: the B-comb identity sum_S prod h(f_i - f_{i-1}) = U(l_n), hence P[L-hat|[0,n] = p] = nu_L(p) U(l_n) (the first-coordinate law of P-hat_{(0,0)} in the form (3.4))
STATEMENT_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
PROOF_SOURCE: review/plans/fluctuation-design.md#part-IV-b-comb@L157-L162
CONTRACT_ID: E.step.prop4_1.bcomb_identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Weights Omega satisfy (1.3)-(1.5) (asm:weights); all maps coupled through the bi-infinite walk Z=(L,R) with i.i.d. increments of law nu (1.8) via the finite/infinite KMSW procedure (Defs 2.3, 2.9) (L2039-2071); l_n the final position of the path p
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: for upward skip-free L the admissible sets S correspond bijectively to subsets of levels (exactly one admissible time t(f) = 1 + max{t : l_t < f} per level f), so sum_S prod h(f_i - f_{i-1}) = sum_k P[H_1 + ... + H_k <= l_n] = U(l_n) with P[H = j] = h(j); consequently the prefix law of the walk Z-hat is P[Z-hat|[0,n] = p] = nu(p) U(l_n) for every path p with nonnegative first coordinate (the prefix form (3.4) of P-hat_{(0,0)}); in particular the first coordinate has path law nu_L(p) U(l_n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.1#bcomb-weights, prop:4.1#bcomb-ladder-law, def:ladderH, def:Weights.U, def:Step, def:Weights.nu, def:IsQuadrantLaw
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.1#bcomb-weights | review/plans/fluctuation-design.md#part-IV-b-comb@L160-L162 | the weight formula nu(p) sum_S prod h
EDGE: def:ladderH | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | ladder heights H_k
EDGE: def:Weights.U | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | U(x) = sum_k P[H_k <= x]
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | h(j) = P[a <= -j]/nu_1 defined from the L-marginal and nu_1
EDGE: def:IsQuadrantLaw | review/plans/fluctuation-design.md#part-IV-b-comb@L162-L162 | target: prefix law nu(p) U(l_n) of (3.4)
EDGE: prop:4.1#bcomb-ladder-law | review/plans/fluctuation-design.md#part-IV-b-comb@L159-L159 | P[H=j] = h(j) and H_k a sum of i.i.d. copies
EDGE: def:Step | review/plans/fluctuation-design.md#part-IV-b-comb@L158-L158 | L is upward skip-free: exactly one admissible up-step per level
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
SOURCE_CONCLUSION: the law of L-hat under P equals the marginal law of the first coordinate under P-hat_{(0,0)}; indeed the prefix laws of the whole walk Z-hat equal those of P-hat_{(0,0)} (nu(p) U(l_n)), of which the first-coordinate statement is the marginal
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 / S4-Q4: re-route keeping the statement; modelled by its top-level inputs via the pinned design record L153-L165 (CORPUS, AUTO-16). Closure: bcomb-weights (B-law), bcomb-ladder-law (F4 of the design: exact ladder-height law), bcomb-identity (B-comb); needs nothing of (4.13), (4.14), ext:ber93, ext:fel71-duality.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ROUTES cover the identification of the first-coordinate law of Z-hat (the only place the two proofs differ); the reduction and the R-coordinate are common.

NODE: prop:4.1#proof
KIND: step
TITLE: Proof of Prop 4.1: independence (via the reflection at tau_1) and identification of the law of the quadrant map (via Lemma 4.13)
STATEMENT_SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
PROOF_SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L3100. Standard time-reversal lemma.

NODE: prop:4.1#bcomb-ladder-law
KIND: step
TITLE: B-comb route: exact law of the strict descending ladder height of the upward skip-free walk L: P[H_1 = j] = P[a <= -j]/nu_1, a probability law h, and H_k is a sum of k i.i.d. copies
STATEMENT_SOURCE: review/plans/fluctuation-design.md#lemma-F4@L65-L66
PROOF_SOURCE: review/plans/fluctuation-design.md#lemma-F4@L65-L72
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
DEPS: def:Weights.nu, def:Step, eq:1.9, def:ladderH, def:Weights.lawN, eq:3.1#Tk-finite, ext:strong-markov-walk, ext:rw-oscillation
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F4@L70-L72 | P[H_1 = j] = F0 times the sum over e of p(-e-j) = F0 P[a <= -j], with the L-marginal of nu and nu_1 = nu(1,-1)
EDGE: def:Step | review/plans/fluctuation-design.md#lemma-F4@L67-L68 | L has steps <= 1, so visits to e before the first hitting time of e+1 are counted (skip-freeness)
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F4@L71-L72 | zero mean gives sum_j P[a <= -j] = E[a^-] = nu_1 and E[a^2; a<0] = sigma^2 - nu_1
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F4@L65-L66 | the ladder height H_1 and the first descent time T
EDGE: def:Weights.lawN | review/plans/fluctuation-design.md#lemma-F4@L65-L67 | the walk L on [0,inf) started from 0, sums over t of P[L_t = e, T > t]
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F4@L71-L71 | P[T < infinity] = 1, so the law of H_1 sums to 1
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F3-F4@L61-L69 | the ladder increments are i.i.d. (F3) and the strong Markov property at sigma_e gives g(e) = F0
EDGE: ext:rw-oscillation | review/plans/fluctuation-design.md#lemma-F4@L68-L68 | by F2 the first hitting time sigma_e of the level e+1 is a.s. finite (limsup L = +infinity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-verifier2/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-10/AUTO-16/AUTO-17), not in the paper. The design record cites this law as F4 without proof in L153-L165; PROOF_SOURCE pinned by the orchestrator to the proof of Lemma F4 in the design record (L65-L72). Supplies the ingredient the B-comb identity needs and that the extractor left out.


## Coverage

ITEM: inv:heading:L2541
KIND: heading
SOURCE: source/paper.txt#sec-4.4@L2541-L2541
DISPOSITION: EXCLUDED
REASON: section heading (4.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:figure:10
KIND: heading
SOURCE: source/paper.txt#fig-10@L2580-L2583
DISPOSITION: EXCLUDED
REASON: Figure 10 illustrates Definition 4.11 / the geodesics P_{x_k}, P_{y_k}; its content is in the text (Def 4.11, Lemma 4.10, proof of Prop 1.8(v)) and no proof relies on content only shown there
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:argument:4.9
KIND: claim
SOURCE: source/paper.txt#arg-4.9@L2597-L2622
DISPOSITION: NODE arg:4.9, arg:4.9#paths-from-x-in-hat, arg:4.9#properties-of-hat, arg:4.9#strong-markov-forward, arg:4.9#dual-weights-version, arg:4.9#reflection-identity, arg:4.9#IS-4, arg:4.9#reflect-dictionary, arg:4.9#strong-markov-back, arg:4.9#IS-5, arg:4.9#paths-from-y-in-hat, arg:4.9#q-flip
REASON: Argument 4.9 as step nodes: the eight transport steps (S4-P6), the reflection identity (S4-P5) and the clean statements IS-4/IS-5; final paragraph = q-flip
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:4.10
KIND: lemma
SOURCE: source/paper.txt#lem-4.10@L2626-L2630
DISPOSITION: NODE lem:4.10, lem:4.10#unique-from-y, lem:4.10#coalescence-from-y
REASON: statement (k in Z read Z>=0, S4-T2) and the two claims as steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L2634
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-1.8@L2634-L2661
DISPOSITION: NODE prop:1.8.exists_y#proof, prop:1.8.i#proof, prop:1.8.ii#proof, prop:1.8.iii#proof, prop:1.8.iv#proof, prop:1.8.v#geodesics-in-hat, prop:1.8.v#sides-of-P0, prop:1.8.v#X-determined, prop:1.8.v#Y-determined, prop:1.8.v#apply-prop-3.7, prop:1.8.v#proof, prop:1.8.z#hat-tau-minus-1, prop:1.8.z#paths-from-z, prop:1.8.exists_z#proof, prop:1.8.law_z#identify, prop:1.8.law_z#proof
REASON: proof of Proposition 1.8: assembly nodes for exists_y, i-iv, v, exists_z, law_z with the steps of (v) and of the last statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2658:BG25
KIND: citation
SOURCE: source/paper.txt#proof-prop-1.8-last@L2658-L2660
DISPOSITION: NODE prop:1.8.z#paths-from-z
REASON: the adapted [BG25, Lemma 5.2] is used (adaptation (1) of Thm 1.6's proof); consumed as bg25:lem5.2#reachable-hat (slice D)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2664:BBGW26
KIND: citation
SOURCE: source/paper.txt#sec-4.4-bbgw@L2664-L2665
DISPOSITION: EXCLUDED
REASON: announcement of a future use in [BBGW26]; attribution only, feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.6
KIND: display
SOURCE: source/paper.txt#eq-4.6@L2666-L2675
DISPOSITION: NODE eq:4.6, eq:4.6#smallest-numbers
REASON: (4.6) and the existence of the smallest pair (S4-P9(iii) SOURCE_GAP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:definition:4.11
KIND: definition
SOURCE: source/paper.txt#def-4.11@L2676-L2680
DISPOSITION: NODE def:sliceH
REASON: frozen definition anchor def:sliceH
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:4.12
KIND: lemma
SOURCE: source/paper.txt#lem-4.12@L2686-L2687
DISPOSITION: NODE lem:4.12
REASON: frozen root lem:4.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L2688
KIND: proof-region
SOURCE: source/paper.txt#lem-4.12-proof@L2688-L2692
DISPOSITION: NODE lem:4.12#slices-defined, lem:4.12#G-iid, lem:4.12#H-iid, lem:4.12#slices-on-sides, lem:4.12#independence-sides
REASON: three claims of the proof as steps (S4-P6, P8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L2697
KIND: heading
SOURCE: source/paper.txt#sec-4.5@L2697-L2698
DISPOSITION: EXCLUDED
REASON: section heading (4.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2700:BG25
KIND: citation
SOURCE: source/paper.txt#sec-4.5-intro@L2699-L2701
DISPOSITION: EXCLUDED
REASON: the proof adapts [BG25, Prop 5.1] and [BG25, Section 5.5]; attribution only (no step of those proofs is cited; Lemma 4.13 is proved in full in the paper and the paper says the BG25 characterisations do not carry over)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:figure:11
KIND: heading
SOURCE: source/paper.txt#fig-11@L2705-L2712
DISPOSITION: EXCLUDED
REASON: Figure 11 illustrates the four paths and the maps M_0^L, M_0^R; their positions are stated in the text (L2749-2757, L2770-2810) and modelled by prop:4.1#IS-3-equivariance and its consumers
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L2725
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-first-proof@L2725-L2816
DISPOSITION: NODE prop:4.1#independence-statement, prop:4.1#stationarity-reduction, prop:4.1#halves-independent, prop:4.1#IS-1, prop:4.1#IS-2, prop:4.1#IS-3-equivariance, prop:4.1#reflect-independence, prop:4.1#hatprime-left-boundary, prop:4.1#hatprime-measurable, prop:4.1#hat-right-boundary, prop:4.1#hat-measurable, prop:4.1#IS-3-factorisation, prop:4.1#independence-at-tau1, prop:4.1#independence-from-tau1-to-0, prop:4.1#IS-3prime-shift
REASON: first statement of Prop 4.1 with IS-1, IS-2, IS-3 (equivariance and factorisation), IS-3' as steps (S4-P4, P10, Q1, Q2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2825:GHS26
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-idea@L2825-L2825
DISPOSITION: EXCLUDED
REASON: [GHS26, Lemma 2.1]: 'this idea has already appeared'; attribution only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2825:BG25
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-idea@L2825-L2825
DISPOSITION: EXCLUDED
REASON: [BG25, Section 5.5]: 'this idea has already appeared'; attribution only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:4.13
KIND: lemma
SOURCE: source/paper.txt#lem-4.13@L2844-L2880
DISPOSITION: NODE lem:4.13, lem:4.13#first-statement, lem:4.13#second-statement, lem:4.13#built-from-Zhat
REASON: Lemma 4.13: three statements as steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L2836:Ber93
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-idea@L2836-L2837
DISPOSITION: NODE ext:ber93
REASON: [Ber93, Theorems 2.3 and 2.4(i)] named as the tool for the law of Z-hat; external leaf of the paper's route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.7
KIND: display
SOURCE: source/paper.txt#lem-4.13@L2845-L2851
DISPOSITION: NODE eq:4.7
REASON: definition of the stopping times (4.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:figure:12
KIND: heading
SOURCE: source/paper.txt#fig-12@L2858-L2864
DISPOSITION: EXCLUDED
REASON: Figure 12 illustrates the times N_k^R, N_k^L, N_{k+1}^R and the face F_k; the content is in the statement and the proof of Lemma 4.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.8
KIND: display
SOURCE: source/paper.txt#lem-4.13@L2868-L2872
DISPOSITION: NODE eq:4.8
REASON: (4.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.9
KIND: display
SOURCE: source/paper.txt#lem-4.13@L2873-L2880
DISPOSITION: NODE eq:4.9
REASON: (4.9) the concatenated walk
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L2891
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L2891-L3063
DISPOSITION: NODE lem:4.13#finite, lem:4.13#induction, lem:4.13#P1-step, lem:4.13#P2-step, lem:4.13#P4-step, lem:4.13#P3-no-crossing, lem:4.13#P3-step, lem:4.13#partition-of-times, lem:4.13#first-statement, lem:4.13#second-statement, lem:4.13#built-from-Zhat
REASON: proof of Lemma 4.13: finiteness, the four inductive properties (S4-P3), the partition argument and the three conclusions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.10
KIND: display
SOURCE: source/paper.txt#lem-4.13-proof@L2916-L2921
DISPOSITION: NODE eq:4.10
REASON: (4.10) in Property 4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.11
KIND: display
SOURCE: source/paper.txt#lem-4.13-proof@L2929-L2936
DISPOSITION: NODE eq:4.11
REASON: (4.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.12
KIND: display
SOURCE: source/paper.txt#lem-4.13-proof@L2937-L2946
DISPOSITION: NODE eq:4.12
REASON: (4.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3064
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-law-proof@L3064-L3143
DISPOSITION: NODE prop:4.1#law-statement, prop:4.1#law-reduction, prop:4.1#law-pieces-iid, prop:4.1#law-R-coordinate, prop:4.1#law-route-ber93, prop:4.1#law-route-bcomb, prop:4.1#ber93-flip-description, prop:4.1#ber93-thm24, prop:4.1#ber93-thm23, prop:4.1#bcomb-weights, prop:4.1#bcomb-ladder-law, prop:4.1#bcomb-identity
REASON: law statement: reduction, pieces, R-coordinate, and the two routes for the first-coordinate law (paper's [Ber93] route and the adopted B-comb route, AUTO-10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3080:Ber93
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-proof@L3079-L3080
DISPOSITION: NODE ext:ber93, prop:4.1#ber93-flip-description
REASON: [Ber93, Thm 2.4(i)] setting after reversing signs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3084:Ber93
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-proof@L3084-L3085
DISPOSITION: NODE ext:ber93, prop:4.1#ber93-thm24
REASON: [Ber93, Thm 2.4(i)] application: law of L-hat = P^up
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3085:Ber93
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-proof@L3085-L3086
DISPOSITION: NODE ext:ber93, prop:4.1#ber93-thm24
REASON: [Ber93, Thm 2.4(i)] (same application)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3086:Ber93
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-proof@L3086-L3087
DISPOSITION: NODE ext:ber93, prop:4.1#ber93-thm23
REASON: [Ber93, Thm 2.3] application: P^up is the h-transform
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.13
KIND: display
SOURCE: source/paper.txt#prop-4.1-law-proof@L3087-L3095
DISPOSITION: NODE eq:4.13
REASON: definition of h (4.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3100:Fel71
KIND: citation
SOURCE: source/paper.txt#prop-4.1-law-proof@L3099-L3101
DISPOSITION: NODE ext:fel71-duality
REASON: duality lemma [Fel71, p. 395, XII.2] used in (4.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:4.14
KIND: display
SOURCE: source/paper.txt#prop-4.1-law-proof@L3101-L3137
DISPOSITION: NODE eq:4.14
REASON: U = h by duality (4.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2546:barred-objects
KIND: definition
SOURCE: source/paper.txt#sec-4.4-intro@L2546-L2572
DISPOSITION: NODE def:4.4#barred-objects
REASON: the reflected objects: Omega*, phi(M_{-inf,inf}) and the barred counterparts (1)-(4) (also recalled at L2720-2724)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2554:fix-q
KIND: proof-region
SOURCE: source/paper.txt#sec-4.4-intro@L2554-L2559
DISPOSITION: EXCLUDED
REASON: convention: the same q in {L,R} is fixed throughout Section 4.4 and its exact choice does not matter; carried by the q hypothesis of each node and by arg:4.9#q-flip
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2573:beta-V-identities
KIND: claim
SOURCE: source/paper.txt#sec-4.4-betaV@L2573-L2592
DISPOSITION: NODE def:4.4#beta-V-identities, arg:4.9#reflection-identity
REASON: beta_{-1}^V = beta_{tau_{-1}}, beta_0^V = beta_0, beta_1^V := beta_{tau_1} and the reflection identities phi(x_1) = x-bar_1, phi(beta_1^V) = beta-bar_0^R, phi(beta_0^R) = beta-bar_1^V, phi(M-hat_{tau_1,inf}) = M-hat-bar_{tau-bar_1,inf} (S4-P5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2619:q-flip
KIND: claim
SOURCE: source/paper.txt#arg-4.9@L2619-L2622
DISPOSITION: NODE arg:4.9#q-flip
REASON: q <-> q-bar after reflection; all results of Section 4.4 hold for arbitrary q
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2640:prop-1.8-v
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-1.8-v@L2640-L2649
DISPOSITION: NODE prop:1.8.v#proof, prop:1.8.v#geodesics-in-hat, prop:1.8.v#sides-of-P0, prop:1.8.v#X-determined, prop:1.8.v#Y-determined, prop:1.8.v#apply-prop-3.7
REASON: proof of Property (v)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2650:prop-1.8-last
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-1.8-last@L2650-L2661
DISPOSITION: NODE prop:1.8.z#hat-tau-minus-1, prop:1.8.z#paths-from-z, prop:1.8.exists_z#proof, prop:1.8.law_z#identify, prop:1.8.law_z#proof
REASON: proof of the last statement (Y_{-1} exists, Y_{-1} =d Y)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2699:section-4.5-intro
KIND: proof-region
SOURCE: source/paper.txt#sec-4.5-intro@L2699-L2701
DISPOSITION: EXCLUDED
REASON: introductory sentences of 4.5 (what is proved, adaptation of BG25); no mathematical claim beyond the two statements of Prop 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2720:reflection-recall
KIND: claim
SOURCE: source/paper.txt#prop-4.1-first-proof@L2720-L2724
DISPOSITION: NODE prop:4.1#IS-1, def:4.4#barred-objects
REASON: recall of the dual weights Omega* and of the reflection symmetry of Lemma 2.14 for the first statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2737:interpretation
KIND: claim
SOURCE: source/paper.txt#prop-4.1-first-proof@L2737-L2748
DISPOSITION: NODE prop:4.1#IS-2
REASON: geometric reading of the independence under the Omega*-map via Lemma 2.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2749:apply-reflection
KIND: claim
SOURCE: source/paper.txt#prop-4.1-first-proof@L2749-L2757
DISPOSITION: NODE prop:4.1#IS-3-equivariance, prop:4.1#reflect-independence
REASON: translation of the independence back to M_{-inf,inf} through the reflection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2758:measurable-claim
KIND: claim
SOURCE: source/paper.txt#prop-4.1-first-proof@L2758-L2769
DISPOSITION: NODE prop:4.1#IS-3-factorisation
REASON: claim: M-hat'_{tau_1,inf} measurable w.r.t. M_0^L and (M-hat_{tau_1,inf}, lambda_{tau_1}) w.r.t. M_0^R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2770:hatprime-boundary
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-first-proof@L2770-L2789
DISPOSITION: NODE prop:4.1#hatprime-left-boundary, prop:4.1#hatprime-measurable
REASON: paragraph 'First, the left boundary of M-hat'_{tau_1,inf} ...'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2790:hat-boundary
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-first-proof@L2790-L2810
DISPOSITION: NODE prop:4.1#hat-right-boundary, prop:4.1#hat-measurable
REASON: paragraph 'Meanwhile, note that lambda_{tau_1} = beta_0^R(1) ...'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2811:independence-conclusion
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-first-proof@L2811-L2816
DISPOSITION: NODE prop:4.1#independence-at-tau1, prop:4.1#independence-from-tau1-to-0, prop:4.1#IS-3prime-shift
REASON: conclusion of the first statement via Lemma 4.3 and the strong Markov property (S4-P10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2817:second-statement-idea
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-law-idea@L2817-L2837
DISPOSITION: NODE lem:4.13, prop:4.1#law-reduction, prop:4.1#stationarity-reduction
REASON: strategy paragraph for the law statement: decomposition into left/right KMSW excursions, concatenation Z-hat, comparison with the law of Def 3.1; its claims are proved in Lemma 4.13 and the law proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2882:lem413-remarks
KIND: claim
SOURCE: source/paper.txt#lem-4.13@L2882-L2889
DISPOSITION: NODE eq:4.7, lem:4.13
REASON: remarks: relation to [BG25, Lemmas 5.12, 5.13] and the asymmetry of (4.7) (<= for N^L, = for N^R, downward skip-free R essential)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2894:four-properties
KIND: claim
SOURCE: source/paper.txt#lem-4.13-proof@L2894-L2927
DISPOSITION: NODE lem:4.13#induction
REASON: the four properties 1-4 proved by induction in k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2929:properties-imply-lemma
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L2929-L2957
DISPOSITION: NODE lem:4.13#partition-of-times, lem:4.13#first-statement, lem:4.13#second-statement, lem:4.13#built-from-Zhat
REASON: how the properties prove the three statements of the lemma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2958:property-1
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L2958-L2971
DISPOSITION: NODE lem:4.13#P1-step
REASON: Property 1, case k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2972:property-2
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L2972-L2987
DISPOSITION: NODE lem:4.13#P2-step
REASON: Property 2, case k (S4-P3 SOURCE_GAP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L2988:property-4
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L2988-L3006
DISPOSITION: NODE lem:4.13#P4-step
REASON: Property 4, case k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3007:property-3
KIND: proof-region
SOURCE: source/paper.txt#lem-4.13-proof@L3007-L3063
DISPOSITION: NODE lem:4.13#P3-no-crossing, lem:4.13#P3-step
REASON: Property 3, case k, with the no-crossing claim L3025-3052
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3075:Lhat-description
KIND: claim
SOURCE: source/paper.txt#prop-4.1-law-proof@L3075-L3080
DISPOSITION: NODE prop:4.1#law-pieces-iid, prop:4.1#ber93-flip-description, prop:4.1#bcomb-weights
REASON: description of L-hat as a flipped nu_L walk (S4-P7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3138:law-conclusion
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-law-proof@L3138-L3143
DISPOSITION: NODE prop:4.1#law-R-coordinate, prop:4.1#law-statement
REASON: conclusion: first-coordinate law and conditional law of R-hat steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: cov:prop:4.1#proof
KIND: proof-region
SOURCE: source/paper.txt#prop-4.1-proof@L2697-L3143
DISPOSITION: NODE prop:4.1#proof
REASON: proof region of Prop 4.1 (both statements)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-E/sonnet

## Report

**Source ranges read.** paper.txt L2541-L3143 in full (also L437-L490 Prop 1.8 statement, L2295-L2330 Thm 1.6 proof changes for the adapted [BG25, Lemma 5.2]); PDF pp. 41-49 for hats/bars, (4.6)-(4.14) and Figures 10-12; `review/source-audit/S4.md` (P1-P10, Q1-Q4, T1-T3, sections 3-6, 8); `ERRATA.md` (AUTO-1..14, E-cand-1/4); `graph/INVENTORY.md` (E rows); `graph/anchor-table.md` and the two frozen statements (`Frozen/Anchors/lemma_4_12.lean`, `Frozen/Quadrant/sliceH.lean`, statements only); slices A-D packets (IDs and titles/blocks for cross-slice edges). No secondary source was read (none assigned to E; [BG25, Section 5.5] is attribution only).

**Counts.** 91 nodes owned: 68 step, 4 application, 6 display, 5 definition (incl. frozen `def:sliceH`), 2 lemma (`lem:4.10`, `lem:4.13`), 1 theorem (frozen root `lem:4.12`), 1 claim (`arg:4.9`), 2 route, 2 external (`ext:ber93`, `ext:fel71-duality`). 389 `EDGE` lines (= DEPS + ROUTES entries; checked one-to-one). Coverage: 59 ITEM records = the 35 inventory items of slice E plus 24 added `inv:Lnnn:slug` items; 48 mapped to nodes, 11 EXCLUDED (3 headings/section-intro, 3 figures, 1 convention paragraph L2554, 4 attribution citations: BBGW26, BG25 s5.5 x2, GHS26). Structural self-check run on the union of slices A-E: no unresolved IDs, EDGE/DEPS one-to-one, no cycles, every E node lies in the closure of `prop:4.1`, `prop:1.8.*`, `lem:4.12`; frozen fields of `lem:4.12` and `def:sliceH` match `anchor-table.md`.

**Structure.** `prop:1.8.<part>#proof` assembly nodes for exists_y, i, ii, iii, iv, v, exists_z, law_z (steps for (v) and for the last statement); `arg:4.9` with 11 step nodes (S4-P5/P6, IS-4, IS-5, q-flip); `lem:4.10`, `eq:4.6`, `def:sliceH`, `lem:4.12` (+5 steps); `prop:4.1#proof` -> `prop:4.1#independence-statement` (IS-1, IS-2, IS-3 equivariance/factorisation, IS-3' shift) and `prop:4.1#law-statement`; `lem:4.13` with (4.7)-(4.12) and the four inductive-step nodes (P1, P2, P4, P3 in dependency order, joined by `lem:4.13#induction`).

**Cross-slice edges (to IDs not owned; 65).** A: `asm:weights`, `def:1.2.lrpaths`, `def:2.1`, `def:2.2`, `def:2.3#case-1b`, `def:2.3#case-2b`, `lem:2.7`, `def:IsBipolar`, `def:M0inf`, `def:xk`, `def:beta0V`, `def:yVtx`, `def:zVtx`, `def:Weights.nu`, `def:Weights.lawZ`, `def:Weights.lawN`, `eq:1.9`, `def:IsBusemann`-family (`def:BusemannAlong`, `def:BusemannExists`); B: `def:2.9`, `def:2.9#biinfinite-union`, `def:2.11#edge-enumeration`, `def:betaL`, `def:betaR`, `lem:2.13.boundaries`, `lem:2.13.submap`, `lem:2.13#no-crossing`, `lem:2.14`, `def:Weights.dual`, `def:LocalMap`, `def:LocalMap.mirror`, `def:Weights.IsPlaneLaw`, `claim:2.13#dual-properties`; C: `def:3.1`, `def:IsQuadrantLaw`, `eq:3.3-3.4.wd`, `def:Weights.U`, `def:ladderH`, `def:IsQMostGeodesic`, `prop:3.7`, `ext:strong-markov-walk`; D: `prop:4.1` (root, from `arg:4.9#IS-4`), `def:betaV`, `def:hatMap`, `def:hatMap_prime`, `def:tauK`, `def:4.1#beta-in-Mn`, `def:4.1#simple-boundary`, `def:4.1#flags-and-boundaries`, `lem:4.2`, `lem:4.2#edge-level`, `lem:4.3`, `lem:4.3#stopping-time`, `lem:4.4`, `lem:4.4#suffix-property`, `lem:4.7`, `lem:4.7#slices-defined`, `lem:4.8`, `def:sliceG`, `thm:1.6`, `thm:1.7.i`-`thm:1.7.iv`, `bg25:lem5.2#reachable-hat`. Reverse edges expected from other slices: `prop:4.1` -> `prop:4.1#proof`, `prop:1.8.*` -> `prop:1.8.*#proof`.

**Alternate routes.** The law statement of Prop 4.1: `prop:4.1#law-statement` has ROUTES `prop:4.1#law-route-ber93` (paper: [Ber93, Thms 2.3, 2.4(i)] after sign reversal + (4.13)-(4.14) duality, with `ext:ber93`, `ext:fel71-duality`) and `prop:4.1#law-route-bcomb` (AUTO-10: B-comb identity, steps `bcomb-weights`, `bcomb-identity`, modelled from S4 section 5, a source audit, not from `review/plans`). The routes cover only the first-coordinate law; reduction (`law-reduction`), `law-pieces-iid` and `law-R-coordinate` are common DEPS.

**SOURCE_GAP nodes (32).** Reflection: `def:4.4#beta-V-identities` (S4-P6), `arg:4.9#paths-from-x-in-hat` (P1/P6(1)), `arg:4.9#properties-of-hat` (P6(2)), `#strong-markov-forward` (P6(3)), `#dual-weights-version` (P6(4)), `#reflection-identity` (P5), `#IS-4` (P5/Q3), `#reflect-dictionary` (P6(6)), `#strong-markov-back` (P6(7)), `#IS-5` (P6/Q3); Prop 1.8: `prop:1.8.v#sides-of-P0` (P8(i), P9(ii)), `#Y-determined` (P6, reflected Lemma 4.8 unstated), `#apply-prop-3.7` (P8(ii),(iii)), `prop:1.8.z#hat-tau-minus-1` and `prop:1.8.law_z#identify` (P6); `eq:4.6#smallest-numbers` (P9(iii)); Lemma 4.12: `#H-iid` (P6, Q1), `#slices-on-sides` (P8(i)), `#independence-sides` (P8(ii),(iii)); Prop 4.1 first statement: `IS-2` (P4(b), Q2), `IS-3-equivariance` (P4(c)), `hatprime-measurable`, `hat-measurable`, `IS-3-factorisation` (P4(d), Q1, Q2), `IS-3prime-shift` and `independence-from-tau1-to-0` (P10); Lemma 4.13: `P2-step` (P3), `partition-of-times` (new: disjointness of E(M-hat) and E(M-hat' minus beta_0) unstated), `built-from-Zhat` (S4 section 3, BG25 Lemma 5.13 carry-over); law statement: `law-pieces-iid`, `ber93-flip-description`, `law-R-coordinate` (P7). Typos read as corrected: S4-T2/E-cand-4 (Lemma 4.10 k in Z>=0), S4-T3 (Prop 1.8(ii)).

**New `ext:` IDs.** None; the two externals first cited here (`ext:ber93`, `ext:fel71-duality`) are canonical IDs of EXTRACTION_SPEC section 5, owned by E (the orchestrator deduplicates).

**Uncertainty list.**
1. Sub-range line locators inside Argument 4.9 (L2597-L2622) and inside the long proofs are my best readings of the transcript (paragraph-level, +-2 lines).
2. `arg:4.9#IS-4`/`IS-5` and the IS-1/IS-2/IS-3 nodes are the S4 reconstruction (not stated in the paper), flagged SOURCE_GAP; whether `arg:4.9` should list `arg:4.9#properties-of-hat` directly (currently reached via `dual-weights-version` -> `IS-5`) is a reviewer call.
3. `arg:4.9#IS-4` depends on `prop:4.1` (root) not `prop:4.1#proof`; this is acyclic (nothing in `prop:4.1#proof` uses `arg:4.9`) but the orchestrator should keep that check.
4. `lem:4.13#P1/P2/P4/P3` are modelled as inductive-step pieces taking the induction hypothesis as a local premise (no self-edges); `lem:4.13#induction` joins them.
5. `def:4.4#barred-objects` is a `definition` node without frozen fields; the Omega*-versions of Section 4.1 objects are not given separate nodes (dependence on `claim:2.13#dual-properties` and `lem:2.14` stands for them).
6. `ext:ber93` statement was not readable offline (S4 section 8); its fields describe only the use the paper makes of it. The B-comb route's ladder-height-law input (P[H=j]=P[a<=-j]/nu_1) is attached to `def:Weights.nu`/`def:ladderH` since no slice-C non-route node carries it (the only one is `lem:3.9#route-ladder-law`, an alternative of Lemma 3.9).
7. In `prop:1.8.z#paths-from-z` the dependence is on `bg25:lem5.2#reachable-hat`; the concatenation x_{-1} -> z_k is an unwritten one-liner noted in NOTE, not flagged SOURCE_GAP.

No Lean evidence was sought (only the two frozen statements `lemma_4_12.lean`, `sliceH.lean` were opened, for statements), no anchor ABI was edited or inferred (ABI hashes and identity fields copied from `graph/anchor-table.md` and re-checked programmatically), and no file other than `graph/packets/slice-E.md` was written (the generator scripts and a checking copy live in the session scratchpad).

