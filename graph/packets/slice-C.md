# Slice C extraction packet (paper.txt L1369-L2030, App. B L3346-L3479, BG25 v2 L1911-L2622)

EXTRACTOR: extractor-C/sonnet

## Nodes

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (value in Option Z since T_k may be infinite). Sign convention differs from [BD94] (paper L1396-1400).

NODE: eq:3.1#Tk-finite
KIND: step
TITLE: The ladder epochs T_k are almost surely finite
STATEMENT_SOURCE: source/paper.txt#eq-3.1@L1410-L1414
PROOF_SOURCE: source/paper.txt#eq-3.1@L1410-L1414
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
EDGE: eq:1.9 | source/paper.txt#eq-3.1@L1410-L1412 | zero mean and finite variance of the steps of L
EDGE: ext:rw-oscillation | source/paper.txt#eq-3.1@L1410-L1412 | a non-degenerate mean-zero walk goes below every level, so each T_{k+1} < infinity
EDGE: ext:strong-markov-walk | source/paper.txt#eq-3.1@L1410-L1412 | iteration over k (T_{k+1} - T_k is the first strict descent of the post-T_k walk)
EDGE: def:ladderH | source/paper.txt#eq-3.1@L1410-L1412 | T_k is the k-th ladder epoch
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (value in R>=0 infinity; "H_k <= x" includes T_k < infinity). U(x) = U(floor x) (S3-P1).

NODE: eq:3.2#U-basic
KIND: step
TITLE: Elementary bounds U(0) = 1 and 1 <= U(x) <= floor(x) + 1; U nondecreasing
STATEMENT_SOURCE: source/paper.txt#eq-3.2@L1423-L1423
PROOF_SOURCE: source/paper.txt#eq-3.2@L1423-L1423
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
EDGE: def:Weights.U | source/paper.txt#eq-3.2@L1423-L1423 | definition of U
EDGE: def:ladderH | source/paper.txt#eq-3.2@L1423-L1423 | H_0 = 0 and H_k >= k for the strict ladder heights
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor: the predicate "mu is the law of Z-hat started at x" on measures on N -> Step, in prefix (3.4) form. (3.3)/(3.4) are taken as the definition of P-hat (S3-P2, Q1); the [BD94] limit-conditioning is not used (see ext:bd94-conditioned).

NODE: eq:3.3#kernel-stochastic
KIND: step
TITLE: The kernel p-hat of (3.3) is stochastic: U is harmonic for L killed on entering the negative half-line
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
PROOF_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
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
EDGE: def:Weights.U | source/paper.txt#eq-3.3@L1429-L1436 | harmonic function
EDGE: def:Weights.nu | source/paper.txt#eq-3.3@L1429-L1436 | marginal nu_L of the first coordinate
EDGE: ext:bd94-conditioned | source/paper.txt#eq-3.3@L1422-L1422 | [BD94, Section 2]: U is the harmonic function of the conditioning
EDGE: eq:3.2#U-basic | source/paper.txt#eq-3.3@L1429-L1436 | U(x1) in (0,infinity) so that the ratio is defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Equivalently" in the source; the frozen IsQuadrantLaw is literally this prefix form. Consumers: Lemma 3.10 (occupation), (3.13), the direct Lemma 3.12 route.

NODE: eq:3.3#markov-property
KIND: step
TITLE: Markov property of Z-hat at deterministic times
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1429-L1436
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
EDGE: def:IsQuadrantLaw | source/paper.txt#eq-3.3@L1429-L1436 | P-hat_z is the law of a time-homogeneous Markov chain
EDGE: eq:3.3-3.4.wd | source/paper.txt#eq-3.3@L1429-L1436 | the chain is well-defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: eq:2.10, def:3.1#R-dominated
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.10 | source/paper.txt#def-3.1-remark@L1504-L1506 | inf R = -infinity a.s. for the free walk (zero mean, finite variance)
EDGE: def:3.1#R-dominated | source/paper.txt#def-3.1-remark@L1506-L1510 | transfers inf R = -infinity from R to R-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: def:3.1#lower-left-empty, def:3.1#upper-right-empty, def:2.3#case-1a, def:2.9
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#lower-left-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | no lower-left missing edges
EDGE: def:3.1#upper-right-empty | source/paper.txt#def-3.1-remark@L1512-L1519 | upper-right boundary empty infinitely often
EDGE: def:2.3#case-1a | source/paper.txt#def-3.1-remark@L1514-L1517 | Definition 2.3: a missing edge cannot stay on the upper-right boundary forever (cases of the procedure)
EDGE: def:2.9 | source/paper.txt#def-3.1-remark@L1516-L1519 | infinite union of the stages
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:3.1#L-to-infinity
KIND: step
TITLE: L-hat tends to infinity almost surely
STATEMENT_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1527
PROOF_SOURCE: source/paper.txt#def-3.1-remark@L1524-L1527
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor: boundaries read off the eventual boundary lists (S3-P5).

NODE: def:3.2#separating
KIND: claim
TITLE: Equivalent description: v is the source or removing v disconnects M-hat
STATEMENT_SOURCE: source/paper.txt#def-3.2@L1554-L1557
PROOF_SOURCE: source/paper.txt#def-3.2@L1554-L1557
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
DEPS: def:CutVertex, lem:3.8#bwd-disconnect, lem:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:CutVertex | source/paper.txt#def-3.2@L1554-L1557 | the definition being characterized
EDGE: lem:3.8#bwd-disconnect | source/paper.txt#def-3.2@L1554-L1557 | proved only for v = lambda-hat_n^- inside Lemma 3.8 (one direction)
EDGE: lem:3.8 | source/paper.txt#def-3.2@L1554-L1557 | every cut vertex v other than the source is some lambda_n^- with property 1 of Lemma 3.8, hence A_n and B_n, which is the hypothesis of lem:3.8#bwd-disconnect
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: lem:3.8#fwd-step, def:3.1#right-boundary-infinite, def:2.3#case-1b, lem:2.7, def:quadA, def:CutVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.8#fwd-step | source/paper.txt#lem-3.8-proof@L1692-L1693 | step is (1,-1)
EDGE: def:3.1#right-boundary-infinite | source/paper.txt#lem-3.8-proof@L1692-L1694 | lambda_n lies on the right boundary of M-hat, the union of the M-hat_{0,n}
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1694-L1700 | checking the cases of Definition 2.3 forces Case (1)(b)
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1700-L1706 | Lemma 2.7(1) converts the boundary count to A_n
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1700-L1706 | A_n of (3.5)
EDGE: def:CutVertex | source/paper.txt#lem-3.8-proof@L1693-L1694 | property 1 (cut vertex) gives that lambda_n^- lies on the right boundary of M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: def:3.1#boundaries, def:2.3#case-1b, lem:2.7, def:quadB, def:3.1#left-boundary-infinite, def:CutVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1#boundaries | source/paper.txt#lem-3.8-proof@L1706-L1709 | lambda_n^- lies on the left boundary
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1708-L1711 | Definition 2.3 and 2.9
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1710-L1712 | Lemma 2.7(1)
EDGE: def:quadB | source/paper.txt#lem-3.8-proof@L1710-L1712 | B_n of (3.5)
EDGE: def:3.1#left-boundary-infinite | source/paper.txt#lem-3.8-proof@L1706-L1709 | the left boundary consists of the edges that stay on the upper-left boundary
EDGE: def:CutVertex | source/paper.txt#lem-3.8-proof@L1707-L1710 | property 1 (cut vertex) gives that lambda_n^- lies on the left boundary of M-hat
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: lem:2.7, def:2.3#case-1b, def:quadA, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.7 | source/paper.txt#lem-3.8-proof@L1714-L1727 | Lemma 2.7(1) and (4)
EDGE: def:2.3#case-1b | source/paper.txt#lem-3.8-proof@L1717-L1722 | checking the cases of Definition 2.3
EDGE: def:quadA | source/paper.txt#lem-3.8-proof@L1714-L1716 | A_n
EDGE: def:Step | source/paper.txt#lem-3.8-proof@L1717-L1720 | A_n forces the step (1,-1) (only step with second coordinate -1), so that Case (1) of Definition 2.3 applies
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P5 (the source concludes "so lambda-hat_n^- is a cut vertex" from "removing lambda-hat_n^- disconnects M-hat" via the unproved equivalence of Definition 3.2; modelled here through the boundary-membership claims). Limit interchange j -> infinity (increasing union).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Steps use only that A_j are strict running minima and that B_j for j < n follows from L(i) >= L(j) on [j,n] and B_n (S3 step table); no triangulation-specific fact.

NODE: bg25:lem4.9#regeneration
KIND: step
TITLE: Conditional law of the future given Z-hat|[0,n] and B_n is P-hat_(0,0) (shifted)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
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
EDGE: eq:3.3#markov-property | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1979-L1982 | Markov property at the deterministic time n
EDGE: lem:3.10 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | P-hat_x[Z restricted to [0,m] = p, L-hat >= x forever] = nu(p) U(l_m - x)/U(x) needs (3.8) for general s = l_m - x, not only s = 0
EDGE: eq:3.9 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | P-hat_x[L-hat >= x forever] = 1/U(x)
EDGE: bg25:lem4.9#char | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1978 | conditioning on {T_m = n} equals conditioning on B_n
EDGE: def:IsQuadrantLaw | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1982-L1985 | shifted walk under B_n is again of the form (3.3)-(3.4) from (0,0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P9 (the paper says "[BG25, Lemma 4.9] remains unchanged"; in BG25 the last step is "from (4.1) by inspection" with U(x) = x+1; in general it needs Lemma 3.10 with general s and (3.9)). Adopted route per AUTO-10.

NODE: bg25:lem4.9
KIND: lemma
TITLE: Renewal structure of cut-vertex times (BG25 Lemma 4.9), generalized unchanged
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1958
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1985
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
EDGE: bg25:lem4.9#regeneration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985 | law of the future
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.3#expectation-infinite
KIND: step
TITLE: E[#S] = sum_n P[A_n cap B_n] = infinity by Lemma 3.12
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2166
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2166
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
EDGE: lem:3.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | replaces BG25 Lemma 4.12
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | A_n
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.3-proof@L2161-L2164 | B_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: eq:3.7
ROUTES: -
ROUTE_FOR: lem:3.9
EDGE: eq:3.7 | source/paper.txt#lem-3.9-proof@L1787-L1790 | conclusion of the proof
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper route.

NODE: lem:3.9#route-ladder-law
KIND: route
TITLE: Lemma 3.9 via the exact ladder law and Wald (adopted re-route, ERRATA AUTO-10)
STATEMENT_SOURCE: source/paper.txt#lem-3.9@L1768-L1770
PROOF_SOURCE: review/plans/fluctuation-design.md#lemmas-F3-F5@L61-L90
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
DEPS: ext:wald, eq:1.9, def:ladderH, def:Weights.U, eq:3.2#U-basic, def:Weights.nu, eq:3.1#Tk-finite, ext:strong-markov-walk, ext:rw-oscillation
ROUTES: -
ROUTE_FOR: lem:3.9
EDGE: ext:wald | review/plans/fluctuation-design.md#lemma-F5-d-e@L82-L90 | Wald for the stopping index eta_x gives mu U(x) = E H_{eta_x}
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | mean zero and variance of nu
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | ladder heights
EDGE: def:Weights.U | review/plans/fluctuation-design.md#lemma-F5@L75-L76 | renewal function
EDGE: eq:3.2#U-basic | review/plans/fluctuation-design.md#lemma-F5-a@L76-L77 | upper bound U(x) <= floor(x)+1 only; the lower bound U(x) >= (x+1)/E[H_1] is derived from the exact ladder law and Wald
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | nu_1 = nu(1,-1) and the L-marginal
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | ladder epochs a.s. finite
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F3@L61-L63 | H_k - H_{k-1} are i.i.d. copies of H_1
EDGE: ext:rw-oscillation | review/plans/fluctuation-design.md#lemma-F4@L65-L72 | first passage above every level is a.s. finite (design F2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not frozen. Consumer: only the BG25-Lemma-4.12 route of Lemma 3.12 (S3-P6/S3-Q3); a leaf otherwise. Spec 2 says "no consumer in the paper's own proofs" beyond c_U in (4.4).

NODE: lem:3.10
KIND: lemma
TITLE: Lemma 3.10 ([CC08, Lemma 4.1]): P-hat_(x,y)[L-hat >= x - s forever] = U(s)/U(x)
STATEMENT_SOURCE: source/paper.txt#lem-3.10@L1793-L1801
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
EDGE: ext:cc08-lemma4.1 | source/paper.txt#lem-3.10@L1793-L1801 | cited statement
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.10@L1793-L1801 | the law P-hat_(x,y)
EDGE: def:Weights.U | source/paper.txt#lem-3.10@L1793-L1801 | U
EDGE: eq:3.2#U-basic | source/paper.txt#lem-3.10@L1793-L1801 | U(x) > 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor.

NODE: def:conditionedLimitPath
KIND: definition
TITLE: Limit path (A, rho A + sqrt(1 - rho^2) B) of Lemma 3.11
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1821-L1826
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
EDGE: ext:bessel3 | source/paper.txt#lem-3.11@L1823-L1826 | the Bessel process A
EDGE: eq:1.9#rho | source/paper.txt#lem-3.11@L1823-L1826 | rho in (-1,0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3356-L3360 | abs(rho) < 1 (rho in (-1,0), (1.3)) is needed to divide by sqrt(1 - rho^2) (S3-P7)
EDGE: eq:1.9 | source/paper.txt#app-B@L3356-L3360 | sigma_L, sigma_R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo-free after PDF check p.52. S3-P7: needs (1.3) via |rho| < 1.

NODE: lem:3.11#T-normalized
KIND: step
TITLE: T(Z) has i.i.d. steps of zero mean and identity covariance
STATEMENT_SOURCE: source/paper.txt#app-B@L3363-L3364
PROOF_SOURCE: source/paper.txt#app-B@L3363-L3364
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
EDGE: eq:B.1 | source/paper.txt#app-B@L3363-L3364 | definition of T
EDGE: eq:1.9 | source/paper.txt#app-B@L3363-L3364 | zero mean, finite variances
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3363-L3364 | correlation rho used to decorrelate
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
DEPS: lem:3.11#tau-eta, ext:fel71-wiener-hopf, ext:wald, eq:B.8, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#tau-eta | source/paper.txt#app-B@L3447-L3450 | tau-bar^x = T_{eta_x}
EDGE: ext:fel71-wiener-hopf | source/paper.txt#app-B@L3450-L3453 | E_0[H_1] < infinity, [Fel71, XVIII.5]
EDGE: ext:wald | source/paper.txt#app-B@L3453-L3457 | Wald's identity at eta_x (a stopping time of the ladder sequence with E[eta_x] = U(x) finite)
EDGE: eq:B.8 | source/paper.txt#app-B@L3453-L3457 | E_0[eta_x] = U(x) < infinity
EDGE: eq:1.9 | source/paper.txt#app-B@L3451-L3453 | L has i.i.d. steps of zero mean and finite variance by (1.9): the premise of the Wiener-Hopf finiteness of E_0[H_1] and of Wald
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
SOURCE_CONCLUSION: U(x) = -C E_0[L(tau-bar^x)] for every x in Z>=0, with C = C(Omega) = 1/E_0[H_1] > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:B.8, eq:B.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:B.8 | source/paper.txt#app-B@L3445-L3447 | U(x) = E_0[eta_x]
EDGE: eq:B.9 | source/paper.txt#app-B@L3453-L3457 | -E_0[L(tau-bar^x)] = E_0[eta_x] E_0[H_1]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Continuous mapping theorem for the linear map T' (uniform topology on compacts).

NODE: lem:3.11
KIND: theorem
TITLE: Invariance principle for the conditioned walk Z-hat (Lemma 3.11)
STATEMENT_SOURCE: source/paper.txt#lem-3.11@L1812-L1826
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
EDGE: def:conditionedLimitPath | source/paper.txt#lem-3.11@L1821-L1826 | the limit
EDGE: def:IsQuadrantLaw | source/paper.txt#lem-3.11@L1812-L1814 | P-hat_(0,0)
EDGE: lem:3.11#apply-T-prime | source/paper.txt#app-B@L3470-L3475 | final conversion
EDGE: eq:1.9#rho | source/paper.txt#app-B@L3353-L3360 | abs(rho) < 1 (rho in (-1,0)) is used to define T and T-prime (S3-P7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
EDGE: eq:1.9#rho | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.12-proof@L2108-L2116 | abs(rho) < 1 so that B is not degenerate and the support of the limit is the whole half-plane region (S3-P7/P8)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper route (spec §3). S3-P8: needs |rho| < 1 and P[E_N] > 0 for each N >= 100.

NODE: lem:3.12#route-direct
KIND: route
TITLE: Lemma 3.12 by the direct route (exact h-transform identities, persistence bound, Doob, truncated 4th moment) (adopted re-route, ERRATA AUTO-10)
STATEMENT_SOURCE: source/paper.txt#lem-3.12@L1839-L1845
PROOF_SOURCE: review/plans/fluctuation-design.md#part-II-III@L94-L152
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
DEPS: def:IsQuadrantLaw, eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, def:quadA, def:quadB, def:Weights.nu, eq:1.9, ext:doob-lp-maximal, lem:3.12#persistence-bound, lem:3.12#U-subadditive, lem:3.9
ROUTES: -
ROUTE_FOR: lem:3.12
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
EDGE: lem:3.9 | review/plans/fluctuation-design.md#H2-K4@L103-L107 | U unbounded (design F5(d): U(x) >= (x+1)/mu) gives x1 with w_x(a2) >= 1/2 and conditional variance of b at least v0 for x >= x1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: m an infinite planar map with acyclic orientation; x a vertex; XDP in {LDP,SDP}
SOURCE_QUANTIFIERS: x, then p
SOURCE_CONCLUSION: p : Z>=1 -> E(m) is a directed path from x with every p|[a,b] (1 <= a <= b < infinity) a longest (LDP) or shortest (SDP) directed path between its endpoints; p is the leftmost (rightmost) one if every other XDP geodesic from x to infinity lies weakly to the right (left) of p (inside the submap right (left) of p and left (right) of the rightmost (leftmost) directed path from x)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/IsQMostGeodesic.lean
FROZEN_DECL: BipolarBusemann.IsQMostGeodesic
FROZEN_ANCHOR_ID: def.IsQMostGeodesic.v2
FROZEN_ABI_SHA256: 1b259cb4c9f7ac8bde344a36fa3c688eb43196ddc95e461bbc8555cf799d9c48
DEPS: def:XDPKind.dist, def:HalfPlane, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:XDPKind.dist | source/paper.txt#def-3.5@L1586-L1593 | LDP/SDP length of path segments
EDGE: def:HalfPlane | source/paper.txt#def-3.5@L1586-L1593 | the infinite map is the quadrant map (walk-built)
EDGE: def:3.1 | source/paper.txt#def-3.5@L1586-L1593 | quadrant map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0)
SOURCE_QUANTIFIERS: almost surely; for each vertex x of M-hat
SOURCE_CONCLUSION: there is a unique leftmost XDP geodesic in M-hat from x to infinity; the same holds verbatim with rightmost
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/lemma_3_6.lean
FROZEN_DECL: BipolarBusemann.lemma_3_6
FROZEN_ANCHOR_ID: thm.lemma_3_6.v2
FROZEN_ABI_SHA256: 2cce03718e81578e87ef7bb47ad72220034514006fa10627de06dca0c3c489a2
DEPS: def:IsQMostGeodesic, prop:3.3, bg25:lem4.6#glue, lem:3.6#rightmost-case
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#lem-3.6@L1599-L1603 | geodesic notion
EDGE: prop:3.3 | source/paper.txt#lem-3.6-proof@L1856-L1857 | [BG25, Proposition 4.3] replaced by Proposition 3.3
EDGE: bg25:lem4.6#glue | source/paper.txt#lem-3.6-proof@L1856-L1858 | leftmost case, verbatim [BG25, proof of Lemma 4.6]
EDGE: lem:3.6#rightmost-case | source/paper.txt#lem-3.6-proof@L1858-L1860 | rightmost case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: quadrant map; P-hat the leftmost (rightmost) XDP geodesic from lambda-hat_0^- to infinity
SOURCE_QUANTIFIERS: side in {left,right}
SOURCE_CONCLUSION: M-hat^L (resp. M-hat^R) is the submap of M-hat of vertices, edges and faces weakly to the left (right) of P-hat, including the vertices and edges of P-hat, as a rooted infinite map (LocalMap) rooted at the tail dart of the first edge of P-hat
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Quadrant/qSideMap.lean
FROZEN_DECL: BipolarBusemann.qSideMap
FROZEN_ANCHOR_ID: def.qSideMap.v2
FROZEN_ABI_SHA256: 1ddbfb6551cb7597b66588d9e5a4149e2dfc8af7222a6b10899644fd496e9de5
DEPS: def:IsQMostGeodesic, def:LocalMap, def:HalfPlane
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsQMostGeodesic | source/paper.txt#prop-3.7@L1610-L1615 | the geodesic P-hat
EDGE: def:LocalMap | source/paper.txt#prop-3.7@L1615-L1620 | carrier: random rooted maps up to isomorphism (S3-P11)
EDGE: def:HalfPlane | source/paper.txt#prop-3.7@L1615-L1620 | submaps of the walk-built map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:eq4.8#mk-to-infinity
KIND: step
TITLE: m_k -> infinity almost surely as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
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
EDGE: prop:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | T_m < infinity for every m
EDGE: prop:3.7#tauR-finite | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | tau_k^R finite
EDGE: bg25:eq4.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | definition of m_k
EDGE: def:Step | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2604 | tau_k^R >= k, so tau_k^R -> infinity (steps of R-hat >= -1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.7#martingale-limit
KIND: step
TITLE: E[X^L X^R | F_k] -> E[X^L X^R] and E[X^L|F_k] -> E[X^L], E[X^R|F_k] -> E[X^R] a.s. as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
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
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587 | F_k decreasing, intersection trivial
EDGE: ext:backward-martingale | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587 | backward martingale convergence theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:prop4.7#P-Ek-to-1
KIND: step
TITLE: P[E_k(s)] -> 1 as k -> infinity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2606
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2606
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
EDGE: bg25:lem4.9#Tm-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2593 | step at T_m is (1,-1) (A_{T_m}) and B_{T_{m-1}} holds, so L-hat(T_m) >= L-hat(T_{m-1}) + 1 and -R-hat(T_m) >= -R-hat(T_{m-1}) + 1
EDGE: lem:3.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2593 | second statement: step (1,-1) at cut-vertex times
EDGE: bg25:eq4.8#mk-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2601-L2606 | m_k -> infinity
EDGE: def:quadA | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2587-L2590 | strict running minimum of R-hat at T_m (A_{T_m}), replaces (4.2) by (3.5)
EDGE: def:quadB | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2588-L2593 | B_{T_{m-1}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses only a = 1 iff (a,b) = (1,-1) and b = -1 implies a = 1 (S3 step table).

NODE: bg25:prop4.7#finite-s-independence
KIND: step
TITLE: M-hat^L_s and M-hat^R_s are independent for each s
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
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
EDGE: bg25:eq4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2606-L2609 | (4.14) on E_k
EDGE: bg25:prop4.7#martingale-limit | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2606-L2609 | k -> infinity limit in (4.14)
EDGE: bg25:prop4.7#P-Ek-to-1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2606 | 1_{E_k} -> 1 in probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit interchange k -> infinity in (4.14) after dividing out 1_{E_k}.

NODE: bg25:prop4.7#s-to-infinity
KIND: step
TITLE: Sending s -> infinity: M-hat^L and M-hat^R are independent
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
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
EDGE: bg25:prop4.7#finite-s-independence | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | independence at every s
EDGE: bg25:prop4.7#Ms-def | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | monotone exhaustion by finite sets
EDGE: def:qSideMap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614 | the pair (M-hat^L, M-hat^R) as random rooted maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split leftmost/rightmost.

NODE: bg25:prop4.7
KIND: application
TITLE: Proof of Prop 3.7 (leftmost): [BG25, Section 4.3] with the five changes
STATEMENT_SOURCE: source/paper.txt#prop-3.7-proof@L1864-L1892
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2614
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
EDGE: bg25:prop4.7#s-to-infinity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2614 | final conclusion
EDGE: bg25:lem4.14 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2575 | [BG25, Lemma 4.14] with change (4)
EDGE: bg25:lem4.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2570 | [BG25, Lemma 4.13] with changes (2),(3)
EDGE: bg25:lem4.15 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2590-L2598 | [BG25, Lemma 4.15] with change (5)
EDGE: prop:3.7#tauR-finite | source/paper.txt#prop-3.7-proof@L1872-L1882 | change (1): tau_k^R of (4.7) finite
EDGE: bg25:lem4.9 | source/paper.txt#prop-3.7-proof@L1872-L1873 | [BG25, Lemma 4.9] remains unchanged
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
CONTRACT_VERSION: 2
SOURCE_HYPOTHESES: quadrant map under P-hat_(0,0); P-hat the unique leftmost (rightmost) XDP geodesic from lambda-hat_0^- to infinity (Lemma 3.6)
SOURCE_QUANTIFIERS: XDP in {LDP,SDP}; left in {leftmost, rightmost}
SOURCE_CONCLUSION: M-hat^L and M-hat^R, the submaps weakly to the left and right of P-hat including P-hat, are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarBusemann/Frozen/Anchors/prop_3_7.lean
FROZEN_DECL: BipolarBusemann.prop_3_7
FROZEN_ANCHOR_ID: thm.prop_3_7.v2
FROZEN_ABI_SHA256: 1816b62462bea31bfea1d22a7175225767b298fd2820d5190fedbb3627e257c4
DEPS: def:qSideMap, prop:3.7#sides-defined, bg25:prop4.7, prop:3.7#rightmost-case
ROUTES: -
ROUTE_FOR: -
EDGE: def:qSideMap | source/paper.txt#prop-3.7@L1610-L1620 | M-hat^L, M-hat^R
EDGE: prop:3.7#sides-defined | source/paper.txt#prop-3.7@L1610-L1620 | a.s. defined (AUTO-14)
EDGE: bg25:prop4.7 | source/paper.txt#prop-3.7-proof@L1864-L1892 | leftmost case
EDGE: prop:3.7#rightmost-case | source/paper.txt#prop-3.7-proof@L1893-L1895 | rightmost case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen theorem anchor, a root. Proof "Combining (3.12)-(3.14) yields the conclusion." (L2025).

NODE: lem:3.12#persistence-bound
KIND: step
TITLE: Persistence bound P[T > n] <= C0 n^{-1/2} for the first strict descent time of L (direct route of Lemma 3.12)
STATEMENT_SOURCE: review/plans/fluctuation-design.md#lemma-F1@L40-L41
PROOF_SOURCE: review/plans/fluctuation-design.md#lemma-F1@L40-L53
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
DEPS: eq:1.9, def:ladderH, def:Weights.nu, ext:wald
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F1@L48-L52 | zero mean and finite variance of the steps of L in the stopped second-moment identity
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F1@L40-L41 | T is the first strict descent epoch T_1 of (3.1)
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F1@L43-L47 | the step law (a <= 1, nu_1 = nu(1,-1) > 0): L_i > 0 iff L_i >= 1
EDGE: ext:wald | review/plans/fluctuation-design.md#lemma-F1@L48-L52 | E L_{sigma_1 wedge n} = 0 and E L_{sigma_1 wedge n}^2 = sigma^2 E[sigma_1 wedge n] for the bounded stopping time
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-verifier/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Ingredient (F1) of the pinned design record (proof at L40-L53; used at Steps 2 and 3(i) of Part III, L131-L136); part of the adopted re-route only (not a source claim). Consumers: lem:3.12#route-direct. Changed after the global review: locators moved to the proof of Lemma F1; ext:wald added.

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
ROUTES: -
ROUTE_FOR: -
EDGE: def:Weights.U | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | U as the expected number of ladder heights at most x
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder heights H_k
EDGE: eq:3.2#U-basic | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | U(abs(a)) <= abs(a) + 1
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder epochs are a.s. finite so that eta_x is a finite stopping index
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F5-c@L78-L80 | the ladder increments after eta_x form a fresh renewal sequence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global/sonnet
REVIEWER: reviewer-verifier/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-10), not in the paper. Ingredient of (K1), (K2), (K3), (K4) of the cited design record, hence of the direct route of Lemma 3.12.


## Coverage

ITEM: inv:heading:L1370
KIND: heading
SOURCE: source/paper.txt#heading-L1370@L1370-L1370
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1380:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1380-BG25@L1380-L1380
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 4] is recorded at each proof (bg25:* nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1382:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1382-BG25@L1382-L1382
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 4] is recorded at each proof (bg25:* nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1385:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1385-BG25@L1385-L1385
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 4] is recorded at each proof (bg25:* nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1387:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1387-BG25@L1387-L1387
DISPOSITION: EXCLUDED
REASON: attribution/roadmap: the parallel to [BG25, Section 4] is recorded at each proof (bg25:* nodes); no mathematical content here
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1391
KIND: heading
SOURCE: source/paper.txt#heading-L1391@L1391-L1391
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1399:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1399-BD94@L1399-L1399
DISPOSITION: EXCLUDED
REASON: attribution of the conditioning in the sense of [BD94, Thm 1]; feeds no current root: (3.3)/(3.4) are the definition (S3-P2, Q1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1400:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1400-BD94@L1400-L1400
DISPOSITION: EXCLUDED
REASON: notation attribution ([BD94, Section 2]); feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.1
KIND: display
SOURCE: source/paper.txt#eq-3.1@L1406-L1406
DISPOSITION: NODE def:ladderH
REASON: (3.1) is the frozen definition anchor def:ladderH
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1412:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1412-BD94@L1412-L1412
DISPOSITION: EXCLUDED
REASON: notation attribution (U for V of [BD94]); feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.2
KIND: display
SOURCE: source/paper.txt#eq-3.2@L1417-L1417
DISPOSITION: NODE def:Weights.U
REASON: (3.2) is the frozen definition anchor def:Weights.U
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1422:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1422-BD94@L1422-L1422
DISPOSITION: NODE ext:bd94-conditioned
REASON: [BD94, Section 2] harmonicity of U underlies the kernel (3.3) (S3-P1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1424:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1424-BG25@L1424-L1424
DISPOSITION: EXCLUDED
REASON: remark that U(x) = [x]+1 in the triangulation case ([BG25, (4.1)]); no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.3
KIND: display
SOURCE: source/paper.txt#eq-3.3@L1434-L1434
DISPOSITION: NODE def:IsQuadrantLaw, eq:3.3#kernel-stochastic, eq:3.3-3.4.wd, eq:3.3#markov-property
REASON: (3.3) is the transition kernel of the frozen predicate; its stochasticity, the well-definedness root, and the Markov property are separate nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.4
KIND: display
SOURCE: source/paper.txt#eq-3.4@L1444-L1444
DISPOSITION: NODE eq:3.4, def:IsQuadrantLaw
REASON: (3.4) is the prefix form of IsQuadrantLaw, recorded as display eq:3.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.1
KIND: definition
SOURCE: source/paper.txt#definition-3.1@L1455-L1455
DISPOSITION: NODE def:3.1
REASON: Definition 3.1 (the quadrant map)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1464:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1464-BD94@L1464-L1464
DISPOSITION: EXCLUDED
REASON: footnote 12 attribution; feeds no current root (S3-P2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1466:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L1466-BD94@L1466-L1466
DISPOSITION: EXCLUDED
REASON: footnote 12 attribution; feeds no current root (S3-P2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1534:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1534-BG25@L1534-L1534
DISPOSITION: EXCLUDED
REASON: naming remark and unproved expectation after Def 3.1 (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.2
KIND: definition
SOURCE: source/paper.txt#definition-3.2@L1548-L1548
DISPOSITION: NODE def:CutVertex
REASON: Definition 3.2 is the frozen definition anchor def:CutVertex
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:3.3
KIND: proposition
SOURCE: source/paper.txt#proposition-3.3@L1559-L1559
DISPOSITION: NODE prop:3.3
REASON: Proposition 3.3 (frozen root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:remark:3.4
KIND: claim
SOURCE: source/paper.txt#remark-3.4@L1571-L1571
DISPOSITION: EXCLUDED
REASON: Remark 3.4 (continuum heuristics; R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1572:AG21
KIND: citation
SOURCE: source/paper.txt#cite-L1572-AG21@L1572-L1572
DISPOSITION: EXCLUDED
REASON: Remark 3.4 citation (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1578:DMS21
KIND: citation
SOURCE: source/paper.txt#cite-L1578-DMS21@L1578-L1578
DISPOSITION: EXCLUDED
REASON: Remark 3.4 citation (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.5
KIND: definition
SOURCE: source/paper.txt#definition-3.5@L1586-L1586
DISPOSITION: NODE def:IsQMostGeodesic, def:3.5#unique-if-exists
REASON: Definition 3.5 (frozen def anchor) and the "it is clear" uniqueness claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.6
KIND: lemma
SOURCE: source/paper.txt#lemma-3.6@L1599-L1599
DISPOSITION: NODE lem:3.6
REASON: Lemma 3.6 (frozen root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:3.7
KIND: proposition
SOURCE: source/paper.txt#proposition-3.7@L1610-L1610
DISPOSITION: NODE prop:3.7, def:qSideMap
REASON: Proposition 3.7 (frozen root) and the frozen definition anchor of its two sides
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1623:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1623-BG25@L1623-L1623
DISPOSITION: EXCLUDED
REASON: remark that [BG25] treats only the leftmost case; the rightmost case is recorded as separate step nodes (lem:3.6#rightmost-case, prop:3.7#rightmost-case)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1627:BBGW26
KIND: citation
SOURCE: source/paper.txt#cite-L1627-BBGW26@L1627-L1627
DISPOSITION: EXCLUDED
REASON: forward reference to future work
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1633
KIND: heading
SOURCE: source/paper.txt#heading-L1633@L1633-L1633
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1635:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1635-BG25@L1635-L1635
DISPOSITION: EXCLUDED
REASON: roadmap attribution; the proofs are modelled at their sites (bg25:prop4.3, bg25:lem4.6#*)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1637:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1637-BG25@L1637-L1637
DISPOSITION: EXCLUDED
REASON: roadmap attribution (BG25 Section 4.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.8
KIND: lemma
SOURCE: source/paper.txt#lemma-3.8@L1654-L1654
DISPOSITION: NODE lem:3.8, def:3.8#notation
REASON: Lemma 3.8 with the notation paragraph L1646-1653
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.5
KIND: display
SOURCE: source/paper.txt#eq-3.5@L1668-L1668
DISPOSITION: NODE def:quadA, def:quadB
REASON: (3.5) is the pair of frozen definition anchors A_n, B_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1681:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1681-BG25@L1681-L1681
DISPOSITION: NODE lem:3.8
REASON: Lemma 3.8 generalizes [BG25, Lemma 4.8]; recorded in the NOTE of lem:3.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1685
KIND: proof-region
SOURCE: source/paper.txt#proof-L1685@L1685-L1685
DISPOSITION: NODE lem:3.8#fwd-step, lem:3.8#fwd-An, lem:3.8#fwd-Bn, lem:3.8#bwd-case1b, lem:3.8#bwd-disconnect, lem:3.8#second
REASON: proof of Lemma 3.8 split into the six case/bridge steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1748:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1748-BG25@L1748-L1748
DISPOSITION: NODE bg25:lem4.9
REASON: [BG25, Lemma 4.9] renewal structure (verbatim)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1750:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1750-BG25@L1750-L1750
DISPOSITION: NODE lem:3.12#route-paper
REASON: [BG25, Lemma 4.12] route of Lemma 3.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1755:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1755-BG25@L1755-L1755
DISPOSITION: NODE bg25:prop4.3
REASON: [BG25, Proof of Proposition 4.3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1757:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1757-BG25@L1757-L1757
DISPOSITION: NODE bg25:lem4.9
REASON: verbatim counterpart of [BG25, Lemma 4.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1758:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1758-BG25@L1758-L1758
DISPOSITION: NODE lem:3.12#route-paper
REASON: adaptation of [BG25, Lemma 4.12] using Lemmas 4.10, 4.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1760:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1760-BG25@L1760-L1760
DISPOSITION: EXCLUDED
REASON: attribution (U not needed in [BG25])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1763:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1763-BG25@L1763-L1763
DISPOSITION: EXCLUDED
REASON: remark U(x) = [x]+1 in [BG25, (4.1)]; no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.9
KIND: lemma
SOURCE: source/paper.txt#lemma-3.9@L1768-L1768
DISPOSITION: NODE lem:3.9, lem:3.9#route-paper, lem:3.9#route-ladder-law
REASON: Lemma 3.9 with its paper route and the AUTO-10 re-route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1771
KIND: proof-region
SOURCE: source/paper.txt#proof-L1771@L1771-L1771
DISPOSITION: NODE lem:3.9#EH1-finite, eq:3.6, eq:3.7, lem:3.9#route-paper
REASON: proof of Lemma 3.9 (Wiener-Hopf, renewal theorem, limit)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1780:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L1780-Fel71@L1780-L1780
DISPOSITION: NODE ext:fel71-wiener-hopf
REASON: [Fel71, XVIII.5 Theorem 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.6
KIND: display
SOURCE: source/paper.txt#eq-3.6@L1785-L1785
DISPOSITION: NODE eq:3.6
REASON: display (3.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1787:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L1787-Fel71@L1787-L1787
DISPOSITION: NODE ext:fel71-renewal
REASON: [Fel71, XI.1] renewal theorem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.7
KIND: display
SOURCE: source/paper.txt#eq-3.7@L1789-L1789
DISPOSITION: NODE eq:3.7
REASON: display (3.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1791:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1791-BG25@L1791-L1791
DISPOSITION: NODE lem:3.10
REASON: Lemma 3.10 generalizes [BG25, Lemma 4.10]; noted in lem:3.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.10
KIND: lemma
SOURCE: source/paper.txt#lemma-3.10@L1793-L1793
DISPOSITION: NODE lem:3.10
REASON: Lemma 3.10 (cited from [CC08, Lemma 4.1])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1793:CC08
KIND: citation
SOURCE: source/paper.txt#cite-L1793-CC08@L1793-L1793
DISPOSITION: NODE ext:cc08-lemma4.1
REASON: [CC08, Lemma 4.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.8
KIND: display
SOURCE: source/paper.txt#eq-3.8@L1800-L1800
DISPOSITION: NODE lem:3.10
REASON: (3.8) is the statement of Lemma 3.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.9
KIND: display
SOURCE: source/paper.txt#eq-3.9@L1806-L1806
DISPOSITION: NODE eq:3.9
REASON: (3.9) is the s = 0 case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1809:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1809-BG25@L1809-L1809
DISPOSITION: NODE lem:3.11
REASON: Lemma 3.11 generalizes [BG25, Lemma 4.11]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.11
KIND: lemma
SOURCE: source/paper.txt#lemma-3.11@L1812-L1812
DISPOSITION: NODE lem:3.11, def:diffusiveWalk, def:conditionedLimitPath
REASON: Lemma 3.11 (frozen root) with its two frozen definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1829
KIND: proof-region
SOURCE: source/paper.txt#proof-L1829@L1829-L1829
DISPOSITION: NODE lem:3.11#cone-assumptions, lem:3.11#apply-dw20, lem:3.11
REASON: reduction of Lemma 3.11 to [DW20, Theorem 2]; details in Appendix B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1829:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L1829-DW20@L1829-L1829
DISPOSITION: NODE ext:dw20-thm2
REASON: [DW20, Theorem 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1836:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L1836-DW20@L1836-L1836
DISPOSITION: NODE lem:3.11#cone-assumptions
REASON: assumptions below (2) of [DW20]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1838:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1838-BG25@L1838-L1838
DISPOSITION: NODE lem:3.12#route-paper
REASON: Lemma 3.12 generalizes [BG25, Lemma 4.12]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.12
KIND: lemma
SOURCE: source/paper.txt#lemma-3.12@L1839-L1839
DISPOSITION: NODE lem:3.12, lem:3.12#route-paper, lem:3.12#route-direct, lem:3.12#persistence-bound, lem:3.12#U-subadditive
REASON: Lemma 3.12 with its two routes (spec §3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.10
KIND: display
SOURCE: source/paper.txt#eq-3.10@L1841-L1841
DISPOSITION: NODE lem:3.12
REASON: (3.10) is the statement of Lemma 3.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1846
KIND: proof-region
SOURCE: source/paper.txt#proof-L1846@L1846-L1846
DISPOSITION: NODE lem:3.12#route-paper, bg25:lem4.12#cond-Bn, bg25:lem4.12#EN-prob, bg25:lem4.12#EN-implies-Fn, bg25:eq4.5#lower-bound, bg25:lem4.12#dyadic-sum, bg25:eq4.3#Fn
REASON: verbatim BG25 Lemma 4.12 proof steps with the listed changes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1846:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1846-BG25@L1846-L1846
DISPOSITION: NODE lem:3.12#route-paper
REASON: [BG25, Lemma 4.12]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1847:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1847-BG25@L1847-L1847
DISPOSITION: NODE bg25:lem4.12#cond-Bn, lem:3.10
REASON: s = 0 case of [BG25, Lemma 4.10] replaced by Lemma 3.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1849:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1849-BG25@L1849-L1849
DISPOSITION: NODE bg25:lem4.12#cond-Bn
REASON: [BG25, (4.4)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1852
KIND: proof-region
SOURCE: source/paper.txt#proof-L1852@L1852-L1852
DISPOSITION: NODE prop:3.3#reduction, bg25:prop4.3, bg25:prop4.3#count-identity, bg25:prop4.3#geometric, bg25:prop4.3#expectation-infinite
REASON: proof of Prop 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1852:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1852-BG25@L1852-L1852
DISPOSITION: NODE bg25:prop4.3
REASON: [BG25, Proof of Proposition 4.3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1853:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1853-BG25@L1853-L1853
DISPOSITION: NODE lem:3.8
REASON: [BG25, Lemma 4.8] replaced by Lemma 3.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1854:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1854-BG25@L1854-L1854
DISPOSITION: NODE bg25:lem4.9
REASON: [BG25, Lemma 4.9] remains unchanged
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1856
KIND: proof-region
SOURCE: source/paper.txt#proof-L1856@L1856-L1856
DISPOSITION: NODE bg25:lem4.6#Tm-cutvertices, bg25:lem4.6#path-visits-cut, bg25:lem4.6#finite-geodesics, bg25:lem4.6#consistency, bg25:lem4.6#glue, lem:3.6#rightmost-case
REASON: proof of Lemma 3.6: BG25 Lemma 4.6 steps and the rightmost case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1856:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1856-BG25@L1856-L1856
DISPOSITION: NODE bg25:lem4.6#glue
REASON: [BG25, Lemma 4.6]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1857:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1857-BG25@L1857-L1857
DISPOSITION: NODE bg25:lem4.6#Tm-cutvertices
REASON: [BG25, Proposition 4.3] replaced by Proposition 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1861
KIND: heading
SOURCE: source/paper.txt#heading-L1861@L1861-L1861
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1864
KIND: proof-region
SOURCE: source/paper.txt#proof-L1864@L1864-L1864
DISPOSITION: NODE bg25:prop4.7, prop:3.7#rightmost-case, prop:3.7#sides-defined
REASON: proof of Prop 3.7 (leftmost via BG25 Section 4.3; rightmost; the AUTO-14 definedness conjunct)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1865:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1865-BG25@L1865-L1865
DISPOSITION: NODE bg25:prop4.7
REASON: [BG25, Section 4.3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1867:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1867-BG25@L1867-L1867
DISPOSITION: NODE def:3.1
REASON: definitions of [BG25, Section 4.1] replaced by Section 3.1 (substitution; see NOTE of bg25:prop4.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1872:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1872-BG25@L1872-L1872
DISPOSITION: NODE bg25:lem4.9
REASON: [BG25, Lemma 4.9] unchanged
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1873:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1873-BG25@L1873-L1873
DISPOSITION: NODE bg25:eq4.7
REASON: [BG25, (4.7)] tau_k^R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1884:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1884-BG25@L1884-L1884
DISPOSITION: NODE bg25:lem4.13
REASON: [BG25, Lemma 4.13]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1885:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1885-BG25@L1885-L1885
DISPOSITION: NODE bg25:lem4.13#boltzmann
REASON: [BG25, Definition 3.14] replaced by Definition 2.17 (edge to the slice-B anchor def:Weights.lawMLR is on that node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1888:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1888-BG25@L1888-L1888
DISPOSITION: NODE bg25:lem4.13#boltzmann
REASON: [BG25, Lemma 3.11] replaced by Lemma 2.18 in the proof of Lemma 4.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1889:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1889-BG25@L1889-L1889
DISPOSITION: NODE bg25:lem4.14#apply-lem2.19
REASON: [BG25, Lemma 4.14]: Lemma 3.15 replaced by Lemma 2.19
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1891:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L1891-BG25@L1891-L1891
DISPOSITION: NODE bg25:lem4.15#Zprime-determines
REASON: [BG25, Lemma 4.15]: (4.2) replaced by (3.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1896
KIND: heading
SOURCE: source/paper.txt#heading-L1896@L1896-L1896
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:figure:5
KIND: heading
SOURCE: source/paper.txt#figure-5@L1911-L1911
DISPOSITION: EXCLUDED
REASON: figure caption (illustration of the first bead; content in the text)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.13
KIND: definition
SOURCE: source/paper.txt#definition-3.13@L1915-L1915
DISPOSITION: NODE def:IsBead
REASON: Definition 3.13 is the frozen definition anchor def:IsBead
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.14
KIND: lemma
SOURCE: source/paper.txt#lemma-3.14@L1932-L1932
DISPOSITION: NODE lem:3.14
REASON: Lemma 3.14 (frozen root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.11
KIND: display
SOURCE: source/paper.txt#eq-3.11@L1937-L1937
DISPOSITION: NODE lem:3.14
REASON: (3.11) is the statement of Lemma 3.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1944
KIND: proof-region
SOURCE: source/paper.txt#proof-L1944@L1944-L1944
DISPOSITION: NODE lem:3.14#T-def, lem:3.14#D-from-T, lem:3.14#D-implies-events, lem:3.14#events-imply-D, lem:3.14#T-edge-count, lem:3.14
REASON: proof of Lemma 3.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.12
KIND: display
SOURCE: source/paper.txt#eq-3.12@L1987-L1987
DISPOSITION: NODE eq:3.12
REASON: display (3.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.13
KIND: display
SOURCE: source/paper.txt#eq-3.13@L2001-L2001
DISPOSITION: NODE eq:3.13
REASON: display (3.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.14
KIND: display
SOURCE: source/paper.txt#eq-3.14@L2023-L2023
DISPOSITION: NODE eq:3.14
REASON: display (3.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3348:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3348-DW20@L3348-L3348
DISPOSITION: NODE lem:3.11#cone-assumptions
REASON: [DW20, below (2)] assumptions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3349:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3349-DW20@L3349-L3349
DISPOSITION: NODE ext:dw20-thm2
REASON: [DW20, Theorem 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3353
KIND: proof-region
SOURCE: source/paper.txt#proof-L3353@L3353-L3353
DISPOSITION: NODE lem:3.11#cone-assumptions, lem:3.11#T-normalized, lem:3.11#p-equals-1, lem:3.11#moment-assumption, lem:3.11#start-in-Kplus, lem:3.11#law-identification, lem:3.11#start-shift, lem:3.11#apply-dw20, lem:3.11#limit-description, lem:3.11#apply-T-prime, lem:3.11#U-eq-ladder-Wald, lem:3.11#tau-eta
REASON: proof of Lemma 3.11 (Appendix B) split into its checking steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3353:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3353-DW20@L3353-L3353
DISPOSITION: NODE lem:3.11#cone-assumptions
REASON: [DW20, below (2)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.1
KIND: display
SOURCE: source/paper.txt#eq-B.1@L3356-L3356
DISPOSITION: NODE eq:B.1
REASON: display (B.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3365:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3365-DW20@L3365-L3365
DISPOSITION: NODE lem:3.11#moment-assumption
REASON: [DW20, above (2)]: the constant p and the moment assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3366:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3366-DW15@L3366-L3366
DISPOSITION: NODE ext:dw15
REASON: [DW15, (1)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3371:MP10
KIND: citation
SOURCE: source/paper.txt#cite-L3371-MP10@L3371-L3371
DISPOSITION: NODE ext:reflection-principle
REASON: [MP10, Theorem 2.35]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3372:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3372-DW20@L3372-L3372
DISPOSITION: NODE lem:3.11#moment-assumption
REASON: [DW20] moment assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3374:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3374-DW20@L3374-L3374
DISPOSITION: NODE ext:dw20-thm2
REASON: [DW20, Theorem 2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3375:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3375-DW20@L3375-L3375
DISPOSITION: NODE lem:3.11#start-in-Kplus
REASON: [DW20, Theorem 1] definition of K+
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3376:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3376-DW15@L3376-L3376
DISPOSITION: NODE lem:3.11#start-in-Kplus
REASON: [DW15, above Theorem 1] K+
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3381:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3381-DW20@L3381-L3381
DISPOSITION: NODE lem:3.11#law-identification
REASON: [DW20, Theorem 2] stated for P^(V)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3382:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3382-DW15@L3382-L3382
DISPOSITION: NODE lem:3.11#law-identification
REASON: [DW15] definition of P^(V)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3383:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3383-DW15@L3383-L3383
DISPOSITION: NODE lem:3.11#law-identification
REASON: [DW15, above Theorem 3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3387:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3387-DW15@L3387-L3387
DISPOSITION: NODE lem:3.11#law-identification
REASON: [DW15, (5)] the function V
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3396:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3396-DW15@L3396-L3396
DISPOSITION: NODE lem:3.11#law-identification
REASON: [DW15, above Theorem 3]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.2
KIND: display
SOURCE: source/paper.txt#eq-B.2@L3403-L3403
DISPOSITION: NODE eq:B.2
REASON: display (B.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.3
KIND: display
SOURCE: source/paper.txt#eq-B.3@L3408-L3408
DISPOSITION: NODE eq:B.3
REASON: display (B.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3411:DW15
KIND: citation
SOURCE: source/paper.txt#cite-L3411-DW15@L3411-L3411
DISPOSITION: NODE eq:B.4
REASON: [DW15, Section 2.4]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.4
KIND: display
SOURCE: source/paper.txt#eq-B.4@L3417-L3417
DISPOSITION: NODE eq:B.4
REASON: display (B.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.5
KIND: display
SOURCE: source/paper.txt#eq-B.5@L3421-L3421
DISPOSITION: NODE eq:B.5
REASON: display (B.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.6
KIND: display
SOURCE: source/paper.txt#eq-B.6@L3428-L3428
DISPOSITION: NODE eq:B.6
REASON: display (B.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.7
KIND: display
SOURCE: source/paper.txt#eq-B.7@L3439-L3439
DISPOSITION: NODE eq:B.7
REASON: display (B.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.8
KIND: display
SOURCE: source/paper.txt#eq-B.8@L3445-L3445
DISPOSITION: NODE eq:B.8
REASON: display (B.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3452:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L3452-Fel71@L3452-L3452
DISPOSITION: NODE ext:fel71-wiener-hopf
REASON: [Fel71, XVIII.5 Theorem 1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.9
KIND: display
SOURCE: source/paper.txt#eq-B.9@L3455-L3455
DISPOSITION: NODE eq:B.9
REASON: display (B.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3458:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3458-DW20@L3458-L3458
DISPOSITION: NODE lem:3.11#apply-dw20
REASON: [DW20, Theorem 2] applied
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3463:DW20
KIND: citation
SOURCE: source/paper.txt#cite-L3463-DW20@L3463-L3463
DISPOSITION: NODE lem:3.11#limit-description
REASON: [DW20, (3)] law of the limit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3468:RY99
KIND: citation
SOURCE: source/paper.txt#cite-L3468-RY99@L3468-L3468
DISPOSITION: NODE ext:bessel3
REASON: [RY99, p. 252]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:B.10
KIND: display
SOURCE: source/paper.txt#eq-B.10@L3472-L3472
DISPOSITION: NODE eq:B.10
REASON: display (B.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1393:Tk-finite
KIND: claim
SOURCE: source/paper.txt#L1393-Tk-finite@L1410-L1414
DISPOSITION: NODE eq:3.1#Tk-finite
REASON: a.s. finiteness of the ladder epochs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1416:U-basic
KIND: claim
SOURCE: source/paper.txt#L1416-U-basic@L1423-L1423
DISPOSITION: NODE eq:3.2#U-basic
REASON: "In particular U(0)=1" plus the silent bounds
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1423:kernel-law
KIND: claim
SOURCE: source/paper.txt#L1423-kernel-law@L1429-L1436
DISPOSITION: NODE eq:3.3#kernel-stochastic, eq:3.3#existence, eq:3.3#uniqueness, eq:3.3-3.4.wd
REASON: P-hat_z is "the law of the Markov chain" with kernel (3.3): stochasticity, construction, uniqueness (SOURCE_GAPs)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1448:R-law-differs
KIND: claim
SOURCE: source/paper.txt#L1448-R-law-differs@L1448-L1451
DISPOSITION: EXCLUDED
REASON: remark that the law of R-hat differs from that of R; informational
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1453:no-missing-claim
KIND: claim
SOURCE: source/paper.txt#L1453-no-missing-claim@L1453-L1454
DISPOSITION: NODE def:3.1#no-missing-edges-source-sink
REASON: "almost surely has no missing edges"
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1472:structure-claims
KIND: claim
SOURCE: source/paper.txt#L1472-structure-claims@L1472-L1478
DISPOSITION: NODE def:3.1#no-missing-edges-source-sink, def:3.1#boundaries
REASON: a.s. no missing edges, unique source, no sink; definition of the left/right boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1485:lambda0-right
KIND: claim
SOURCE: source/paper.txt#L1485-lambda0-right@L1485-L1491
DISPOSITION: NODE def:3.1#lambda0-right-boundary
REASON: lambda-hat_0 is the first edge of the right boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1493:remark-lower-left
KIND: claim
SOURCE: source/paper.txt#L1493-remark-lower-left@L1498-L1503
DISPOSITION: NODE def:3.1#lower-left-empty
REASON: construction remark: lower-left boundary empty
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1504:remark-R-domination
KIND: claim
SOURCE: source/paper.txt#L1504-remark-R-domination@L1504-L1509
DISPOSITION: NODE def:3.1#R-dominated, def:3.1#inf-R-minus-infty
REASON: construction remark: domination and inf R-hat = -infinity (S3-P3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1510:remark-upper-right
KIND: claim
SOURCE: source/paper.txt#L1510-remark-upper-right@L1510-L1519
DISPOSITION: NODE def:3.1#upper-right-empty, def:3.1#no-missing-edges-source-sink
REASON: construction remark: upper-right boundary empty infinitely often; no missing edges, unique source, no sink
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1520:remark-right-boundary
KIND: claim
SOURCE: source/paper.txt#L1520-remark-right-boundary@L1520-L1523
DISPOSITION: NODE def:3.1#right-boundary-infinite
REASON: construction remark: right boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1524:remark-left-boundary
KIND: claim
SOURCE: source/paper.txt#L1524-remark-left-boundary@L1524-L1531
DISPOSITION: NODE def:3.1#L-to-infinity, def:3.1#left-boundary-infinite
REASON: construction remark: L-hat -> infinity and left boundary (S3-T2, S3-P3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1537:expectation
KIND: claim
SOURCE: source/paper.txt#L1537-expectation@L1534-L1539
DISPOSITION: EXCLUDED
REASON: unproved expectation about local limits (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1553:cut-equivalent
KIND: claim
SOURCE: source/paper.txt#L1553-cut-equivalent@L1554-L1557
DISPOSITION: NODE def:3.2#separating
REASON: "Equivalently ... removing v disconnects M-hat" (S3-P5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1564:role-3.3
KIND: claim
SOURCE: source/paper.txt#L1564-role-3.3@L1564-L1570
DISPOSITION: EXCLUDED
REASON: motivational paragraph on the role of Prop 3.3 in Theorem 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1583:easy-consequence
KIND: claim
SOURCE: source/paper.txt#L1583-easy-consequence@L1583-L1584
DISPOSITION: NODE lem:3.6
REASON: infinite XDP geodesics exist: this is Lemma 3.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1595:def35-clear
KIND: claim
SOURCE: source/paper.txt#L1595-def35-clear@L1595-L1598
DISPOSITION: NODE def:3.5#unique-if-exists
REASON: "it is clear" uniqueness and existence of extreme directed paths
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1630:roadmap
KIND: claim
SOURCE: source/paper.txt#L1630-roadmap@L1630-L1632
DISPOSITION: EXCLUDED
REASON: roadmap sentence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1740:reduction
KIND: claim
SOURCE: source/paper.txt#L1740-reduction@L1742-L1756
DISPOSITION: NODE prop:3.3#reduction, bg25:lem4.9, lem:3.12, bg25:prop4.3
REASON: proof plan of Prop 3.3: reduction to A_n cap B_n, renewal (Lemma 4.9), divergence (Lemma 3.12), conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1757:adapt-roadmap
KIND: claim
SOURCE: source/paper.txt#L1757-adapt-roadmap@L1757-L1759
DISPOSITION: EXCLUDED
REASON: roadmap sentence (adapting [BG25, Lemma 4.12])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1760:U-intro
KIND: claim
SOURCE: source/paper.txt#L1760-U-intro@L1760-L1767
DISPOSITION: EXCLUDED
REASON: introductory paragraph for Lemma 3.9 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1791:lem310-intro
KIND: claim
SOURCE: source/paper.txt#L1791-lem310-intro@L1791-L1792
DISPOSITION: EXCLUDED
REASON: introductory sentence for Lemma 3.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1872:change-1
KIND: claim
SOURCE: source/paper.txt#L1872-change-1@L1872-L1883
DISPOSITION: NODE prop:3.7#tauR-finite, bg25:eq4.7
REASON: change (1): tau_k^R well-defined and finite (S3-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1876:change-1-edge
KIND: claim
SOURCE: source/paper.txt#L1876-change-1-edge@L1881-L1883
DISPOSITION: EXCLUDED
REASON: "although not needed in the proof": lambda-hat_{tau_k^R} is the (k+1)-th right-boundary edge; feeds no current root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1884:change-2
KIND: claim
SOURCE: source/paper.txt#L1884-change-2@L1884-L1887
DISPOSITION: NODE bg25:lem4.13, bg25:lem4.13#boltzmann
REASON: change (2): Boltzmann triangulation replaced by Definition 2.17
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1888:change-3
KIND: claim
SOURCE: source/paper.txt#L1888-change-3@L1888-L1888
DISPOSITION: NODE bg25:lem4.13#boltzmann
REASON: change (3): [BG25, Lemma 3.11] replaced by Lemma 2.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1889:change-4
KIND: claim
SOURCE: source/paper.txt#L1889-change-4@L1889-L1890
DISPOSITION: NODE bg25:lem4.14#apply-lem2.19
REASON: change (4): [BG25, Lemma 3.15] replaced by the leftmost case of Lemma 2.19
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1891:change-5
KIND: claim
SOURCE: source/paper.txt#L1891-change-5@L1891-L1892
DISPOSITION: NODE bg25:lem4.15, bg25:lem4.15#Zprime-determines, bg25:prop4.7#P-Ek-to-1
REASON: change (5): [BG25, (4.2)] replaced by (3.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1893:rightmost
KIND: claim
SOURCE: source/paper.txt#L1893-rightmost@L1893-L1895
DISPOSITION: NODE prop:3.7#rightmost-case
REASON: rightmost case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1896:sec34-intro
KIND: claim
SOURCE: source/paper.txt#L1896-sec34-intro@L1896-L1901
DISPOSITION: EXCLUDED
REASON: introduction of Section 3.4 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1918:bead-example
KIND: claim
SOURCE: source/paper.txt#L1918-bead-example@L1918-L1919
DISPOSITION: EXCLUDED
REASON: example (single edge is a bead); not used by any proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1923:first-bead
KIND: claim
SOURCE: source/paper.txt#L1923-first-bead@L1923-L1931
DISPOSITION: NODE def:firstBead, def:3.13#first-bead-is-bead
REASON: definition of the first bead D and the claim that it is a bead
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1949:T-def
KIND: claim
SOURCE: source/paper.txt#L1949-T-def@L1949-L1957
DISPOSITION: NODE lem:3.14#T-def, lem:3.14#D-from-T
REASON: T and identification of D with the KMSW image of Z-hat|[0,T-1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1958:implies-events
KIND: claim
SOURCE: source/paper.txt#L1958-implies-events@L1958-L1972
DISPOSITION: NODE lem:3.14#D-implies-events
REASON: {D = d} implies events 1-3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1973:converse
KIND: claim
SOURCE: source/paper.txt#L1973-converse@L1973-L1979
DISPOSITION: NODE lem:3.14#events-imply-D
REASON: converse implication
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1980:T-edges
KIND: claim
SOURCE: source/paper.txt#L1980-T-edges@L1980-L1983
DISPOSITION: NODE lem:3.14#T-edge-count
REASON: T = #E(d) given E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2007:face-step
KIND: claim
SOURCE: source/paper.txt#L2007-face-step@L2007-L2025
DISPOSITION: NODE eq:3.14
REASON: steps-faces dictionary count
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3347:appB-intro
KIND: claim
SOURCE: source/paper.txt#L3347-appB-intro@L3347-L3351
DISPOSITION: EXCLUDED
REASON: introduction of Appendix B (statement of strategy; content in the proof nodes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3361:T-normalized
KIND: claim
SOURCE: source/paper.txt#L3361-T-normalized@L3361-L3362
DISPOSITION: NODE lem:3.11#T-normalized
REASON: T(Z) has identity covariance
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3365:p-equals-1
KIND: claim
SOURCE: source/paper.txt#L3365-p-equals-1@L3365-L3372
DISPOSITION: NODE lem:3.11#p-equals-1
REASON: cone exponent p = 1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3374:Kplus
KIND: claim
SOURCE: source/paper.txt#L3374-Kplus@L3374-L3380
DISPOSITION: NODE lem:3.11#start-in-Kplus
REASON: starting point in K+
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3378:law-identification
KIND: claim
SOURCE: source/paper.txt#L3378-law-identification@L3378-L3402
DISPOSITION: NODE lem:3.11#law-identification, eq:B.2
REASON: identification of the law with P^(V) via (B.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3430:U-eq
KIND: claim
SOURCE: source/paper.txt#L3430-U-eq@L3430-L3438
DISPOSITION: NODE lem:3.11#U-eq-ladder-Wald
REASON: "it suffices to prove U(x) = -C E_0[L(tau-bar^x)]"
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3447:tau-eta
KIND: claim
SOURCE: source/paper.txt#L3447-tau-eta@L3447-L3450
DISPOSITION: NODE lem:3.11#tau-eta
REASON: tau-bar^x = T_{eta_x}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3456:limit
KIND: claim
SOURCE: source/paper.txt#L3456-limit@L3456-L3468
DISPOSITION: NODE lem:3.11#apply-dw20, lem:3.11#start-shift, lem:3.11#limit-description
REASON: conclusion of [DW20, Theorem 2] and the 1d reduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3470:T-prime
KIND: claim
SOURCE: source/paper.txt#L3470-T-prime@L3470-L3475
DISPOSITION: NODE lem:3.11#apply-T-prime
REASON: application of the linear map T-prime
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: cov:ext:wald
KIND: citation
SOURCE: source/paper.txt#lem-3.9-proof@L3450-L3457
DISPOSITION: NODE ext:wald
REASON: standard result invoked in the proof (first use-site); external leaf ext:wald
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:ext:strong-markov-walk
KIND: citation
SOURCE: source/paper.txt#eq-3.1@L1410-L1412
DISPOSITION: NODE ext:strong-markov-walk
REASON: standard result invoked in the proof (first use-site); external leaf ext:strong-markov-walk
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:ext:hewitt-savage
KIND: citation
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504
DISPOSITION: NODE ext:hewitt-savage
REASON: standard result invoked in the proof (first use-site); external leaf ext:hewitt-savage
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:ext:backward-martingale
KIND: citation
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
DISPOSITION: NODE ext:backward-martingale
REASON: standard result invoked in the proof (first use-site); external leaf ext:backward-martingale
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.9#Tm-def
KIND: definition
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9@L1946-L1953
DISPOSITION: NODE bg25:lem4.9#Tm-def
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.9#char
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1960-L1975
DISPOSITION: NODE bg25:lem4.9#char
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.9#regeneration
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem4.9-proof@L1974-L1985
DISPOSITION: NODE bg25:lem4.9#regeneration
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.8
KIND: definition
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2217-L2236
DISPOSITION: NODE bg25:eq4.8
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.8#mk-to-infinity
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2598-L2606
DISPOSITION: NODE bg25:eq4.8#mk-to-infinity
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.13#El-r
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2307-L2330
DISPOSITION: NODE bg25:lem4.13#El-r
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.13#markov-past-future
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2325-L2336
DISPOSITION: NODE bg25:lem4.13#markov-past-future
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.13#walk-law
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2330-L2345
DISPOSITION: NODE bg25:lem4.13#walk-law
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.9
KIND: definition
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2357-L2371
DISPOSITION: NODE bg25:eq4.9
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.14#geodesic-in-submap
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2381-L2400
DISPOSITION: NODE bg25:lem4.14#geodesic-in-submap
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.14
KIND: lemma
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2372-L2380
DISPOSITION: NODE bg25:lem4.14
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.10
KIND: display
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2446
DISPOSITION: NODE bg25:eq4.10
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.15#monotone
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2436-L2452
DISPOSITION: NODE bg25:lem4.15#monotone
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.11
KIND: display
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2455-L2468
DISPOSITION: NODE bg25:eq4.11
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.12
KIND: display
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2468-L2480
DISPOSITION: NODE bg25:eq4.12
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.15#tail-invariance
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2480-L2500
DISPOSITION: NODE bg25:lem4.15#tail-invariance
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:lem4.15#hewitt-savage
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#sec4.3@L2496-L2504
DISPOSITION: NODE bg25:lem4.15#hewitt-savage
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:prop4.7#Ms-def
KIND: definition
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2534-L2544
DISPOSITION: NODE bg25:prop4.7#Ms-def
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.13#Ek
KIND: definition
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2548-L2554
DISPOSITION: NODE bg25:eq4.13#Ek
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:prop4.7#on-Ek-determined
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2554-L2568
DISPOSITION: NODE bg25:prop4.7#on-Ek-determined
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:eq4.14
KIND: display
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2568-L2590
DISPOSITION: NODE bg25:eq4.14
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:prop4.7#martingale-limit
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2585-L2587
DISPOSITION: NODE bg25:prop4.7#martingale-limit
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:prop4.7#finite-s-independence
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2604-L2609
DISPOSITION: NODE bg25:prop4.7#finite-s-independence
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

ITEM: cov:bg25:prop4.7#s-to-infinity
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#prop4.7-proof@L2609-L2614
DISPOSITION: NODE bg25:prop4.7#s-to-infinity
REASON: [BG25 v2] passage of a 'verbatim as [BG25]' proof; secondary-source item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/merge
REVIEWER: reviewer-C/sonnet

## Report

**Source ranges read.** paper.txt L1369-L2030 (Section 3) and L3346-L3479 (Appendix B, plus the end of App. A for context); PDF busemann.pdf pp. 25 and 33 (formulas (3.1)-(3.4), (3.12)-(3.14)); BG25 v2 `bg25-v2.txt` L1813-L2622 (Defs 4.1-4.2, Prop 4.3, Lemma 4.6, Prop 4.7 statements, Lemmas 4.8-4.12 with proofs, proofs of Prop 4.3 and Lemma 4.6, Section 4.3: (4.7)-(4.14), Lemmas 4.13-4.15, proof of Prop 4.7); ERRATA.md; graph/EXTRACTION_SPEC.md; graph/INVENTORY.md (slice C rows); graph/anchor-table.md; review/source-audit/S3.md; slice-A and slice-B packets (node IDs only); the six theorem anchor files and the twelve definition anchor docstrings owned by C (statements only).

**Nodes / edges.** 153 nodes, 446 EDGE lines (every DEPS/ROUTES entry has one). Kinds: application 4, claim 4, definition 25, display 19, external 12, lemma 8, proposition 2, route 4, step 71, theorem 4. Frozen anchors owned: 18 (6 theorem roots: eq:3.3-3.4.wd, prop:3.3, lem:3.6, prop:3.7, lem:3.11, lem:3.14; 12 definition anchors: def:ladderH, def:Weights.U, def:IsQuadrantLaw, def:quadA, def:quadB, def:CutVertex, def:IsQMostGeodesic, def:qSideMap, def:IsBead, def:firstBead, def:conditionedLimitPath, def:diffusiveWalk); identity fields copied programmatically from graph/anchor-table.md.

**Coverage.** 170 ITEM records (124 mechanical inventory items of slice C plus 46 added `inv:Lnnn:slug` items): 133 mapped to nodes, 37 EXCLUDED (attribution/roadmap citations, headings, Figure 5, Remark 3.4 and the pre-marked naming remark, the "not needed" right-boundary-edge sentence of change (1), the bead example, footnote 12 / BD94 limit-conditioning (feeds no root: (3.3)/(3.4) are the definition)).

**Cross-slice edges (targets not owned by C).** def:1.2.facetype, def:2.16#unique-extreme, def:2.2, def:2.3#case-1a, def:2.3#case-1b, def:2.3#case-2b, def:2.3#init, def:2.9, def:HalfPlane, def:IsBipolar, def:IsLeftmostGeodesic, def:IsRightmostGeodesic, def:KState.step, def:LocalMap, def:Mnlr, def:Step, def:Weights.lawMLR, def:Weights.lawN, def:Weights.nu, def:XDPKind.dist, def:eventR, def:runSteps, def:tauR, eq:1.9, eq:1.9#rho, eq:2.10, ext:doob-lp-maximal, ext:rw-oscillation, lem:2.18, lem:2.19.leftmost, lem:2.19.rightmost, lem:2.7, thm:2.5#dictionary, thm:2.5#injective.

**Alternate routes (KIND: route).** lem:3.12#route-paper ([BG25, Lemma 4.12] with Lemmas 3.9-3.11, steps bg25:lem4.12#*) and lem:3.12#route-direct (top-level inputs only, AUTO-10, no SOURCE_GAP); lem:3.9#route-paper (Wiener-Hopf + Blackwell) and lem:3.9#route-ladder-law (AUTO-10). The re-route of Lemma 4.9's last step (S3-P9) is recorded as SOURCE_GAP on bg25:lem4.9#regeneration (edge to lem:3.10 and eq:3.9), not as a route node. No route nodes for Lemma 3.10 (cited from [CC08]) or Prop 4.1 (not mine).

**SOURCE_GAP nodes (23).** eq:3.3#kernel-stochastic, eq:3.3#existence, eq:3.3#uniqueness, def:3.1#boundaries, def:3.1#R-dominated, def:3.1#inf-R-minus-infty, def:3.1#no-missing-edges-source-sink, def:3.1#L-to-infinity, def:3.1#left-boundary-infinite, def:3.2#separating, bg25:lem4.9#regeneration, lem:3.11#start-shift, bg25:lem4.12#EN-prob, bg25:lem4.6#path-visits-cut, bg25:lem4.6#finite-geodesics, bg25:lem4.6#glue, prop:3.7#tauR-finite, bg25:lem4.14#geodesic-in-submap, bg25:prop4.7#s-to-infinity, lem:3.14#D-from-T, lem:3.14#events-imply-D, eq:3.13, eq:3.14.

**New ext: IDs.** ext:backward-martingale (backward martingale convergence, used in bg25:prop4.7#martingale-limit). All other externals owned by C are spec-table IDs: ext:bd94-conditioned, ext:fel71-wiener-hopf, ext:fel71-renewal, ext:cc08-lemma4.1, ext:dw20-thm2, ext:dw15, ext:wald, ext:bessel3, ext:reflection-principle, ext:strong-markov-walk, ext:hewitt-savage. (ext:rw-oscillation, ext:doob-lp-maximal are referenced from slice B, not redefined.)

**Uncertainties.**
1. BG25 line ranges (`bl(...)` locators) are accurate to the paragraph, not the line: several BG25 spans (e.g. Lemma 4.13/4.14/4.15 proofs, Prop 4.7 proof) were assigned by reading the transcript; the reviewer should tighten them.
2. Lemma 3.9 has a `lem:3.9` node with two routes but its only consumer is the paper route of Lemma 3.12 (via c_U in bg25:lem4.12#cond-Bn); under route-direct it is a leaf (S3-P6, spec §1). It still feeds root prop:3.3 through lem:3.12#route-paper.
3. lem:3.10 is modelled as a lemma node citing ext:cc08-lemma4.1 (the paper cites [CC08]); BG25 Lemma 4.10's own gambler's-ruin proof is not modelled (not reused by the paper), so no in-source proof route exists for Lemma 3.10.
4. Three SOURCE_GAP tags are extractor observations not listed in S3: bg25:lem4.6#glue (leftmost property of the glued infinite geodesic), lem:3.11#start-shift (dropped shift (1/sigma_L,0) in App. B), and the S2-P9-based remark on bg25:lem4.6#finite-geodesics (Def 2.16 applied to a non-source vertex x); bg25:lem4.14#geodesic-in-submap follows the S3 step-table row. The orchestrator may downgrade these.
5. eq:3.3-3.4.wd (frozen root) is not a result of the paper: its proof nodes (eq:3.3#existence, eq:3.3#uniqueness, eq:3.3#kernel-stochastic) are all SOURCE_GAP (S3-P1, S3-P2, S3-Q1), with ext:bd94-conditioned as the only external input.
6. def:3.1#no-missing-edges-source-sink and def:3.1#inf-R-minus-infty carry the S3-P3 domination gap; lem:3.6 reaches them through bg25:lem4.6#path-visits-cut (S3-Q2). The construction-remark claims are modelled as separate step nodes (spec §9).
7. The M-hat(T_{m_k}) -> BG25 Lemma 4.13 edges to lem:2.18 assume that the walk segment up to tau_r^R hitting level -r corresponds to the event E(r) of Lemma 2.18 after conditioning on the left length (def:2.17#finite-mass in slice B); not independently checked.
8. In Prop 3.7 both lem:2.19.leftmost and lem:2.19.rightmost are conjunctive deps of bg25:lem4.14#apply-lem2.19, since the frozen anchor quantifies over `left : Bool`.
9. Frozen anchors: def:3.1 (quadrant map) has no frozen definition anchor; it is an ordinary node depending on def:HalfPlane (walk-built carrier, AUTO-3).

**Confirmations.** No Lean evidence was sought: only the frozen anchor files owned by slice C were read, and only their statements/docstrings; no Internal/ or Infrastructure/ files, no review/plans, no proof bodies, no STATUS.md. No anchor ABI was edited or inferred (FROZEN_* fields are copied by script from graph/anchor-table.md; non-anchors carry `-`). The only file written is graph/packets/slice-C.md; working scripts lived in the session scratchpad. Nothing was committed and no subagents were spawned.
