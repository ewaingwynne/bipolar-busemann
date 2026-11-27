# Verifier review of the records changed after the global review

REVIEWER: reviewer-verifier/sonnet
SCOPE: the 12 records of graph/GLOBAL_REVIEW_NOTES.md "After the global review" (2 new nodes, 10 changed records), plus the AUTO-18 consequences: removal of the node `ext:ghs20-prop3.16` (its two EXCLUDED coverage items, the stale references it leaves), and the coverage item `cov:ext:doob-lp-maximal` that belongs to the changed external. 18 verdict lines in all.
SPANS RE-READ: paper.txt L445-L482, L925-L942, L1608-L1628, L2636-L2652, L2684-L2694, L3221-L3262, L3305-L3345; the DEPGRAPH.md records named above and the records they depend on (eq:3.2#U-basic, eq:3.4, eq:3.9, lem:3.10, lem:3.9, def:IsQuadrantLaw, eq:3.1#Tk-finite, def:Weights.U, lem:A.1#truncation-drift, #no-excursion, #loop-padding, #connector-path, #sublattice-period, #bundles, #cheap-parts, #A5-assembly, #A5-route-paper, prop:2.11#shift-rooting, #walk-local-limit, #locality, prop:3.7, prop:4.1); DEPGRAPH_COVERAGE.md items for ghs20, doob; ERRATA AUTO-10, 11, 16, 17, 18; graph/reviews/global.review.md; review/plans/fluctuation-design.md L25-L165 (the locators of the route and re-route-only steps cite L40-L165; I read the whole block, which includes the standing facts and Parts I-IV); review/plans/local-limit-design.md L20-L72 (the route cites L51-L71; I also read L34-L47, the text of "Lemma C", because M6 at L66-L67 names it).
MECHANICAL CHECKS (Python, read-only): 558 nodes, no dangling IDs, DEPS union ROUTES equals the EDGE target multiset for every node, every EDGE has three fields, no cycle. Adding `lem:3.9` to the DEPS of `lem:3.12#route-direct` (Fix F4) creates no cycle (`lem:3.9` does not reach `lem:3.12`).

TALLY: 18 verdict lines: 11 PASS, 7 FAIL. Substantive FAILs (the DEPS do not prove the owner): lem:A.1#pigeonhole-mass (F1), lem:A.1#A5-route-truncation (F2, F3), lem:3.12#route-direct (F4). Locator FAIL: prop:4.1#bcomb-ladder-law (F5). Stale-text FAILs (no topology effect): cov:ext:doob-lp-maximal (F6), prop:2.11#maps-local-limit and prop:2.11.limit (F7, F8). 1 new node proposed (F3).

## 1. Verdicts

PASS prop:1.8.v#apply-prop-3.7
PASS lem:4.12#independence-sides
FAIL lem:A.1#pigeonhole-mass: the conclusion abs(x*) <= (K1 + C) sqrt(n) needs i' abs(m_y) <= C sqrt(n) (design M2, L59, and M3, L61); the EDGE to lem:A.1#truncation-drift names that bound, but that node's printed SOURCE_CONCLUSION is only i' abs(m_y) <= q/8, and q/8 is of order n^alpha, which is larger than sqrt(n) since alpha > 1/2; so the DEP does not supply the bound the owner uses, and the exact-length connector (T >= C0(abs(x*)+1)) cannot be sized (Fix F1)
PASS lem:A.1#truncated-transfer
FAIL lem:A.1#A5-route-truncation: M6 (L66-L67) uses the connector Lemma C (design L39-L46: a list of EXACTLY T steps of a finite alphabet A0 with sum g, for every T >= C0(norm(g)+1) with T congruent to rho(g) mod p, proved with the period p, the group G and Schur's lemma). The DEPS lem:A.1#connector-path (a path of length O(sqrt(n)), any length) and lem:A.1#loop-padding (pad with the paper's d-step loops) do not give this: T is fixed before x* is known, the connector length ell(x*) is not under control, and padding by d-loops needs T - ell to be a multiple of d, whereas the residues only match modulo p, and p divides d but need not equal it. The needed ingredient has no node (Fix F2, F3)
PASS lem:3.12#U-subadditive
FAIL lem:3.12#route-direct: (K4) (design L103-L107) defines x1 through U(x) >= (x+1)/mu (Lemma F5(d), L81, Wald) so that w_x(a2) >= 1/2 and the conditional variance of b is >= v0 for x >= x1; Step 3(i) (L136) and (K5) then use P[L-hat_j < x1]. A lower bound on U (at least U(x) -> infinity) is therefore an ingredient, and it is not among the DEPS: eq:3.2#U-basic gives only U(0) = 1, monotone, U(x) <= floor(x) + 1, and the EDGE to it says "no c_U needed", which is true for Step 1 only (Fix F4)
PASS lem:3.12#persistence-bound
FAIL prop:4.1#bcomb-ladder-law: DEPS are right and complete for Lemma F4 (ext:rw-oscillation now present), but 7 of the 8 EDGE locators cite L157-L159, the B-comb text that invokes the law, not the proof of Lemma F4 (L65-L72), which is the node's own PROOF_SOURCE; the consumer's use site of each DEP is in L61-L72 (Fix F5)
PASS ext:doob-lp-maximal
PASS lem:3.9#route-ladder-law
FAIL prop:2.11#maps-local-limit: DEPS are right and prove the owner without the template (see Section 3), but the NOTE still has the conditional sentence "If the template edge is kept instead, ext:ghs20-prop3.16 stays ...", which names a node that no longer exists (Fix F7)
PASS ext:ghs20-prop3.16 removal (AUTO-18): [GHS20, Prop 3.16] is only a template at L934 and L3312; no DEP now lacks an input (Section 3)
PASS inv:cite:L934:GHS20
PASS inv:proposition:3.16
FAIL cov:ext:doob-lp-maximal: REASON still says "Doob's L^p maximal inequality", but F10 changed the external to the weak-type form lambda P[max M_j >= lambda] <= E[M_n] (Fix F6)
FAIL prop:2.11.limit: NOTE says "The ext:ghs20-prop3.16 edge duplicates the template edge ... may be dropped", but there is no such edge or node any more (Fix F8)
PASS ERRATA AUTO-18

## 2. Fixes

### F1 lem:A.1#truncation-drift

Strengthen the printed conclusion to what M2 (L59) proves and what the consumers use. DEPS and EDGE lines unchanged.

```
SOURCE_CONCLUSION: nu(B_y)^{i'} >= 1/2 (M1), and the drift of nu_y satisfies i' abs(m_y) <= C sqrt(n) (M2: gamma(1+eta) > 1/2) and hence i' abs(m_y) <= q/8 for n >= n0 (alpha > 1/2)
```

### F2 lem:A.1#A5-route-truncation

Replace the two paper-route nodes by the exact-length connector of the design (F3). See remark R1 about the two nodes this leaves without a consumer.

delete the EDGE line(s) to `lem:A.1#connector-path` and `lem:A.1#loop-padding`

```
DEPS: lem:A.1#cheap-parts, lem:A.1#exit-only-in-3, lem:A.1#distance-to-boundary, lem:A.1#truncation-drift, lem:A.1#pigeonhole-mass, lem:A.1#no-excursion, lem:A.1#truncated-transfer, lem:A.1#exact-connector
EDGE: lem:A.1#cheap-parts | review/plans/local-limit-design.md#middle-phase@L52-L54 | phases 1, 2, 4, 5 are the paper's
EDGE: lem:A.1#exit-only-in-3 | review/plans/local-limit-design.md#middle-phase@L52-L54 | the cone constraint can only fail in phase 3
EDGE: lem:A.1#distance-to-boundary | review/plans/local-limit-design.md#middle-phase@L53-L54 | distance >= qm/4 from the boundary before phase 3
EDGE: lem:A.1#truncation-drift | review/plans/local-limit-design.md#middle-phase-M1-M2@L57-L59 | truncated law nu_y and its drift
EDGE: lem:A.1#pigeonhole-mass | review/plans/local-limit-design.md#middle-phase-M3@L60-L61 | a point x* with mass >= 1/(18 K1^2 i') under nu_y
EDGE: lem:A.1#no-excursion | review/plans/local-limit-design.md#middle-phase-M4@L62-L64 | no excursion of size q/2 under nu_y
EDGE: lem:A.1#truncated-transfer | review/plans/local-limit-design.md#middle-phase-M5@L65-L65 | free segment of i' steps from z to z + x* inside the cone, probability >= 1/(40 K1^2 n)
EDGE: lem:A.1#exact-connector | review/plans/local-limit-design.md#middle-phase-M6@L66-L67 | connector of exactly T steps of A0 from z + x* back to z, with T = i - i' fixed in advance and T congruent to rho(-x*) mod p
```

### F3 new lem:A.1#exact-connector

```
NODE: lem:A.1#exact-connector
KIND: step
TITLE: Exact-length connector (design Lemma C): for every g in G and every T >= C0(norm(g)+1) with T congruent to rho(g) mod p, g is a sum of exactly T steps of a finite alphabet A0 in supp nu
STATEMENT_SOURCE: review/plans/local-limit-design.md#lemma-C@L39-L40
PROOF_SOURCE: review/plans/local-limit-design.md#period-and-connector@L34-L47
CONTRACT_ID: B.lem-A.1-exact-connector
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G is the subgroup of Z^2 generated by Sigma = supp nu; p = gcd{T : 0 in T.Sigma} (the period); rho: G -> Z/p, rho(g) = T mod p for g in T.Sigma; 0 is interior to the convex hull of Sigma and E, A, B in Sigma (lem:A.1#bundles, asm:weights); the loop (2) of the paper has length d, so p divides d
SOURCE_QUANTIFIERS: there are a finite A0 in Sigma containing {E,A,B} and constants C0, F0 in N such that, for every g in G and every T >= C0(norm(g)_inf + 1) with T congruent to rho(g) mod p
SOURCE_CONCLUSION: g lies in T.A0, a list of exactly T steps of A0 with sum g; consequently each such list has probability at least (min over A0 of nu)^T >= exp(-C sqrt(n)) when T <= C' sqrt(n), and the partial sums stay within M0 T of the start
CONSTANT_SCOPE: A0, C0, F0, p depend only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, def:Weights.nu, lem:A.1#bundles, lem:A.1#path-A4
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | review/plans/local-limit-design.md#lemma-C@L42-L42 | 0 in the interior of conv{E,A,B} gives integers n1, n2, n3 >= 1 with n1 E + n2 A + n3 B = 0
EDGE: def:Weights.nu | review/plans/local-limit-design.md#lemma-C@L41-L41 | A0 is a finite subset of the support Sigma of nu
EDGE: lem:A.1#bundles | review/plans/local-limit-design.md#lemma-C@L39-L39 | E, A, B belong to Sigma
EDGE: lem:A.1#path-A4 | review/plans/local-limit-design.md#period-and-connector@L37-L37 | the loop (2) has length d, so the period p divides d
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-verifier/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route-only step (AUTO-11, AUTO-17), not in the paper. Proposed because lem:A.1#connector-path (some path of length O(sqrt(n))) plus lem:A.1#loop-padding (d-step loops) do not give a connector of exactly the pre-chosen length T. The design proves it with the period and the group G, a Cramer bound on coefficients, and Schur's lemma for several generators (L45-L47). Consumer: lem:A.1#A5-route-truncation only. A coverage item for it (the design record, no source line) would be needed.
```

### F4 lem:3.12#route-direct

Add one DEP and its EDGE. `lem:3.9` states U(x)/x -> c_U in (0, infinity), so U(x) -> infinity, which is all (K4) needs to pick some x1 with U(x) >= 2 U(abs(a2)) for x >= x1 (the design obtains it with the explicit bound of F5(d)). An alternative with the same effect is a DEP on eq:3.1#Tk-finite (each H_k is a.s. finite, so U(x) >= K + 1 for x large); the reviewer prefers `lem:3.9` because the design places the bound in the same Lemma F5 as Lemma 3.9.

```
DEPS: def:IsQuadrantLaw, eq:3.4, eq:3.9, lem:3.10, eq:3.2#U-basic, def:quadA, def:quadB, def:Weights.nu, eq:1.9, ext:doob-lp-maximal, lem:3.12#persistence-bound, lem:3.12#U-subadditive, lem:3.9
EDGE: lem:3.9 | review/plans/fluctuation-design.md#H2-K4@L103-L107 | U unbounded (design F5(d): U(x) >= (x+1)/mu) gives x1 with w_x(a2) >= 1/2 and conditional variance of b at least v0 for x >= x1
```

### F5 prop:4.1#bcomb-ladder-law

Only the EDGE locators change (DEPS unchanged). They now cite the proof of Lemma F4 (L65-L72), with L61-L63 (Lemma F3) for the i.i.d. ladder increments.

```
EDGE: def:Weights.nu | review/plans/fluctuation-design.md#lemma-F4@L70-L72 | P[H_1 = j] = F0 times the sum over e of p(-e-j) = F0 P[a <= -j], with the L-marginal of nu and nu_1 = nu(1,-1)
EDGE: def:Step | review/plans/fluctuation-design.md#lemma-F4@L67-L68 | L has steps <= 1, so visits to e before the first hitting time of e+1 are counted (skip-freeness)
EDGE: eq:1.9 | review/plans/fluctuation-design.md#lemma-F4@L71-L72 | zero mean gives sum_j P[a <= -j] = E[a^-] = nu_1 and E[a^2; a<0] = sigma^2 - nu_1
EDGE: def:ladderH | review/plans/fluctuation-design.md#lemma-F4@L65-L66 | the ladder height H_1 and the first descent time T
EDGE: def:Weights.lawN | review/plans/fluctuation-design.md#lemma-F4@L65-L67 | the walk L on [0,inf) started from 0, sums over t of P[L_t = e, T > t]
EDGE: eq:3.1#Tk-finite | review/plans/fluctuation-design.md#lemma-F4@L71-L71 | P[T < infinity] = 1, so the law of H_1 sums to 1
EDGE: ext:strong-markov-walk | review/plans/fluctuation-design.md#lemma-F3-F4@L61-L69 | the ladder increments are i.i.d. (F3) and the strong Markov property at sigma_e gives g(e) = F0
EDGE: ext:rw-oscillation | review/plans/fluctuation-design.md#lemma-F4@L68-L68 | by F2 the first hitting time sigma_e of the level e+1 is a.s. finite (limsup L = +infinity)
```

### F6 cov:ext:doob-lp-maximal

```
REASON: standard result (Doob's maximal inequality, weak-type form lambda P[max M_j >= lambda] <= E[M_n] for a non-negative submartingale) invoked by the adopted route of Lemma 3.12 (Step 2); external leaf (AUTO-17: no longer used in Appendix A)
```

### F7 prop:2.11#maps-local-limit

```
NOTE: Assembly step. [GHS20, Prop 3.16] is the template of the argument (uniform triangulation case), not an input; the node ext:ghs20-prop3.16 was removed (global review F12, ERRATA AUTO-18). The four steps of the paper's argument (L3318-L3345) are the DEPS.
```

### F8 prop:2.11.limit

```
NOTE: Frozen anchor. The anchor quantifies over every admissible triple (bound as hypothesis), so no edge to prop:2.11.exists.
```

## 3. Reasons for the non-trivial verdicts

prop:1.8.v#apply-prop-3.7 and lem:4.12#independence-sides: match global F1 and F2. Proposition 3.7 is stated for the quadrant map; Prop 4.1 with n = 0 (its law statement, hypotheses `IsQuadrantLaw`) says that (M-hat_{0,inf}, lambda_0) has that law, so the premise is discharged by the new DEP. The use-site locators (L2640-L2649, L2688-L2692) contain the application. The SOURCE_GAP notes still carry S4-P8. No cycle: checked mechanically.

lem:A.1#truncated-transfer: the conclusion is M5 (L65): P_nu of (S(i') = x*, no excursion) >= nu(B_y)^{i'} (1/(18 K1^2 i') - 4n exp(...)) >= 1/(40 K1^2 n). The three DEPS are exactly the three ingredients: the point x* (pigeonhole-mass), the failure bound under nu_y (no-excursion), and nu(B_y)^{i'} >= 1/2 (truncation-drift). The event "all steps in B_y, S(i') = x*, max < q/2" has probability nu(B_y)^{i'} times the nu_y-probability, and 1/2 (1/(18 K1^2 i') - o(1/n)) >= 1/(40 K1^2 n) for i' <= n. PASS.

lem:3.12#U-subadditive: subadditivity by eta_x, a stopping index of the i.i.d. ladder increments (strong Markov plus a.s. finite epochs), with U <= floor+1 and monotonicity from U-basic for the consequence abs(U(x+a) - U(x)) <= U(abs(a)). All inputs are DEPS. PASS.

lem:3.12#persistence-bound: Lemma F1 uses the first-maximum decomposition (exchangeability and independence of blocks of i.i.d. steps, below the step threshold), Wald for the bounded stopping time (ext:wald, now a DEP), skip-freeness and the step-law facts (def:Weights.nu), zero mean and finite variance (eq:1.9). The printed bound P[T > n] <= C0 n^{-1/2} for n >= 1 follows from F1. PASS.

lem:3.12#route-direct, other ingredients (all present): the law and the prefix density (def:IsQuadrantLaw, eq:3.4), P-hat[B_n given F_n] = 1/U(L-hat_n) (eq:3.9), general s (lem:3.10, used in H3/H4), subadditivity for (K1)-(K3) (U-subadditive), U <= floor+1 for Step 1 and (K1), the persistence bound for Steps 2 and 3(i), Doob (Step 2), step-law facts including a2 < 0 and b2 >= 0 (def:Weights.nu), moments (eq:1.9). The Tonelli reduction, Hoelder, Paley-Zygmund and the truncated fourth moment are elementary and below the threshold. Locators all point into the design lines where each ingredient is used. The only missing ingredient is the lower bound on U (F4).

lem:3.9#route-ladder-law: the exact law of H_1 (F4: strong Markov, F2 via ext:rw-oscillation, S1 via eq:1.9), Wald for the stopping index eta_x of the i.i.d. ladder increments (d) and (e), the truncation K, the explicit E H_1 = sigma^2/(2 nu_1) from eq:1.9. Statement U(x)/x -> c_U in (0, infinity) is what (e) proves. The new DEP ext:rw-oscillation is the one the global review F11 asked for. PASS.

ext:doob-lp-maximal: the weak-type inequality as printed is correct (Doob) and is what Step 2 uses with E L-hat_n <= 2 C_d C0 sqrt(n). The id keeps the old name; the NOTE says so. PASS (the coverage reason is F6).

AUTO-18 removal of ext:ghs20-prop3.16.
- L934: "Proposition 2.11 is a standard generalization of the similar result in [GHS20, Proposition 3.16] for the uniform case. To prove Proposition 2.11, we use ..." and then the proof outline is stated in full: attribution of generalization, not an invocation.
- L3311-L3312: "The second and the third statements then follow from a similar argument as that of [GHS20, Proposition 3.16]. Fix l, r ..." and the argument is carried out in L3312-L3345 with its own ingredients: the shifted walk and Corollary 2.6 (prop:2.11#shift-rooting), the LDP / Hoeffding replacement (prop:2.11#walk-local-limit), [GHS20, Lemma 3.13] verbatim or its direct replacement (prop:2.11#locality, with ext:ghs20-lem3.13 kept as the paper route), and the limit being a point of LocalMap (prop:2.11#locally-planar-infinite). The sentence "Combining this with the last paragraph then yields the conclusion" uses only these. Nothing of the argument is deferred to [GHS20, Prop 3.16].
- Graph state: grep finds no node, EDGE or coverage item for the removed id (only the two stale notes, F7 and F8, and the frozen spec table in graph/EXTRACTION_SPEC.md section 5, which still lists it; the spec is frozen, ERRATA AUTO-18 supersedes it, no action needed). The two items inv:cite:L934:GHS20 and inv:proposition:3.16 are EXCLUDED with a reason of an allowed kind (template-only citation), and no other node cites them. ext:ghs20-lem3.13 is unaffected. PASS.

New-node dispositions: lem:A.1#truncated-transfer and lem:3.12#U-subadditive appear in the dispositions of the coverage items naming lem:A.1#A5-route-truncation and lem:3.12#route-direct (DEPGRAPH_COVERAGE.md lines 2208 and 2838). Their IDs are in the node summary. Their TOPOLOGY_STATUS is PROPOSED with a reviewer-global extractor, as AUTO-18 says.

## 4. Remarks for the orchestrator

R1. F1-F4 change topology (one new node, F3). The nodes lem:A.1#connector-path and lem:A.1#loop-padding are consumed only by lem:A.1#A5-route-truncation (checked: no other DEPS or ROUTES name them). If F2 is applied they feed no root, so either keep them as DEPS of the new node's route (the orchestrator's call) or mark their coverage items EXCLUDED as feeding no root.
R2. The design's Lemma C was proved only on paper and numerically (design L47: Schur for several generators is not in Mathlib); this is a Lean-planning matter, not topology.
R3. I read local-limit-design.md L34-L47 beyond the lines the route cites, because M6 names Lemma C; no other part of review/plans/ was read beyond the lines listed in the scope above.
