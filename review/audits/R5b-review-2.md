# R5b review 2 (fresh reviewer 2) of the R5 candidate (`.lake/probes/r5/Candidate.lean`, v2 with F1 applied)

## Verdicts
Declarations
- ACCEPT rightPathEdgesHalf
- ACCEPT leftPathEdgesHalf
- ACCEPT BetweenFacesHalf
- ACCEPT BetweenEdgesHalf
- ACCEPT IsQMostGeodesic'
- ACCEPT qGeodFrom'
- ACCEPT qGeod'
- ACCEPT qGeodY'
- ACCEPT thetaX'
- ACCEPT sliceG' (face sets unchanged; x_k on the boundary of M_{0,inf})
- ACCEPT qSideMap' (unchanged SideEdgesHalf at the source/boundary start)
- ACCEPT sliceH' (F1 version)
- sliceH'lit: reference only, must NOT be frozen (not a candidate).
- CutFacesHalf: no longer present in the candidate (deleted), nothing to freeze.
Anchor statements (probe examples read verbatim like the frozen theorems apart from primes; checked by eye against the four anchor files)
- ACCEPT lemma_3_6 over IsQMostGeodesic'
- ACCEPT lemma_4_7 over sliceG'
- ACCEPT lemma_4_12 over sliceG', sliceH'
- ACCEPT prop_3_7 over qSideMap'
No REJECT, so no fix required. Non-blocking notes at the end.

## Reconstruction (from the PDF, pp. 27 and 42-43, read as images)
Def 3.5 (p. 27): for an infinite acyclic-oriented map and a vertex x, an XDP geodesic p from x to infinity is the leftmost
(rightmost) one if every other XDP geodesic from x lies weakly to the right (left) of p, "that is, contained in the submap lying
to the right (left) of p and to the left (right) of the rightmost (leftmost) directed path in m from x to infinity, including the
vertices and edges on these paths". So allowed set = closed region between p and B, B = rightmost path (for leftmost p) / leftmost
path (for rightmost p). The text right after says that for every x the leftmost XDP geodesic exists (unique) iff the leftmost and
rightmost directed paths exist: B is the iterated extreme out-edge from x.
Def 4.11 (p. 43) with Fig. 10 (p. 42): H_k = submap of M_{0,inf} (vertices, edges, faces) lying between P_{y_{k-1}}([1,th_k^-]) and
P_{y_k}([1,th_k]), including those segments; (4.6) defines th^-, th by P_{y_{k-1}}(t+th^-) = P_{y_k}(t+th). In Fig. 10 H_1 is the single
edge y_0y_1 (so the beta^V edge y_{k-1}y_k belongs to the slice) and H_2 is the grey region bounded by y_1y_2 and the two orange
geodesics. Lemma 4.12's proof: H_k lies weakly left of P_{x_0}=P_{y_0}. y_k lie on beta_0^V, the leftmost path from y_0, in the
interior of the half-plane M_{0,inf} (so interior starts are the generic case, which is why the frozen sliceH was wrong).

## Task answers
1. IsQMostGeodesic'. Side bookkeeping: left=true -> BetweenEdgesHalf (range p) rightPath (false); BetweenFacesHalf seeds
   `faceSideHalf e (!false)` = right face (id 2e+1 is the right face), barrier = rightmost path: correct. Mirror correct.
   Seeding: B-edges never seed; needed so that a p that follows B for a stretch does not seed faces right of B (outer side).
   Closure: FaceAdjHalf (P u B) needs both faces `some`, so neither P nor B edges are crossed and the external face is excluded.
   Why the region is the strip: p is weakly left of B (B rightmost), the dual cycle at x is cut at p0 and B0 (if different), each
   pocket between a departure from B and a rejoin is closed by P and B, the infinite pocket is the strip to infinity; every pocket
   contains an edge of P not in B, hence a seed. Degenerate p = B: no seed, allowed set = P u B = B, only B itself is a path from x
   in B: correct. Out-degree 1 at x: first edge shared, seeds start later: correct (finite run covers it).
   rightPathHalf iterated from x is the paper's rightmost directed path. a.s. existence is the paper's remark; where it fails
   (`none` at some step) the barrier shrinks only on a null set.
   One-sided `BetweenEdgesHalf` includes all of B, as literally required.
2. sliceH'. Seeds and barriers: Between(p, leftPath y_{k-1}, left) = faces strictly between beta^V (from y_{k-1}) and p; Between(q,
   leftPath y_k, left) = the faces between beta^V (from y_k) and q. Since q lies weakly between beta and p, the second region is
   inside the first, the difference is the faces between p and q before coalescence, and after coalescence p-tail = q-tail and the
   barriers coincide so the tails cancel (a tail pocket is a disc bounded by tail and beta, its dual graph is connected and has a
   seed in both regions, so both regions contain it in full). The beta-edge e0 = y_{k-1}y_k is picked up as a bounding edge of the
   right-of-e0 face (in region 1, not in region 2) when p0 != e0, and as p[:1] when p0 = e0 (then the faces set is empty, which
   is right: p-rest = q because p is q-most and e0+q is a geodesic). Fig. 10: H_1 = single edge: matches. o = 2*p0+1 is the right
   dart of p0, outside the slice: matches the frozen convention. start vertices recovered via edgeEnd (p 0) false = tail = y_{k-1}.
   The finite-tail cancellation is the one thing finite maps cannot test (finite maps coalesce at the sink); the argument above
   covers it. ACCEPT.
3. Old/new agreement at boundary/source starts: argument (BetweenEdgesHalf subset SideEdgesHalf u B proved; converse because
   every directed path from a boundary vertex is weakly left of B so it lies in the strip) is sound; not proved in Lean, which is
   acceptable for a definition. sliceG', qSideMap' keep their face sets: x_k are on the boundary line of the half-plane (single
   external face), the dual cycle at x_k is cut by the external face and p0, so RightFacesHalf(p) n LeftFacesHalf(q) is the strip.
   For qSideMap, the source start is on both boundaries: finite source checks agree. ACCEPT.
4. Dependants: grep over `BipolarBusemann` and the DLQG1 package for all old and new names: only
   Frozen/Quadrant/{IsQMostGeodesic,qGeodFrom,qGeod,qGeodY,thetaX,sliceG,sliceH,qSideMap}.lean and Anchors/{lemma_3_6,lemma_4_7,
   lemma_4_12,prop_3_7}.lean; no Internal/ or Infrastructure/ Lean file mentions them (CutGlue included at the time of the
   grep). New names (BetweenFacesHalf, BetweenEdgesHalf, rightPathEdgesHalf, leftPathEdgesHalf, primed names) unused anywhere.
   Statements identical modulo primes.
5. Reruns (all from ~/bipolar-busemann):
   - `python3 -I .lake/probes/r5/r5_check.py 7`: interior ties 441/441 new (65/441 old, 376 non-unique); boundary/source: new
     predicate = old predicate on every geodesic set, all counts equal totals.
   - `python3 -I .lake/probes/r5/h_check.py 7` and `8`: F1 version = truth in every class, degenerate cases all empty, no case
     "truth touches external face" occurred. (Frozen and the old CutFacesHalf columns fail, negative controls.)
   - My own extension (scratch, deleted): for all maps up to 8 edges, every x, LDP/SDP, both sides, classified the greedy
     geodesic g against its barrier B: same / share-first-then-diverge / share only non-first edges / disjoint, interior vs
     boundary. Counts (all OK, new = {greedy}): bd: disjoint 51002, same 89402, share-first-diverge 30892, share-nonfirst 24320;
     int: disjoint 4064, same 28158, share-first-diverge 3426, share-nonfirst 2788. FAIL count 0. This is the "p and B share a
     middle stretch" and out-degree-1 case asked for.
   - Python <-> Lean semantics line by line: node[2e]=left, node[2e+1]=right matches faceSideHalf (right=true -> 2e+1); seeds
     exclude B edges; adjacency over edges not in P u B between internal faces; result edges P u B u bounding edges; barrier
     rightmost for left=true. Match. Caveat: the finite model has two external faces (EL, ER) and a sink; the half-plane has one
     external face and infinity; neither changes the cutting argument.
   - Residual trust: `greedy` (extreme good out-edge at each vertex) is taken as the ground truth of "leftmost geodesic".
6. `lake env lean .lake/probes/r5/Candidate.lean`: only 4 `declaration uses sorry` (the anchor examples); axioms of the two
   sanity lemmas: [propext, Classical.choice, Quot.sound].

## Non-blocking notes
- rightOutHalf/leftOutHalf are `evLim` of KState.rightOut/leftOut; stabilisation per vertex is assumed a.s. (frozen, same as betaEdgesHalf);
  the future proof of lemma_3_6 must establish it for every vertex.
- When freezing: do not freeze sliceH'lit; drop the "REFERENCE ONLY" definition; update docstrings of sliceG/qSideMap/qGeod* to the
  primed names; the docstring of IsQMostGeodesic must drop the false "implied" claim.
- sliceH' docstring says "left of p and strictly right of the leftmost path" for both p and q regions; correct.
