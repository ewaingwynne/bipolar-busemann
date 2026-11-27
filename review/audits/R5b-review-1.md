# R5b review 1 (fresh reviewer 1) of the R5 candidate (`.lake/probes/r5/Candidate.lean`, `review/plans/r5-candidate.md`)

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
- ACCEPT sliceG' (face sets unchanged, correct: see section 4)
- ACCEPT qSideMap' (unchanged SideEdgesHalf, start x_k on the boundary)
- REJECT CutFacesHalf: wrong for `y_k` on the external face (finite check 0/375 and 0/1447 at <= 8 edges). Delete it; see fix F1.
- REJECT sliceH': inherits the CutFacesHalf defect. Fix F1.
- (sliceH'lit is "reference only"; it must NOT be frozen. Not a candidate.)

Anchor statements (the four probe `example`s read verbatim like the frozen theorems, with primes only; checked by diff)
- ACCEPT lemma_3_6 over IsQMostGeodesic'
- ACCEPT lemma_4_7 over sliceG'
- ACCEPT prop_3_7 over qSideMap'
- REJECT lemma_4_12: it consumes sliceH'. It becomes ACCEPT once F1 is applied (statement text unchanged).

## Fix F1 (exact)
Delete `CutFacesHalf`. Replace the face set of `sliceH'` by "left of p, right of the barrier, minus left of q, right of the barrier":

```lean
def sliceH' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option MapWM :=
  if 1 ≤ k then
    (qGeodY' left X ζ (k - 1)).bind fun p => (qGeodY' left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
      sliceMap ζ p q θ
        ({f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
         {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∉ BetweenFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) true})
        (2 * p 0 + 1)
  else none
```
(this is `Between(p,β_{y_{k-1}},left) \ Between(q,β_{y_k},left)`). I elaborated exactly this (scratch copy of the candidate with only that one line changed): compiles, same two axiom lines `[propext, Classical.choice, Quot.sound]`. Docstring: the slice is the faces left of `P^q_{y_{k-1}}` and right of the leftmost path, with the part left of `P^q_{y_k}` and right of the leftmost path removed (after the coalescence the two parts have the same tail, so they cancel). Python equivalent: 100% of cases, all classes (section 5).

## Why sliceH' fails (genuine, not a model artifact)
`CutFacesHalf (range q)` seeds only right of `q` and reaches the sector of in-edges at `v = y_k` by wrapping clockwise around `v`. When `v` is on the external face (in M_{0,inf}: `y_k` on the right boundary beta_0^R, which happens with positive probability: beta_0^V is the leftmost path from x_0 and meets the right boundary), the external face blocks the wrap, and the faces between `e0` and a path through `v` (smallest case: two parallel edges `u -> v`, `e0` leftmost, `p_0` the other, `v` on the right boundary; theta = (1,0)) are lost. Slice H_k then misses the digon. Example from the run: map code `((1,2,(F,F,T,F)),(0,3,...),...)` (first line of `h3.py 7` output), u=2, v=1, p=(2,4), q=(4,), e0=3, truth faces [3], candidate []. The frozen sliceH fails the same cases, so this is not a regression, but the candidate's claim "equals Def 4.11" is false outside the interior/interior case it tested (it skipped u or v on the external face).

## Reconstruction of the definitions (from `source/paper.txt` L1586-1598 and L2670-2680, checked against the text; PDF not independently opened beyond pdftotext, which is flagged garbled only for fractions/hats)
Def 3.5: p is the leftmost (rightmost) XDP geodesic from x if every other XDP geodesic from x lies in the closed region right (left) of p and left (right) of the rightmost (leftmost) directed path from x, including vertices and edges of both bounding paths. Region = P union B union the faces between, i.e. faces reached from the side-of-P faces of P-edges not on B, never crossing P or B, never entering the external face.
Candidate: `BetweenEdgesHalf (range p) B (!left)` with B = rightPath (left=true) or leftPath (left=false); the side arguments are consistent (checked: left=true gives `BetweenFacesHalf ... false`, seeds `faceSideHalf e true` = right of p; `faceSideHalf e right` is `2e + (right?1:0)`). This is the literal reading: ACCEPT.
Def 4.11: H_k = faces of M_{0,inf} between P_{y_{k-1}}[1,theta^-] and P_{y_k}[1,theta], left of the first, right of the second (P_{y_k} lies weakly left of P_{y_{k-1}}, paper L2640-2645), with the segment edges; the bounding cycle is `p[:theta^-] + e0 + q[:theta]`, `e0` the leftmost out-edge of y_{k-1} (y_k its head, beta_0^V is the leftmost path). The Lean side convention (left of p, right of q) is correct and matches frozen sliceH.

## Task answers
1. IsQMostGeodesic' fidelity. ACCEPT. Seeding: edges of B never seed (needed: seeding on B edges scored 70/441 in mutation); closure across neither P nor B, external face excluded (`FaceAdjHalf` needs both faces `some`). Argument for the cut at start vertex x: at x only `p_0` and `B_0` cut the dual cycle; if p_0 != B_0 the right-of-p_0 sector is bounded by them; if p_0 = B_0 there is no seed there and later bubbles are closed by P and B at both ends (and at later vertices the in/out edges of p cut the cycle into two arcs). Degenerate p = B: no seed, region = B, so the only allowed geodesic is B: correct (if the rightmost path is the leftmost geodesic, all geodesics equal it). Iteration `rightPathHalf ζ n x` from x is the paper's rightmost path (iterated rightmost out-edge; `paper.txt:L316-333`); it exists a.s. for every vertex (the paper says so, L1596-1598); if `rightOutHalf` is none the clause degenerates only on a null set. Mirror checked. Minor note: `BetweenEdgesHalf` includes missing boundary edges bounding a face (as frozen `SideEdgesHalf` does); fine.
2. sliceH'. REJECT as above; seeds/barrier for the left part (`Between(p, leftPath y_{k-1}, left)`) are correct (83/83, 1079/1079 and all other classes), the barrier for the q side must be a boundary (subtracted region), not a cut.
3. Unchanged behaviour. Boundary and source starts: new = old on every geodesic set in 3742 + 2950 (<=7) and the report's larger counts; I reran <=7 and diffed against the stored `out_7.txt`: identical. Argument assessed: new => old since `BetweenEdgesHalf ⊆ SideEdgesHalf ∪ B` (proved) and B ⊆ SideEdgesHalf when p is weakly left of B; old => new at the boundary because geodesics from a boundary vertex cannot go right of B. Sound for finite check; not proved in Lean (as reported). sliceG', qSideMap': unchanged face sets. I checked sliceG independently (new script `g3.py`, my scratch): for `x_{k-1}, x_k` consecutive on the right boundary, `x_k` not on the left boundary, frozen `RightFacesHalf(p) ∩ LeftFacesHalf(q)` equals the enclosed faces in 3553+481 of 3553+481 (<=7) and 20370+3763 of the same (<=8) cases. (The cases where `x_k` also touches the left boundary fail, but cannot occur for k >= 1 in M_{0,inf}.) ACCEPT.
4. Dependants. grep over all files (excluding .lake): only `Frozen/Quadrant/{IsQMostGeodesic,qGeodFrom,qGeod,qGeodY,qSideMap,sliceG,sliceH,thetaX}.lean` and the four anchors `lemma_3_6, lemma_4_7, lemma_4_12, prop_3_7` mention these names; everything else is docs/graph. The worker's list is complete. Note `betaEdgesHalf` in `Frozen/Quadrant/` is unaffected. Anchor statements verified textually equal to the frozen ones apart from the primes.
5. Independent rerun. `python3 -I r5b-1/r5_check.py 7` (scratch copy): output identical to stored `out_7.txt` (diff empty): interior ties 441/441 new vs 65/441 old, boundary/source equal. `h_check.py 7`: 83 cases, variant 2 83/83, 837 degenerate empty. Python <-> Lean semantics checked line by line (node[2e]=left, node[2e+1]=right; seeds exclude barrier edges; adjacency across edges not in P ∪ B and between internal faces; barrier rightmost for left=true; result edges = P ∪ B ∪ bounding edges). The finite check weakness: `h_check.py` skips every u or v on the external face (`ov`). I removed that restriction (scratch `h2..h5.py`) and classified vertices by I (interior), R (external face on the right only), L (touches the left external face). Candidate sliceH' (variant 2) vs enclosed region:
   - <=7: I/I 83/83, R/I 314/314, I/R 0/34, R/R 0/200.
   - <=8: I/I 1079/1079, R/I 2669/2669, I/R 0/375, R/R 0/1447.
   (L classes exclude half-plane-relevant configurations except x_0; the class with both u,v on L reproduces the frozen numbers.) The fix F1 (`Between(p) \ Between(q)`) is exactly right in every class, including all degenerate cases (empty): <=7 and <=8, e.g. I/R 375/375, R/R 1447/1447, L/L 31400/31400, and every degenerate case empty (e.g. 8057 I/I, 13609 R/R).
   Hand counterexample: u with two parallel edges to v (v on the right boundary), `q` the first edge out of `v`, `p` through the second parallel edge: slice = digon; candidate gives empty (the example above). I could not find a counterexample to IsQMostGeodesic' (single-geodesic, out-degree 1, shared middle stretches are all in the run: equal to greedy in every class).
6. Elaboration. `lake env lean .lake/probes/r5/Candidate.lean`: only `declaration uses sorry` for the four anchor `example`s; `#print axioms` of the two printed lemmas: `[propext, Classical.choice, Quot.sound]`. ACCEPT elaboration. The F1-modified copy also elaborates.

## Commands (all from ~/bipolar-busemann; scripts copied to `.lake/probes/r5b-1/`, deleted afterwards)
- `lake env lean .lake/probes/r5/Candidate.lean` : sorry warnings at the four examples only, 2 axiom lines as above.
- `python3 -I .lake/probes/r5b-1/r5_check.py 7` : identical to report (diff with `out_7.txt` empty).
- `python3 -I .lake/probes/r5b-1/h_check.py 7` : cases 83, variant 2 = enclosed 83, frozen 0, 837 degenerate.
- `h2/h3/h4/h5.py 7|8` (my modifications: no `ov` filter, class by external-face contact, DIFF variant), `g3.py 7|8` (sliceG check): numbers above.
- `lake env lean .lake/probes/r5b-1/CandFix.lean` (candidate with F1): compiles.
