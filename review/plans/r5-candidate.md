# R5a candidate: repaired `IsQMostGeodesic'` (Definition 3.5 literally)

Probe: `.lake/probes/r5/Candidate.lean` (elaborates against the frozen surface; `sorry` only in the four anchor `example`s).
Python: `.lake/probes/r5/{sd_checks.py, r5_check.py, h_check.py}`, outputs `out_7.txt out_8.txt mut_*.txt hout_*.txt`.
Nothing under `BipolarBusemann/` was touched.

## 1. Candidate text (definitions, verbatim from the probe)

```lean
/-- The edge ids of the rightmost directed path from the vertex `x` in `M_{0,∞}` (the edges `rightPathHalf ζ n x`,
`n ≥ 0`).  The barrier of Definition 3.5 for the leftmost geodesic (`paper.txt:L1586-1598`). -/
def rightPathEdgesHalf (ζ : ℕ → Step) (x : ℕ) : Set ℕ := {e | ∃ n, rightPathHalf ζ n x = some e}

/-- The edge ids of the leftmost directed path from the vertex `x` in `M_{0,∞}` (the edges `leftPathHalf ζ n x`,
`n ≥ 0`); the barrier of Definition 3.5 for the rightmost geodesic (`paper.txt:L1586-1598`). -/
def leftPathEdgesHalf (ζ : ℕ → Step) (x : ℕ) : Set ℕ := {e | ∃ n, leftPathHalf ζ n x = some e}

/-- The faces of `M_{0,∞}` strictly between the infinite path with edge ids `P` and the barrier path with edge ids
`B` (both starting from the same vertex), on the left (`left = true`) or right (`left = false`) of `P`.  They
are the faces reachable by dual adjacency from a seed face, never crossing an edge of `P ∪ B` and never entering the
external face (`FaceAdjHalf ζ (P ∪ B)`).  The seed faces are those on the left (resp. right) of an edge of `P`
that is **not** in `B`: a stretch where `P` follows `B` seeds nothing, and when `P = B` the set is empty.
This implements the clause of Definition 3.5 "contained in the submap lying to the right (resp. left) of `p` and to
the left (resp. right) of the rightmost (resp. leftmost) directed path from `x`" (`paper.txt:L1590-1593`); the
`B`-clause is NOT implied for a start vertex off the external face (it is for starts on the external face), which the
earlier docstring of `IsQMostGeodesic` claimed.  Source: `paper.txt:L1586-1598`. -/
def BetweenFacesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {f | ∃ e ∈ P, e ∉ B ∧ ∃ f₀, faceSideHalf ζ e (!left) = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ (P ∪ B) x y ∨ FaceAdjHalf ζ (P ∪ B) y x) f₀ f}

/-- The edges (ids) of the closed region between `P` and the barrier `B`, on the left (`left = true`) or right
(`left = false`) of `P`: the edges of `P`, the edges of `B`, and the edges (present or missing) bounding a face of
`BetweenFacesHalf ζ P B left`.  Both bounding paths are included with their edges, as in Definition 3.5
("including the vertices and edges on these paths", `paper.txt:L1592-1593`).  Source: `paper.txt:L1586-1598`. -/
def BetweenEdgesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {e | e ∈ P ∨ e ∈ B ∨ ∃ f ∈ BetweenFacesHalf ζ P B left,
    faceSideHalf ζ e false = some f ∨ faceSideHalf ζ e true = some f}

/-- `p` is the leftmost (`left = true`) or rightmost (`left = false`) XDP geodesic in `M_{0,∞}` from `x` to `∞`
(Definition 3.5, `paper.txt:L1586-1598`), literally: an XDP geodesic such that every other XDP geodesic from `x` to `∞`
lies in the closed region to the right (resp. left) of `p` **and** to the left (resp. right) of the rightmost (resp.
leftmost) directed path from `x` to `∞` (`BetweenEdgesHalf`; both bounding paths included).  The barrier clause is
not implied when `x` is off the external face. -/
def IsQMostGeodesic' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i, p' i ∈
    BetweenEdgesHalf ζ (Set.range p) (if left then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)

/-- `qGeodFrom` for `IsQMostGeodesic'` (`paper.txt:L1586-1598`). -/
def qGeodFrom' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (x : ℕ) : Option (ℕ → ℕ) := by
  classical
  exact if h : ∃! p, IsQMostGeodesic' left X ζ x p then some h.choose else none

/-- `qGeod` for `IsQMostGeodesic'` (`paper.txt:L2342-2349`). -/
def qGeod' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option (ℕ → ℕ) :=
  (xk ζ k).bind (qGeodFrom' left X ζ)

/-- `qGeodY` for `IsQMostGeodesic'` (`paper.txt:L2624-2632`). -/
def qGeodY' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option (ℕ → ℕ) :=
  (yVtx ζ k).bind (qGeodFrom' left X ζ)

/-- `thetaX` for `qGeod'` (`paper.txt:L2458-2466`). -/
def thetaX' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option (ℕ × ℕ) :=
  (qGeod' left X ζ (k - 1)).bind fun p => (qGeod' left X ζ k).bind fun q => coalescence? p q

/-- `sliceG` for `qGeod'`, copied with only the geodesic reference changed (`paper.txt:L2484-2490`).  The start vertices
`x_{k-1}, x_k` are on the external face, so the unbarriered face sets `RightFacesHalf`, `LeftFacesHalf` are correct
here. -/
def sliceG' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℤ) : Option MapWM :=
  (qGeod' left X ζ (k - 1)).bind fun p => (qGeod' left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
    sliceMap ζ p q θ (RightFacesHalf ζ (Set.range p) ∩ LeftFacesHalf ζ (Set.range q)) (2 * p 0)

/-- `sliceH` for `qGeodY'`, copied with only the geodesic reference changed (`paper.txt:L2676-2680`).  REFERENCE ONLY (literal copy, not recommended): the face
set `LeftFacesHalf ∩ RightFacesHalf` has the interior-start defect (the start vertices `y_k` are not on the
external face; finite check h_check.py: 0 of 83 correct); the candidate is `sliceH'`. -/
def sliceH'lit (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option MapWM :=
  if 1 ≤ k then
    (qGeodY' left X ζ (k - 1)).bind fun p => (qGeodY' left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
      sliceMap ζ p q θ (LeftFacesHalf ζ (Set.range p) ∩ RightFacesHalf ζ (Set.range q)) (2 * p 0 + 1)
  else none

/-- `qSideMap` for `qGeod'` (`paper.txt:L2409-2415`). -/
def qSideMap' (left : Bool) (X : XDPKind) (side : Bool) (ζ : ℕ → Step) (k : ℤ) : Option LocalMap :=
  (qGeod' left X ζ k).bind fun p => ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0)

/-- The faces of `M_{0,∞}` on the left (`left = true`) or right (`left = false`) of the infinite path with edge ids `P`,
cut open along the barrier path `B` (same start vertex): seeds are the faces next to **every** edge of `P` on that side,
and the dual closure never crosses an edge of `P ∪ B`.  Unlike `BetweenFacesHalf` the barrier here is a cut, not a
boundary: edges of `P` lying on `B` still seed.  It is used for the side of `P^q_{y_k}` facing the leftmost path
`β_0^V`, where the dual cycle around the interior vertex `y_k` must be cut (`paper.txt:L2676-2680`). -/
def CutFacesHalf (ζ : ℕ → Step) (P B : Set ℕ) (left : Bool) : Set ℕ :=
  {f | ∃ e ∈ P, ∃ f₀, faceSideHalf ζ e (!left) = some f₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjHalf ζ (P ∪ B) x y ∨ FaceAdjHalf ζ (P ∪ B) y x) f₀ f}

/-- `sliceH` for `qGeodY'`, **with a repaired face set** (`paper.txt:L2676-2680`, Definition 4.11): the start vertices
`y_{k-1}, y_k` of `β_0^V` are not on the external face of `M_{0,∞}`, so the frozen `LeftFacesHalf ∩ RightFacesHalf`
(the interior-start defect of F1 again) is replaced by: the faces strictly right of the leftmost directed path from
`y_{k-1}` and left of `P^q_{y_{k-1}}` (`BetweenFacesHalf ... true`, barrier `β` from `y_{k-1}`), intersected with the
faces right of `P^q_{y_k}` with the dual cycle at `y_k` cut by `β` from `y_k` (`CutFacesHalf ... false`).  Start vertices
are recovered from `edgeEnd ζ (p 0) false`.  The literal copy is `sliceH'lit`. -/
def sliceH' (left : Bool) (X : XDPKind) (ζ : ℕ → Step) (k : ℕ) : Option MapWM :=
  if 1 ≤ k then
    (qGeodY' left X ζ (k - 1)).bind fun p => (qGeodY' left X ζ k).bind fun q => (coalescence? p q).bind fun θ =>
      sliceMap ζ p q θ
        ({f | ∃ x, edgeEnd ζ (p 0) false = some x ∧ f ∈ BetweenFacesHalf ζ (Set.range p) (leftPathEdgesHalf ζ x) true} ∩
         {f | ∃ x, edgeEnd ζ (q 0) false = some x ∧ f ∈ CutFacesHalf ζ (Set.range q) (leftPathEdgesHalf ζ x) false})
        (2 * p 0 + 1)
  else none

```

Anchor statements: four `example`s in the probe, verbatim over `IsQMostGeodesic'`, `sliceG'`, `sliceH'`, `qSideMap'`
(lemma_3_6, lemma_4_7, lemma_4_12, prop_3_7); they elaborate.

## 2. Affected frozen declarations

- `Frozen/Quadrant/IsQMostGeodesic.lean` (definition; docstring claim "implied" is wrong off the external face)
- dependants, each in `Frozen/Quadrant/`: `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG`, `sliceH`, `qSideMap`
  (grep over all of `BipolarBusemann/`: no other file mentions them except the anchors below; `thetaX` has no consumer yet)
- anchors (statements textually unchanged, ABI hashes change): `Frozen/Anchors/lemma_3_6.lean` (IsQMostGeodesic),
  `lemma_4_7.lean` (sliceG), `lemma_4_12.lean` (sliceG, sliceH), `prop_3_7.lean` (qSideMap)
- new frozen files would be: `BetweenFacesHalf`, `BetweenEdgesHalf`, `CutFacesHalf`, `rightPathEdgesHalf`, `leftPathEdgesHalf`
  (one declaration per file). Names are unused in the project and DLQG1.
- Unchanged and correct as is: `sliceG` face sets (x_k on the external face, 0 defect), `qSideMap` (SideEdgesHalf at x_k).
  Only the *reference* changes there, so ABI hashes of `qGeod'`-dependants change by the new constant.

## 3. NEW FINDING beyond the brief: `sliceH`'s face set has the same interior-start defect

`sliceH` uses `LeftFacesHalf ζ (range p) ∩ RightFacesHalf ζ (range q)` with p, q from `y_{k-1}`, `y_k`, which are interior in
`M_{0,∞}`. The dual cycle around an interior start joins both sides, so these sets are not the faces between the geodesics,
whatever `IsQMostGeodesic` says. Finite model (`h_check.py`: u interior, v = head of leftmost out-edge of u, p, q greedy
geodesics from u, v, truth = faces enclosed by `p[:θ⁻] + e0 + q[:θ]`, both XDP, both q): frozen face set equals the enclosed faces
in **0/83** (<= 7 edges) and **0/1079** (<= 8 edges) non-degenerate cases (and is non-empty in 0/837 resp. 0/8057 degenerate
cases, where the truth is empty, i.e. wrong there too). A literal copy (`sliceH'lit` in the probe) therefore does not repair
`lemma_4_12`. Candidate `sliceH'`: left part `BetweenFacesHalf (range p) (leftPath y_{k-1}) true` (seed rule excludes edges of
the barrier `β`) intersected with right part `CutFacesHalf (range q) (leftPath y_k) false` (all seeds, β only cuts the dual
cycle at `y_k`). Finite check: equals the enclosed faces in **83/83** and **1079/1079**, and empty in **837/837**, **8057/8057**
degenerate cases. (A first variant using `BetweenFacesHalf` for the right part, i.e. excluding seeds on β, scores 3/83 and
78/1079.) This is a statement-level change of a definition outside the brief: needs the author. Still unverified: the model is
finite (sink instead of ∞), starts are `y_{k-1} -> y_k` pairs chosen inside a finite map, not on a half-plane β_0^V.

## 4. Python validation (exact counts)

Commands (from `~/bipolar-busemann`):
`python3 -I .lake/probes/r5/sd_checks.py Ap 7` reproduces the design: 3742/3742 boundary, 2950/2950 source, 441/441 interior ties (both sides).
`python3 -I .lake/probes/r5/sd_checks.py Ap 8`: interior ties 4177/4177 (both sides).
`python3 -I .lake/probes/r5/r5_check.py 7|8` (exact Lean semantics: seeds exclude barrier edges, adjacency across edges not in P ∪ B, result
edges = P ∪ B ∪ bounding edges; also covers single-geodesic cases, and compares with the frozen predicate):

| maps | class | cases (per side) | NEW unique and = greedy | OLD (frozen) unique and = greedy | OLD non-unique |
|---|---|---|---|---|---|
| ≤7 | interior ties | 441 | **441** | 65 | **376** |
| ≤8 | interior ties | 4177 | **4177** | 696 | **3481** |
| ≤7 | boundary ties | 3742 | 3742 | 3742 | 0 |
| ≤8 | boundary ties | 22488 | 22488 | 22488 | 0 |
| ≤7 | source ties | 2950 | 2950 | 2950 | 0 |
| ≤8 | source ties | 15344 | 15344 | 15344 | 0 |
| ≤7 | single geodesic (interior / boundary / source) | 2039 / 8780 / 2288 | all | all | 0 |
| ≤8 | single geodesic (interior / boundary / source) | 15041 / 48574 / 11402 | all | all | 0 |

(identical for left and right.) The negative control is the OLD column: the frozen definition fails exactly the interior tie cases
(376/441 and 3481/4177), the numbers of the spike. Agreement on boundary and source starts (deliverable 2): in every one of the
boundary/source cases above the set of geodesics satisfying the new condition equals the set satisfying the old one
(`NEW predicate = OLD predicate on every geodesic`: equal to the totals in the table, ties and single, ≤7 and ≤8).
Mutation controls (≤7, interior ties): keeping barrier edges as seeds gives 70/441; barrier on the wrong side gives 6/441
(boundary 351/3742, source 905/2950), so the check has power.

## 5. Sanity lemmas proved in the probe (no sorry)

`BetweenFacesHalf_subset_left/right` (new faces ⊆ `LeftFacesHalf`/`RightFacesHalf`), `BetweenEdgesHalf_subset`
(`BetweenEdgesHalf ⊆ SideEdgesHalf ∪ B`), `BetweenFacesHalf_eq_empty_of_subset` (P ⊆ B gives no seed). `#print axioms` of the two
printed: `[propext, Classical.choice, Quot.sound]`. The full old/new agreement on boundary starts is NOT proved in Lean: it needs
that every infinite directed path from a boundary `x` lies weakly left of the rightmost one (so the B-clause is vacuous there and
the faces beyond B lie outside every geodesic's span); argued, plus the finite check above.

## 6. Choices where Definition 3.5 is ambiguous

1. "weakly right of p and left of the rightmost path, including the vertices and edges on these paths": closed region = P ∪ B ∪
   edges bounding the face set. Including B is literal; the Python totals are identical with and without B in the edge set (`R5_MUT=noB`, ≤8 edges: 234052 NEW-unique-and-greedy in both; design's A′ omitted B).
2. Faces next to B never seed (seed rule `e ∉ B`): required, the design's version without it scored 70/441.
3. When p follows B for a stretch, those edges seed nothing; when P ⊆ B (p is the extreme path) the face set is empty and only
   P ∪ B itself is allowed.
4. Barrier path is `rightPathHalf`/`leftPathHalf` from `x`, as in the ruling; for a half-plane with infinite paths `{e | ∃ n, … = some e}`
   (same shape as frozen `betaEdgesHalf`). The path where `rightPathHalf` becomes `none` is not an issue a.s.
5. External face is never entered (as `LeftFacesHalf`); missing edges are included as bounding edges, as in `SideEdgesHalf`.
6. `sliceG'`, `qSideMap'` keep the unbarriered face sets (boundary starts; the barrier must not be used there, it would cut off
   the faces between B and q); only `sliceH'` changes beyond the reference (Section 3).
