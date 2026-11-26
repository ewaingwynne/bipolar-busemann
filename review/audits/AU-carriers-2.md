# AU-carriers-2: independent delta audit of `review/plans/carriers.md` Rev 2

Auditor: fresh Sonnet agent, 2026-11-26. Method: refute-first re-derivation of B1-B6 and `lawOfPartial` from the Rev 2
listings, by (a) module-system Lean probes against the real DLQG1 `.olean`s, (b) my own Python scripts on top of
`tools/ref/kmsw.py`, (c) BG25 `prelim.tex` Def 3.8 and paper L316-333, L437-444, Def 2.16, Lemma 2.19. Probes lived in
`.lake/probes/auC2/` (deleted at the end; decisive text is quoted below).

## 1. Verdicts

| item | verdict | one line |
|---|---|---|
| B1 `LocalMap`, `RestrictRel`, extraction | ACCEPT-WITH-FIX | resolved in substance: no `none` inside, compat holds, DLQG1 criterion applies (re-elaborated); fixes are three missing lemmas, none changes a definition |
| B2 `xWest`, `Thm16` | ACCEPT | `Nat.count` pins a unique witness (proved), `none` iff fewer than `i+1` vertices (proved); `Thm16` shape correct |
| B3 leftmost/rightmost rule | ACCEPT-WITH-FIX | rule = paper's rule at every vertex with a present incoming edge and = S1-Q2 at boundary vertices (checked); Lean = Python on Fig. 3 and 3 random walks; double limit well-defined (unique eventual values); one public guard missing (`leftOutHalf`, `j < a`) |
| B4 face types | ACCEPT | `KState.faceTypes` = `(y+1,x+1)` = `faceType` on finished maps (Python `face_types` vs steps, plus Lean `#eval`); keep `faceType` fenced |
| B5 `MAll`, `MapWM`, `leftPart?` | ACCEPT-WITH-FIX | the `∃!` is of a class (up to `DIso`), pinned by the `IsOuter`-of-`edgeInv P` clause; legitimate once L1, L2, L4 are proved; they are still `sorry` |
| B6 `KState.wf` | ACCEPT-WITH-FIX | every default in `step`/`edge`/`active`/`stepFace` is unreachable on `wf` states (checked line by line); `wf_step` is `sorry`, so fencing is empirical until proved |
| `lawOfPartial` | ACCEPT-WITH-FIX (do not use as a statement-level object) | hidden junk branch: if `ω ↦ optMeasure (f ω)` is not a.e. measurable, Mathlib's `Measure.map` returns `dirac (Classical.ofNonempty)`, so `lawOfPartial` is an ARBITRARY measure, not mass 0. Recommend the cylinder-defined `∃ μ : ProbabilityMeasure LocalMap` form (section 4) |

## 2. B1: findings

**Re-elaboration (module probe `L1.lean`, `module` + `public import DirectedDistances.Probability.BSLocalCriterion` and
`...BSLocalCylinderMeasurable`, `noncomputable section`).** I pasted the `KM` listing, `evLim/lamId/endId` and the whole
`LOC` listing verbatim, replacing only the elided `ballOn.rot` by an explicit permutation
(`if h : d.1 ∈ Reach A r then ⟨A.rot d.1, …⟩ else d`, inverse with `rot.symm`; 8 lines, proved with `by_cases` + `simp`).
Result: ELABORATED. The only `sorry` warnings are `ballCls_iso` and `cls_eq_iff` (as declared). In particular
`LocalMap.compat`, `instance : TopologicalSpace LocalMap := localClassTopology …`, `BorelSpace`, and both examples
`tendsto_iff_localCylinder … LocalMap.compat` and `measurable_to_localClass_iff … LocalMap.compat` type-check
(`lake env lean .lake/probes/auC2/L1.lean`, 1.9 s, no errors).

**Is every point a genuine ball sequence of a rooted locally finite map?** Yes (as a rotation system; planarity is not
enforced, see risk R1). Argument: `RestrictRel r (c r) (c (r+1))` gives `c r = ball_r (c (r+1))`, and applying it at `r+1` shows
each `c (r+1)` is itself a radius-`(r+1)` ball. A rooted connected rotation system has no non-trivial automorphism
(root dart fixed, every dart reachable by `rot`/`edgeInv`), so the embeddings `Keep r ⊂ Keep (r+1)` are canonical and the
projective system has an inverse limit: a locally finite rooted flagged rotation system. So no junk point.

**The unproved lemma the design needs but does not list.** `LocalMap.ofRooted` and the extraction from stages both need
`RestrictRel r (ballCls A r) (ballCls A (r+1))`, i.e. `ball_r (ball_{r+1} A) ≅ ball_r A` (statement `ballOn_cls_lemma_stmt`;
it elaborates with `sorry`). If it were false, `ofRooted` would be `none` everywhere. Hand proof: `Reach s` of
`ballOn A (r+1)` equals `Reach s A` for `s ≤ r+1` (induction; the rotation on `Reach (r+1)` is `A.rot`), and the stubs of
`ball_r` agree. Independent check (Python, `ball.py`: random rooted rotation systems, stub balls exactly as in `ballOn`,
canonical form by BFS from the root): `canon(ball(ball(A,r+1),r)) == canon(ball(A,r))` and idempotence
`ball(ball(A,r),r) == ball(A,r)` hold on 12 000 (map, r) pairs, 0 failures.

**Extraction free of fallback values.** `localOfRel R` returns `h.choose` for `∃ x, ∀ r, R r (x.1 r)`. This is
legitimate exactly when `R r` is functional. For `ballOfHalf`/`ballOfPlane`: `IsBallAt r s r0 c` determines `c` because a
`KIsoRF s r0 A` fixes `edgeInv`, `rot` (from `phi?`), flags and root of `A` up to `RFIso`; with `ballCls_iso` two
witnesses give the same class; `∀ᶠ k` / `∀ᶠ a ∀ᶠ k` are over non-trivial filters, so two limits coincide. Existence of the
chain is automatic from the ball lemma above (the same stage map serves `r` and `r+1`). On non-`wf` states `KIsoRF` is empty,
so the answer is `none`, never a value. Required: lemma `localOfRel_unique` (functionality) to be proved before sealing.

**Stub-ball convention vs BG25 Def 3.8 (paper L927 -> `prelim.tex` `def-bs-topology`).** BG25: vertices at undirected
graph distance `≤ r` from the initial vertex of the root edge, edges with both endpoints inside, faces with all boundary
vertices inside, balls compared as rooted directed planar maps. Design: all darts at vertices of distance `≤ r`, plus the far
ends of their edges as stubs. (i) stub-ball `r` determines BG25 `B_r`: drop the stubs, keep the induced rotation; faces with
all vertices `≤ r` are `faceSucc`-orbits among darts of `Reach r`, on which `rot` is intact. (ii) BG25 `B_{r+1}` determines
the stub ball `r`: it contains every edge at a vertex of distance `≤ r` with the induced rotation, and distances `≤ r` are
read off inside `B_{r+1}`. Hence ball-equality at all radii is the same condition and the topology (generated by cylinders,
`localClassTopology`) is the BG25 one, restricted to the (larger) space of rotation systems. Root = tail dart: `Reach 0` is the
rotation cycle of the root dart, i.e. the tail vertex; `KIsoRF.root` is `2 * lamId …`, an even (forward, tail) dart. OK.

**Required fixes B1.** (F1) prove `ballCls_ballOn` (the lemma above) and make `LocalMap.ofRooted` total
(`LocalMap`-valued, not `Option`): it never fails. (F2) prove `localOfRel_unique`. (F3) document that `LocalMap` contains
non-planar rotation systems; every statement that needs planarity/bipolarity of the limit (Prop 2.11 "infinite
bipolar-oriented map with no sink and no source") must be a separate a.s. conjunct. Convergence in law is unaffected
(weak convergence of laws supported on a subspace is the same on the subspace).

## 3. Other items

### B2 (ACCEPT)
Probe `L2.lean` (appended to the B1 file, `open scoped Classical in`), PROVED, no `sorry`:
```lean
theorem xWest_unique (ξ : ℤ → Step) (a : ℤ) (i t t' : ℕ) (h : WestOut ξ a t) (h' : WestOut ξ a t')
    (hc : Nat.count (WestOut ξ a) t = i) (hc' : Nat.count (WestOut ξ a) t' = i) : t = t'   -- Nat.count_strict_mono
theorem xWest_none_iff (ξ : ℤ → Step) (a : ℤ) (i : ℕ) :
    xWest ξ a i = none ↔ ¬ ∃ t, WestOut ξ a t ∧ Nat.count (WestOut ξ a) t = i
```
So `h.choose` is the unique witness (not a choice among several), and `none` occurs exactly when fewer than `i+1`
vertices satisfy `WestOut`. `Thm16 X ξ := ∃ u, HasBoundarySeq ξ 0 u ∧ BusemannExists …` asserts `xk ξ 0 k = some (u k)` for
all `k ∈ ℤ`; for `k ≤ 0` that forces `WestOut` infinite (Q9 stands; the paper's "boundary vertices `{x_k}_{k∈ℤ}`" implies it).
`xEast` for `k ≥ 1` uses `LR[k-1]` (= `x_1` is the head of `λ_0` = `LR[0]`), guarded by `1 ≤ k`. OK.

### B3 (ACCEPT-WITH-FIX)
Own computation (`lr.py`: `rev2` = the Rev 2 rule, `skiprule` = the paper/S1-Q2 rule "present out dart whose nearest PRESENT
left neighbour, skipping missing darts, is incoming or itself", walks with `ν`-like steps: east w.p. 1/2, `face(x,y)` with
`x,y ~ min(Exp(1),5)`):
```
vertices 7158  no-incoming 1147  skip-rule nonunique (has incoming) 0  rev2 != skip (has incoming) 0
```
(200 walks of 30 steps, prefixes 10, 20, 30, left AND right rules). So at every vertex with a present incoming dart,
the Rev 2 rule equals the paper's L316-333 rule (left neighbour incoming) after deleting missing edges. At vertices with no
present incoming dart (the lower-left boundary), only Rev 2 is defined; its meaning is "the out dart whose left corner is the
outer face / a missing dart" = the leftmost non-missing outgoing edge (S1-Q2). Uniqueness of both rules held at every vertex.

Whole-plane consistency (`m2.py`, `m3.py`: start `a = A = -150` as proxy for `-∞`, `k = 300`, vertices = both endpoints of
`λ_j`, `j = 0..24`; compare the answer, as an edge TIME, at start `a ∈ {0,-30,-80}` with that at `A`):
* mismatches only at vertices on the outer cycle that carry a missing dart (3 seeds: 4, 7, 1 at `a = 0`; 0 at `a = -80`);
  NO mismatch at any interior vertex or at outer-cycle vertices without missing darts. This is (M2).
* 8 seeds, `a = 0`: leftmost at lower-left-boundary vertices (no incoming, missing dart): 49/49 equal to the plane answer;
  rightmost at those vertices: 44/49 differ (expected: the half-plane cannot see the missing edge, which is the plane's
  rightmost; `β_0^V`, `β_{-1}^V` use only the leftmost, so S1-Q2's "equivalently the leftmost outgoing edge in the whole
  map" is confirmed numerically); vertices with an incoming edge: 350/350 equal for both.
Lean vs Python (`L2.lean`, `L3.lean`, run with `lake env lean`): Fig. 3 final stage
`wf = true`, `uniqueOK = true`, `faceTypes = [(1,5),(2,1),(2,1),(2,2),(2,2),(2,1),(2,1),(3,2)]`, `nv = 15`,
`(leftOut, rightOut)` at vertex 3 = `(some 10, some 5)`, at vertex 9 = `(some 15, some 13)` = Python. Three further random 40-step walks
(seed 77): `(wf, uniqueOK) = (true, true)` and the full vector `(leftOut v, rightOut v)` for ALL vertices (21, 27, 25 of them)
identical to `lr.rev2` (including the `none`s at sinks). Double limit: `evLim`/`evLimBot` return the unique eventual
value (`evLim_eq_some` proved in the listing; `choose` is over a unique element), so no hidden choice; edges are compared by
TIME (`edgeTime`), vertices by `(j,σ)` read through `endId` at the start `a`, so no vertex matching across starts is needed
(`glue_mono` is not used for the definition, only for the identification with the paper's object).
Fixes: (F4) `leftOutHalf ξ a j σ` is public and for `j < a` silently answers for the endpoint of `λ_a`
(`(j-a).toNat = 0`): add `if j < a then none` (the `Plane` versions already guard with `a ≤ j`). (F5) `uniqueOK` and `(M1), (M2)`
must be theorems before sealing Prop 1.8 / Prop 4.1 / Def 4.6; they are empirical here.

### B4 (ACCEPT)
`faceCycle = fwd(right) ++ bwd(rev left)` so `(#backward, #forward) = (|left|, |right|) = (y+1, x+1)` = `KState.faceTypes`
(`(rl.2.length, rl.1.length)`; `rl.1 = nEdges ++ consumed` has `m + sU + 1 = x+1` edges). On finished cone maps the Python
`PMap.face_types` (`(#bwd,#fwd)` of each inner phi-cycle) is asserted equal to the multiset `{(y+1,-x+1)}` of the walk in
`cone_map_data`, i.e. Cor 2.6 with Lean's `faceType` convention. Lean `#eval` on Fig. 3 gives the paper types (above).
`faceType` is wrong on maps with missing edges (both darts of a missing edge are `¬tail`); the fence is documentation only. Optional
hardening: `faceType? : Option (ℕ×ℕ)` that is `none` when a dart on the cycle is missing; or give `weightRep` an `IsBipolar` argument.

### B5 (ACCEPT-WITH-FIX)
Checked: `IsLeftmostGeodesic` ("every geodesic's darts lie in the closed right side") is equivalent to Def 2.16 because every
source-to-sink path lies in the region bounded by `P` and the two extreme paths = the whole right side (S2-P9). `leftPart?`'s
`∃! x : MAll` is a statement about CLASSES up to `DIso`, not about an arbitrary witness: `P` is unique as a dart list (L1), the
restriction `M'` is determined up to isomorphism by `Set.range ι = SideDarts M P true` (first-return `rot`), and its OUTER FACE is pinned
by the clause `∀ d ∈ P, ∃ d', ι d' = M.edgeInv d ∧ M'.IsOuter d'` (the faces of a map partition the darts, `P ≠ []`), so a bipolar
map that has source and sink on two faces cannot produce two different `x`; independence of the representative of `c` is L4.
So the `∃!` is the right thing and no default is chosen; `none` occurs only if L1/L2 fail. Still `sorry`: L1
`leftmostGeodesic_exists_unique`, L2 `leftPart_isSome`, `DIso.faceSucc_comm`, `diso_equiv`, `isoRep_equiv`, L4. Seal Lemma 2.19 only after
these. Note `MAll`, `Option MAll` have `⊤` σ-algebras; `Option MapWM` is mentioned but no instance is declared in the listing.
(F6) add `rightPart?` (listed in §9, not in the listing) and its `IsOuter` clause for the right side (`edgeInv` of `P` darts become
`P` darts: the outer face of `M^R` is the face containing the FORWARD darts of `P` on its left, i.e. the clause must be
`∃ d', ι d' = d ∧ M'.IsOuter d'`, not `edgeInv d`).

### B6 (ACCEPT-WITH-FIX)
Line-by-line, the junk values in `step` are unreachable on `wf` states: `edge e` defaults only for `e ≥ |E|` (`wf` bounds all ids);
`active` only for `UL = []`; in `stepFace`, `k-1-sU` never truncates (`sU ≤ k-1`), `consumed.headD 0` has a head since
`k-1-sU < k`, `chain.getD i 0` is queried only for `i ≤ m`, `ls.getD 0/1/(i+1)/(i+2)` only inside `|ls| = y+2 ≥ 2`. `wf` is
inductive on the paper steps (cycles partition the darts: the old outer cycle splits into the new outer cycle and the new face
cycle). Not proved (`wf_step` sorry; `wf_init` by `decide` is proved). Lean `#eval wf`/`uniqueOK` true on Fig. 3 and on 3 walks above.
(F7) prove `wf_step` BEFORE any anchor uses `edgeEnd`, `lamId`, `endId`; state in the docstring of `KState.step` that
its value off `wf` is unspecified.

## 4. `lawOfPartial` (Q10)

```lean
def lawOfPartial (μ : Measure Ω) (f : Ω → Option LocalMap) : Measure LocalMap := μ.bind fun ω => optMeasure (f ω)
```
Finding (probe `M.lean`, Mathlib: `Measure.map_of_not_aemeasurable_of_ne_zero : ¬AEMeasurable f μ → μ ≠ 0 → μ.map f = dirac Classical.ofNonempty`):
`Measure.bind μ g = (μ.map g).join`; hence if `ω ↦ optMeasure (f ω)` is not `AEMeasurable` (or `LocalMap` measurable-space
instances do not line up) then `lawOfPartial μ f = (dirac (Classical.ofNonempty : Measure LocalMap)).join = Classical.ofNonempty`,
an arbitrary measure, NOT mass 0. The docstring "mass 0 where the extraction is `none`" is only true after
`AEMeasurable` is proved. So Q10's "none is a proved null set" is not enough: the statement must also carry measurability, and no
theorem may mention `lawOfPartial` without the lemma `lawOfPartial_apply_cylinder` (value on cylinders equals the probability of
`{ω | ∃ x, f ω = some x ∧ x.ball r = c}`). Also `Option LocalMap` has NO `MeasurableSpace` or `TopologicalSpace` instance in Mathlib
(`#synth MeasurableSpace (Option ℕ)` fails), so "law on `Option LocalMap`" needs a hand-made σ-algebra and, for convergence,
a topology; independence statements need the σ-algebra too (the design declares `⊤` only for `Option MAll`).

Recommendation: do NOT use `lawOfPartial` or a law on `Option LocalMap` inside any frozen statement. State Prop 2.11, Lemma 2.14,
Prop 3.7/4.1 on the cylinder probabilities of the walk space, which is junk-free:
`∃ μ : ProbabilityMeasure LocalMap, (∀ r c, μ (LocalMap.ball r ⁻¹' {c}) = lawZ ν {ξ | ∃ x, ballOfPlane ξ 0 = some x ∧ x.ball r = c}) ∧
Tendsto μ_k atTop (𝓝 μ)` (the cylinders form a π-system generating the Borel σ-algebra, so `μ` is unique; existence of a
PROBABILITY measure carries a.s. local finiteness and measurability, and no `bind` or `none` mass appears). For independence, use
`Option MAll`-style types with a declared `⊤`/coproduct σ-algebra, or independence of the cylinder events. If `lawOfPartial` is
kept as an internal tool, prove `lawOfPartial_isProbabilityMeasure` and `Measurable (ballOfPlane · n)` as named lemmas and add
`AEMeasurable` hypotheses nowhere (they are theorems).

## 5. New junk/default branches found in Rev 2

1. `lawOfPartial`: arbitrary measure when `AEMeasurable` fails (above).
2. `leftOutHalf ξ a j σ` for `j < a` (above); also `leftOutTime` for `k < j - a` answers `none` (benign: the vertex id does not exist yet).
3. `ConeWalk n ℓ r` for `n = 0`: `n - 1 = 0` behaves like `n = 1` (the `hn` hypothesis of `thm25` guards use; the def is public).
4. `LocalMap.ofRooted : Option LocalMap` is `none` iff the ball lemma fails: make it total (F1).
5. `HalfPlane ξ a := ℕ` contains ids of vertices that are isolated except for missing edges: genuine vertices of `M_{a,∞}` (no defect).
6. `faceType` on maps with missing edges: wrong value, silently (B4 fence is documentation).
7. `faceOfDart`'s `if i < s.faces.length` guard is redundant (`findIdx?` of a list of that length); harmless.

## 6. Required fixes (summary)

F1 prove `ballCls (ballOn A (r+1)) r = ballCls A r` (checked in Python) and make `ofRooted` total; F2 `localOfRel_unique`;
F3 document `LocalMap` ⊋ planar maps and keep planarity/bipolarity of the limit as separate a.s. conjuncts;
F4 guard `leftOutHalf` with `a ≤ j`; F5 prove `uniqueOK` (existence and uniqueness of leftmost/rightmost out dart on every
reachable state), (M1), (M2), `glue_mono`; F6 add `rightPart?`/`IsRightPart` with the corrected outer clause; F7 prove `wf_step`;
F8 replace `lawOfPartial` in every anchor by the cylinder-defined `∃ μ : ProbabilityMeasure LocalMap` form (or prove
measurability and `lawOfPartial_apply_cylinder` first); F9 L1, L2, L4, `DIso.faceSucc_comm`, `diso_equiv`, `isoRep_equiv`,
`ballCls_iso`, `cls_eq_iff` stay hard prerequisites for sealing anything that mentions `Mnlr`, `leftPart?` or `LocalMap`.

## 7. Probe record (all deleted)

| probe | result |
|---|---|
| `L1.lean` (KM listing + `evLim/lamId/endId` + LOC listing, `ballOn.rot` written out; DLQG1 criterion examples) | ELABORATED; `sorry` only in `ballCls_iso`, `cls_eq_iff` |
| `L2.lean` (= L1 + `WestOut/xWest` + `xWest_unique`, `xWest_none_iff`, `ballOn_cls_lemma_stmt`, `LocalMap.ofRooted'`, `#eval` Fig. 3) | ELABORATED; the two `xWest` lemmas PROVED; `ballOn_cls_lemma_stmt` sorry |
| `L3.lean` (= L2 + 3 random-walk `#eval`s) | ELABORATED; Lean = Python on all vertices |
| `M.lean` (`#synth MeasurableSpace (Option ℕ)`; `Measure.bind` of non-AEMeasurable) | `#synth` FAILED (no instance); `Measure.map_of_not_aemeasurable_of_ne_zero` found |
| `lr.py`, `m2.py`, `m3.py`, `ball.py` | outputs quoted above |
First attempts that failed: `M.lean` with `Measure.map_of_not_aemeasurable` (unknown name; the real one is `…_of_ne_zero`);
`L2.lean` first run: docstring after `open scoped Classical in` and missing classical instance for `Nat.count` in my own lemmas (fixed).

## 8. Residual risks

* R1 `LocalMap` is the space of rooted locally finite rotation systems (any genus, flags arbitrary: `tail`/`missing` consistency is not
  enforced in `RFMapOn`); every consumer must re-prove planarity/orientation of limits. Measure-theoretic content is unaffected.
* R2 B3 evidence is numerical on `~1.6e4` vertices (rule vs rule) and `3 x 8` windows (start independence); (M1), (M2), `glue_mono`
  and the a.s. existence of the double limits are unproved and rely on Lemma 2.13 / (2.10).
* R3 `IsRestriction`, `SideDarts`, `IsLeftPart`, `IsBallAtSub`, `M̊^{L,q}` were checked by reading only (no probe beyond the listing's own
  elaboration); `IsBallAtSub` is not elaborated at all.
* R4 `Option MapWM` / `Option LocalMap` σ-algebras and topologies are not declared.
* R5 I did not re-derive `wf_step` or planarity/acyclicity preservation; the Python `selftest` and `check_stage` are the only evidence.
