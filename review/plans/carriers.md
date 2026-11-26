# Spike A: Lean carriers for maps, the KMSW procedure, infinite maps, local topology (Rev 2)

Author: worker SA. Status: design, all key definitions elaborated in untracked probes (deleted; the
final text is in the code blocks below, excerpted: blank lines dropped, proofs that were elaborated
are elided where marked). Sources: PDF pages and `paper.txt` L80-1300, L1440-1620, L1905-2300,
L2405-2535, L2660-2725; `review/source-audit/S1.md`; `tools/ref/kmsw.py`; DLQG1 files named in
`review/M0-survey-maps.md`. Everything is in a namespace `BipolarBusemann.*` in the real files (probes
used `Probe`); module-system boilerplate (`module`, `public import`, `@[expose] public section`) is
omitted in the listings and was NOT exercised by the probes (they are plain files importing the
module-system DLQG1 `.olean`s). Probes were run as
`cd ~/bipolar-busemann && lake env lean .lake/probes/spikeA/<F>.lean`.

## Rev 2 changes (response to `review/audits/AU-carriers.md`)

Rev 2 supersedes Rev 1 where they differ. All listings below are `module` files
(`module`, `public import`, `@[expose] public section` replaced by `noncomputable section` in the
probe) that elaborated against the real DLQG1 `.olean`s; the file is longer than the 800-line target
because the final probe text is kept verbatim (blank lines and routine docstrings dropped).

| audit item | verdict | resolution in Rev 2 |
|---|---|---|
| B1 `LocalMap` | REJECT | `LocalMap := {c : ℕ → BallClass // ∀ r, RestrictRel r (c r) (c (r+1))}`: no `none` inside; `RestrictRel` is a RELATION (`x` is the radius-`r` ball of some representative of `y`), so no `Quotient.lift` obligation sits in a definition; `hcompat` is the theorem `LocalMap.compat` (uses `ballCls_iso`, `cls_eq_iff`, both `sorry` theorems in the probe); DLQG1 `tendsto_iff_localCylinder` and `measurable_to_localClass_iff` instantiate (elaborated). `RFMap`, `RFIso` (refl/symm/trans proved), `rfSetoid.iseqv` (proved), `Countable BallClass` (proved), `Reach`, `Keep`, `ballOn` (rotation bijection proved) and `ballCls` are concrete. Extraction `ballOfHalf`, `ballOfPlane : Option LocalMap` through the generic `localOfRel`; `none` = not locally finite, no value. Root = TAIL dart `2 * lamId …` of the root edge; finite maps `LocalMap.ofRooted`; partial laws `lawOfPartial`. |
| B2 `xWest` | blocker | `xWest ξ a i := if h : ∃ t, WestOut t ∧ Nat.count WestOut t = i then westVtx h.choose else none`: `none` exactly when fewer than `i+1` vertices (characterised by `xWest_eq_some_iff`, sorry theorem). Thm 1.6 for all `k`: `Thm16 X ξ := ∃ u, HasBoundarySeq ξ 0 u ∧ BusemannExists …`, i.e. `∀ k, xk ξ 0 k = some (u k)`; for `k ≤ 0` this asserts that `WestOut` is infinite (a.s. lemma: chain vertices with an edge, S1-Q5). |
| B3 leftmost/rightmost | blocker | rule in `KState.isLeftOut/isRightOut`: present outgoing dart `d` is leftmost iff `d` lies on `outerCycle` (outer corner on its left) OR its left neighbour `α(φ⁻¹ d)` is `d` itself, missing, or incoming. NOTHING is skipped. Unique at every vertex of 400 random walks × 31 prefixes and on Fig. 3; at vertices 3, 9 of Fig. 3: leftmost edges 10, 15, rightmost 5, 13 (Lean and Python agree). Independent Python reference `lr_ref.py` (listing in §4) agrees with Lean on 12 seeds (checksum), and on 300 random CONE maps the leftmost (rightmost) path from the source equals `UL` (`LR`). Whole plane: double limit `leftOutPlane` (`evLimBot` over `a`, `evLim` over `k`), numerically stable in `(a,k)` on 4 seeds; monotonicity lemma `glue_mono` stated (sorry). |
| B4 `faceType` | blocker | `faceType`/`faceCount`/`weightRep` are documented and used ONLY on maps without missing edges (`IsBipolar.noMissing`); faces of stage maps use `KState.faceTypes := (|left|, |right|)` which gives `[(1,5),(2,1),(2,1),(2,2),(2,2),(2,1),(2,1),(3,2)]` on Fig. 3 (= the paper's `(y+1,x+1)`; the audit's `(1,5)`, `(2,2)` faces). |
| B5 universal class, `M^L` | blocker | `MAll := Σ n ℓ r, Mnlr n ℓ r` (countable, `⊤`), `MapWM` (classes with missing edges; countable); `Option MAll` has `⊤`. `IsLeftmostGeodesic`, `IsLeftPart` (relation), `leftPart? : Mnlr → Option MAll` by `∃!`-choice (no default). Lemmas to prove before sealing Lemma 2.19: `leftmostGeodesic_exists_unique`, `leftPart_isSome` (both stated, sorry), plus `DIso.faceSucc_comm`, class-level invariance of `IsLeftPart`, and `geodLen?` is `some`. |
| B6 `KState` junk | blocker | `KState.wf : Bool` (decidable well-formedness: `UL ≠ []`, ids `< |E|`, endpoints `< nv`, present/missing flags per list, cycles nodup, disjoint, of total length `2|E|`, all darts `< 2|E|`) holds on 300 random 25-step walks and all their prefixes (`#eval`); `wf init` and `wf s → wf (s.step ξ)` are the invariant to prove (statement `wf_step`, sorry). `edge`, `active`, `getD`/`headD` are internal and unreachable on `wf` states; every anchor consuming them is stated about `stage`, whose states are reachable. |
| Q5 infinite `M̊` | fix | `M̊^{L,q}` rooted at the tail dart of the first edge of the geodesic: `localOfRel` with `IsBallAtSub` = `IsBallAt` composed with `IsRestriction` to `SideDarts`; same `Option LocalMap` type (design §5; sub-ball relation not elaborated). |
| D7 infinite sides | fix | `faceLeftOf/faceRightOf : ℤ → Option ℤ` (double limit), `FaceAdjPlane`, `LeftFacesPlane`, `RightFacesPlane` elaborated (§4). |
| D10 one-sided stage | fix | `stageN : (ℕ → Step) → ℕ → KState`, `stage ξ a k := stageN (fun i => ξ (a+i+1)) k` (by `rfl`); `ulEntry`, `lrEntryN`, `edgeEnd`, `leftBdyVtx`, `rightBdyVtx`, `CutVertex` elaborated. |
| D2/Q8 | fix | obligations recorded: `IsProbabilityMeasure W.nu` (needs `∑ω<∞`, proved by the auditor), triangulation non-vacuity lemma, `Weights.dual` fields (proved in Rev 1; `sorry` in the Rev 2 listing only to save space). |
| Q2 | fix | `DIso.outer` compares FACES (`M'.IsOuter (e M.outer)`), so the marked dart is irrelevant; `DIso.faceSucc_comm` is the lemma for `symm`. |
| Q6 root | fix | roots are TAIL darts (`ofRooted`, `ballOfHalf`, `ballOfPlane`); Prop 2.11 uses a uniform edge rooted at its tail dart. |
| smaller | fix | `HalfPlane` is `@[expose]` with own `Quiver`; `u` in Thm 1.6 via `HasBoundarySeq` (no `getD`); Prop 2.11 is stated as `∀ ℓ r n, (c₁,c₂,α bound for them) → Tendsto …` plus the identification of the limit. |
| D1, D9, Q1, Q3, Q4, Q7 | ACCEPT | unchanged. |

## 0. Decisions in one table

| # | Object | Decision | Frozen? |
|---|---|---|---|
| D1 | steps `I` | inductive `Step := east \| face x y` (x,y : ℕ), `Step.vec : Step → ℤ×ℤ` injective, range = `{(1,-1)} ∪ {(-x,y)}` (lemma) | def anchor |
| D2 | weights | `structure Weights` (ω on `ℕ+ × ℕ+` valued in `ℝ≥0`, η, (1.3)-(1.5) as fields, sums in `ℝ≥0∞`); `c`, `nuMass`, `nu : Measure Step` by (1.7)-(1.8); dual `Weights.dual`; walk laws `Measure.infinitePi` on `ℤ → Step` and `ℕ → Step`; `Z` from increments | def anchors |
| D3 | finite maps | reuse DLQG1 `DirectedMapWithMissing (Fin N)` (+ `CombinatorialMap`, `MirrorMap`) as the carrier; OWN isomorphism `DIso`, face types, `f_{a,b}`, `IsBipolar`, `leftLen/rightLen`, class types `Mnlr n ℓ r := Quotient` on darts `Fin (2n)`; NOT `BipolarMapWithBoundaryBase` | def anchors |
| D4 | weights on maps | `weightRep` is the literal `∏ᶠ (a,b), ω_{a,b}^{f_{a,b}}` (finprod, `0^0=1`); `lawMn`, `lawMLR` are normalized `Measure.sum` of Diracs on the countable class types (⊤ σ-algebra) | def anchors |
| D5 | KMSW procedure | list-based state machine `KState`, one total function `KState.step`, matches `tools/ref/kmsw.py` on all tested walks; the map is read off RELATIONALLY (`KIso`, `KReps`), so no definition needs a proof obligation | def anchors (state, step, `KIso`) |
| D6 | infinite maps | no infinite map structure. Edge/vertex ids persist along the run, so `M_{a,∞}` (a finite) is a quiver on ℕ ids with arrows ℕ (`HalfPlane`); `M_{-∞,∞}` has edges `ℤ`, faces `{j : ξ j ≠ east}`, vertices `Quot Glue` of `ℤ × Bool`; rotation/leftmost/boundaries are eventual limits (`evLim : Option`) | def anchors |
| D7 | sides of a path | combinatorial dual reachability (`LeftFaces`/`RightFaces`) avoiding path edges and the external face; submaps by the relation `IsRestriction` (first-return rotation) | def anchors, risky |
| D8 | local topology | `LocalMap := {c : ℕ → BallClass // ∀ r, RestrictRel r (c r) (c (r+1))}` (Rev 2: no `none` inside); topology = DLQG1 `localClassTopology`; `BallClass` = iso classes of finite rooted flagged rotation systems (stub balls, tail-dart root); extraction `Option LocalMap` | def anchors |
| D9 | distances | DLQG1 `ldp : WithBot ℕ∞`, `sdp : ℕ∞` on a `Quiver`; Busemann predicate deterministic with finiteness (`XDPKind.fin?`) | def anchors |
| D10 | quadrant map | `stage` of a one-sided step sequence `ℕ → Step`; cut vertices and the first bead from eventual boundary lists | def anchors |

Principle used everywhere: a carrier is either a total function with no junk branch, or an
`Option`/relation whose domain predicate IS the paper's side condition (e.g. "the radius-r ball is a
finite map"). Choice-based extractions (`if h : ∃! … then some h.choose else none`) return `none`, never a default value.

## 1. Weights, steps, walk laws (design question 1)

`I` is a subset of ℤ² in the paper; the Lean `Step` is the inductive type with the same members,
which makes the KMSW step a plain `match` and `ν` a pointwise formula, and avoids a subtype with a
membership proof in every pattern match. `Step.vec_injective` and `Step.range_vec` (probe A1, proved)
identify it with (2.1). Walks: `ξ : ℤ → Step` is the sequence of increments, `ξ j = Z(j) - Z(j-1)`,
because the KMSW procedure depends only on increments (paper L697-698). `Zwalk ξ n` (with
`Zwalk ξ 0 = 0`) gives `L(n)`, `R(n)` for (2.7), (2.8), Lemma 4.3. The law is
`Measure.infinitePi (fun _ => ν)` (probe: `lawℤ`, `lawℕ`; `IsProbabilityMeasure ν` needs
`∑ ω < ∞`, which follows from (1.5) because `a^{2+η}+b^{2+η} ≥ 2`; this is S1-P1 and must be a
lemma of `Weights`, instance to be provided; in the probe it is a `sorry` instance in `Anchors`).
Choice `ω : ℕ+ → ℕ+ → ℝ≥0` keeps the paper's indices `a,b ≥ 1`; `tsum`s are taken in `ℝ≥0∞`
(no summability side conditions; (1.4) says the sums equal 1, (1.5) says the sum is `< ∞`).
`Weights.dual` (2.12) is elaborated: swapping arguments reindexes the sums via `Equiv.prodComm`;
`nuDual := ν.map Step.swap` is (2.13). Deviation from the paper: none; one convention: ν is a
`Measure` (sum of Diracs) rather than a `PMF`, so no proof is needed inside the definition.

Probe A1 (Rev 1, re-elaborated as a module in Rev 2; listing in §3 end).

## 2. Finite maps (design question 2)

**Carrier.** DLQG1's `DirectedMapWithMissing D` (`CombinatorialMap.lean:228`) already fits Defs 2.1/2.2:
`edgeInv`, `rot`, `missing` (a dart property, edge-invariant), `tail` (only present darts are
oriented, missing edges carry NO orientation, exactly Def 2.1), a marked `outer` dart (the external
face is the `faceSucc`-orbit), `IsPlanar` (connected and Euler characteristic 2), `IsAcyclic`,
`directedStep`, `numPresentEdges`, and the whole `MirrorMap` API (`mirror`, `mirror_faceSucc`,
`mirror_isAcyclic_iff`, …; closure checked: `CombinatorialMap` 1 module, `MirrorMap` 5 modules).
Face-degree free. Decision: **import and extend** (own isomorphism and statistics on top), because
the part that needs extension is small and the mirror API is exactly what Lemma 2.14 needs.
Why not `BipolarMapWithBoundaryBase`: it bundles `outerWord`, `leftPath`, `rightPath`,
`outerSplit : FourArcsWitness` as data, with ℓ, r as type parameters; its isomorphism
(`BipolarBoundaryBaseIso`) must preserve those ordered lists, and there is no face-type statistic.
For us ℓ and r are numbers computed from the external face, so a plain `Prop` suffices.

**Conventions encoded** (S1 conventions 1, 2): maps are connected plane multigraphs; an isomorphism
is a dart bijection commuting with `edgeInv` and `rot`, preserving `missing`, `tail`, and the
external face (`DIso.outer`; orientation preserving because `rot` is preserved, not inverted). Face
type of a face = `(#backward darts, #forward darts)` on its `faceSucc`-cycle (= `(a,b)`: left
boundary has `a` edges, S1 convention 2). `leftLen = ℓ` and `rightLen = r` count forward/backward
present darts of the external face. `IsBipolar` = no missing edges, planar, acyclic, unique source
and sink, both on the external face (`source_outer`, `sink_outer`: S1-P3(ii); this is the condition
that fixes the plane embedding). `faceCount M a b = f_{a,b}(M)` counts `faceSucc`-orbits that are not
the external one and have type `(a,b)`; no `Quotient.lift` is needed (existential over a
representative dart).

**Class types.** `Mnlr n ℓ r := Quotient (isoSetoid n ℓ r)` over
`{M : DirectedMapWithMissing (Fin (2*n)) // IsMnLR n ℓ r M}`; since there are no missing edges the
dart count is exactly `2n`, so the types are `Finite` (probe: `Finite (DirectedMapWithMissing (Fin N))`
via injection into `Perm × Perm × (Fin N → Bool)² × Fin N`, instance proved). `MLR ℓ r := Σ n, Mnlr n ℓ r`
is `Countable`. `weight ω : Mnlr n ℓ r → ℝ≥0` is a `Quotient.lift` (needs `weightRep_iso`: face types
are iso-invariant; sorry in the probe), `lawMn` (Def 1.3, (1.2)) and `lawMLR` (Def 2.17, (2.14), with
`c^{s(m)}`) are `C⁻¹ • Measure.sum (w • dirac)`. Hypothesis "C > 0" (footnote 4, P12) is a premise
of the consuming theorem, never a field; `IsProbabilityMeasure` of `lawMn` is a lemma under
`0 < C` (C < ∞ is automatic: finite type). Mirror: `Rep.mirror` via `DirectedMapWithMissing.mirror`
(probe: signature only); lemmas `weightRep ω.dual (mirror M) = weightRep ω M` (faces of the mirror
are the `edgeInv`-images of faces, so types swap) and `(mirror M).leftLen = M.rightLen`.

Bijection with the paper's `M_{n,ℓ,r}`: the Python oracle (`tools/ref/kmsw.py selftest`: Baxter counts
and brute-force enumeration for n ≤ 5) is evidence for the S1-P3 reading; the Lean predicate is a
literal transcription of it. This is an *interpretation of "planar map up to homeomorphism"* and is
listed as open question Q2.

The finite carrier code is in §5 (listing `FIN`).

## 3. KMSW procedure (design question 3)

Unchanged in substance from Rev 1 (state record, `stepEast`, `stepFace` with the S1-P4 placement,
`outerCycle`/`faceCycle`/`phi?`, relational `KIso`/`KReps`; matches `tools/ref/kmsw.py` on Fig. 3, two
hand walks and 40 random walks, edge by edge including `phi`). Rev 2 adds:
* `phiInv?` and `faceTypes` (B4), `wf` (B6), `presentFwd`, `dartVtx`, `leftNb`, `rightNb`,
  `isLeftOut`, `isRightOut`, `outDarts`, `leftOut`, `rightOut`, `uniqueOK` (B3);
* `stageN` (one-sided) and `stage` (D10).
**Fencing (B6).** `step` is total, but `edge`/`active`/`getD`/`headD` defaults are reached only on
states violating `wf`. The anchored objects are the `stage`s, all reachable; the fencing lemma is
`wf_step` (below): `wf init = true`, `wf s = true → wf (s.step t) = true`. Its proof is the
`Wf` induction of Rev 1 (cycles partition the darts: each step replaces the outer cycle and adds one
face cycle). Hence `phi?` is a bijection of `{d < 2|E|}` on reachable states and `KState.cls?`
(internal) is total.
**Induction plan** for planarity/acyclicity/Lemmas 2.7, 2.8: as in Rev 1 (Euler: each step changes
`V - E + F` by 0; acyclicity by a boundary-position potential; 2.7 and 2.8 by induction on `KState`).

Listing `KM` (steps, `KState`, `stageN`, `stage`, `faceTypes`, `wf`, leftmost/rightmost rule):

```lean
inductive Step
  | east
  | face (x y : ℕ)
  deriving DecidableEq, Repr
def Step.vec : Step → ℤ × ℤ
  | .east => (1, -1)
  | .face x y => (-(x : ℤ), (y : ℤ))
structure ERec where
  tail : ℕ
  head : ℕ
  missing : Bool
  deriving DecidableEq, Repr
structure KState where
  E : List ERec
  nv : ℕ
  UL : List ℕ
  UR : List ℕ
  LR : List ℕ
  LL : List ℕ
  faces : List (List ℕ × List ℕ)
  deriving Repr
namespace KState
def init : KState where
  E := [⟨0, 1, false⟩]
  nv := 2
  UL := [0]
  UR := []
  LR := [0]
  LL := []
  faces := []
def edge (s : KState) (e : ℕ) : ERec := s.E.getD e ⟨0, 0, false⟩
def active (s : KState) : ℕ := s.UL.getLast?.getD 0
def stepEast (s : KState) : KState :=
  match s.UR with
  | e :: UR' =>
    { s with E := s.E.set e { s.edge e with missing := false }, UL := s.UL ++ [e], UR := UR' }
  | [] =>
    let e := s.E.length
    { s with E := s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩], nv := s.nv + 1,
             UL := s.UL ++ [e], LR := s.LR ++ [e] }
def stepFace (s : KState) (x y : ℕ) : KState :=
  let k := s.UL.length
  let sU := min (k - 1) x
  let m := x - sU
  let consumed := s.UL.drop (k - 1 - sU)
  let told := (s.edge s.active).head
  let uOld := (s.edge (consumed.headD 0)).tail
  let chain : List ℕ := (List.range m).map (s.nv + ·) ++ [uOld]
  let nE := s.E.length
  let nEdges : List ℕ := (List.range m).map (nE + ·)
  let nRecs : List ERec := (List.range m).map fun i => ⟨chain.getD i 0, chain.getD (i + 1) 0, true⟩
  let sf := chain.headD 0
  let nv1 := s.nv + m
  let ls : List ℕ := [sf] ++ (List.range y).map (nv1 + ·) ++ [told]
  let lam := nE + m
  let lamRec : ERec := ⟨ls.getD 0 0, ls.getD 1 0, false⟩
  let mEdges : List ℕ := (List.range y).map (lam + 1 + ·)
  let mRecs : List ERec := (List.range y).map fun i => ⟨ls.getD (i + 1) 0, ls.getD (i + 2) 0, true⟩
  { E := s.E ++ nRecs ++ [lamRec] ++ mRecs
    nv := nv1 + y
    UL := s.UL.take (k - 1 - sU) ++ [lam]
    UR := mEdges ++ s.UR
    LR := s.LR
    LL := nEdges ++ s.LL
    faces := s.faces ++ [(nEdges ++ consumed, lam :: mEdges)] }
def step (s : KState) : Step → KState
  | .east => s.stepEast
  | .face x y => s.stepFace x y
def outerCycle (s : KState) : List ℕ :=
  s.UL.map (2 * ·) ++ s.UR.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1)) ++ (s.LL.reverse.map (2 * · + 1))
def faceCycle (rl : List ℕ × List ℕ) : List ℕ :=
  rl.1.map (2 * ·) ++ (rl.2.reverse.map (2 * · + 1))
def cycles (s : KState) : List (List ℕ) := s.outerCycle :: s.faces.map faceCycle
def phi? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + 1) % c.length)).head?)
def phiInv? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + c.length - 1) % c.length)).head?)
/-- Paper type `(y+1, x+1)` of the `i`-th recorded face = (#left edges, #right edges), counting
missing edges with the reference orientation (S1-P4); this, not the carrier `faceType`, is the face
type of a stage map with missing edges. -/
def faceTypes (s : KState) : List (ℕ × ℕ) := s.faces.map fun rl => (rl.2.length, rl.1.length)
/-! ### Well-formedness (B6) -/
/-- Decidable well-formedness: every edge id in the lists is `< |E|`, endpoints `< nv`, `UL` is
non-empty and ends with the active edge, `UL ∪ LR` edges are present, `UR ∪ LL` edges missing, and
the cycles are nodup, pairwise disjoint and cover exactly the darts `< 2|E|`. -/
def wf (s : KState) : Bool :=
  let nd := s.E.length
  let all := s.cycles.flatten
  decide (s.UL ≠ []) &&
  (s.UL ++ s.UR ++ s.LR ++ s.LL).all (· < nd) &&
  s.E.all (fun e => decide (e.tail < s.nv ∧ e.head < s.nv)) &&
  s.UL.all (fun e => !(s.edge e).missing) && s.LR.all (fun e => !(s.edge e).missing) &&
  s.UR.all (fun e => (s.edge e).missing) && s.LL.all (fun e => (s.edge e).missing) &&
  decide all.Nodup && decide (all.length = 2 * nd) && all.all (· < 2 * nd)
end KState
def runSteps (l : List Step) : KState := l.foldl KState.step KState.init
/-- one-sided run (D10 refactor): state after the first `k` steps of `ζ : ℕ → Step`
(`ζ i` is the `(i+1)`-st increment). -/
def stageN (ζ : ℕ → Step) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stageN ζ k).step (ζ k)
def stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : KState := stageN (fun i => ξ (a + i + 1)) k
namespace KState
def presentFwd (s : KState) (d : ℕ) : Bool :=
  d % 2 == 0 && (s.E[d / 2]?.map ERec.missing == some false)
def dartVtx (s : KState) (d : ℕ) : Option ℕ :=
  (s.E[d / 2]?).map fun e => if d % 2 == 0 then e.tail else e.head
def leftNb (s : KState) (d : ℕ) : Option ℕ := (s.phiInv? d).map (· ^^^ 1)
def rightNb (s : KState) (d : ℕ) : Option ℕ := s.phi? (d ^^^ 1)
/-- B3 rule: a present outgoing dart is leftmost iff the dart next to it on the left is NOT a
present outgoing dart.  Incoming present, MISSING, and the outer-face corner all count as extremal:
nothing is skipped. -/
def isLeftOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && (d ∈ s.outerCycle ||
    match s.leftNb d with | some n => n == d || !(s.presentFwd n) | none => true)
def isRightOut (s : KState) (d : ℕ) : Bool :=
  s.presentFwd d && ((d ^^^ 1) ∈ s.outerCycle ||
    match s.rightNb d with | some n => n == d || !(s.presentFwd n) | none => true)
def outDarts (s : KState) (v : ℕ) : List ℕ :=
  (List.range (2 * s.E.length)).filter fun d => s.presentFwd d && s.dartVtx d == some v
def leftOut (s : KState) (v : ℕ) : Option ℕ :=
  match (s.outDarts v).filter s.isLeftOut with | [d] => some (d / 2) | _ => none
def rightOut (s : KState) (v : ℕ) : Option ℕ :=
  match (s.outDarts v).filter s.isRightOut with | [d] => some (d / 2) | _ => none
def uniqueOK (s : KState) : Bool :=
  (List.range s.nv).all fun v => (s.outDarts v).isEmpty ||
    (((s.outDarts v).filter s.isLeftOut).length == 1 && ((s.outDarts v).filter s.isRightOut).length == 1)
end KState
```

Weights (unchanged from Rev 1):

```lean
noncomputable section
open MeasureTheory
structure Weights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  nonDiag : ∃ a b, a ≠ b ∧ ω a b ≠ 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ∞
namespace Weights
variable (W : Weights)
def c : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞))⁻¹
def nuMass : Step → ℝ≥0∞
  | .east => W.c
  | .face x y => W.c * (W.ω ⟨y + 1, by omega⟩ ⟨x + 1, by omega⟩ : ℝ≥0∞)
def nu : Measure Step := Measure.sum fun s => W.nuMass s • Measure.dirac s
/-- (2.12); the fields `sum_left`, `sum_right`, `moment` are `Equiv.prodComm` reindexings (Rev 1 probe proved them). -/
def dual : Weights where
  ω a b := W.ω b a
  η := W.η
  η_pos := W.η_pos
  nonDiag := by obtain ⟨a, b, h, h'⟩ := W.nonDiag; exact ⟨b, a, h.symm, h'⟩
  sum_left := sorry
  sum_right := sorry
  moment := sorry
end Weights
def lawZ (ν : Measure Step) [IsProbabilityMeasure ν] : Measure (ℤ → Step) := Measure.infinitePi fun _ => ν
def lawN (ν : Measure Step) [IsProbabilityMeasure ν] : Measure (ℕ → Step) := Measure.infinitePi fun _ => ν
def incr (ξ : ℤ → Step) (m n : ℤ) : ℤ × ℤ := ∑ k ∈ Finset.Ioc m n, (ξ k).vec
def Zwalk (ξ : ℤ → Step) (n : ℤ) : ℤ × ℤ := if 0 ≤ n then incr ξ 0 n else - incr ξ n 0
end
```

Busemann predicate and Thm 1.6 shape (Rev 1 plus `Thm16`, B2):

```lean
noncomputable section
def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact match X with
  | .ldp => if h : ∃ n : ℕ, DirectedDistances.ldp a b = ((n : ℕ∞) : WithBot ℕ∞) then some h.choose else none
  | .sdp => if h : ∃ n : ℕ, DirectedDistances.sdp a b = (n : ℕ∞) then some h.choose else none
section
variable {V : Type*} [Quiver V]
def Admissible (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in atTop, Nonempty (Quiver.Path (u k) (w j))
def IsBusemann (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible K u w → ∀ k k' : K, ∀ᶠ j in atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧
      U k' - U k = (m : ℤ) - n
def BusemannExists (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) : Prop :=
  (∃ w, Admissible K u w) ∧ ∃! U : K → ℤ, IsBusemann X K h0 u U
end
/-- Thm 1.6 shape: no defaults; for `k ≤ 0` this requires `xWest` to be `some` for every `i`. -/
def Thm16 (X : XDPKind) (ξ : ℤ → Step) : Prop :=
  ∃ u : ℤ → HalfPlane ξ 0, HasBoundarySeq ξ 0 u ∧ BusemannExists X Set.univ (Set.mem_univ 0) u
end
```

## 4. Infinite maps (design question 4)

Representation as in Rev 1: persistent ids, `HalfPlane ξ a` a quiver on ℕ, `Vtx ξ := Quot (Glue ξ)`
for the whole plane, `evLim` for eventual limits (`evLim_eq_some` proved). Rev 2 changes:
* **B2** `xWest` via `Nat.count` (listing `INF`); `xk` unchanged for `k ≥ 1`.
* **B3** Leftmost/rightmost outgoing edge at stage `k`: `KState.leftOut`/`rightOut` (§3); at the
  vertex that is endpoint `σ` of `λ_j` seen from start `a ≤ j`: `leftOutTime ξ a k j σ`
  (edge id turned into a TIME by `edgeTime`, so that starts `a ≠ a'` are comparable).
  Half plane `leftOutHalf := evLim_k`; whole plane `leftOutPlane ξ j σ := evLimBot_a (evLim_k …)`,
  the order of Def 2.9 (`m_{a,∞}` first, then `a → -∞`); `leftPathPlane` iterates. Numerics (probe
  `P2t`): on 4 seeds, for `a ∈ {-30,-60,-100}` and `k ∈ {150,250,400}` the leftmost outgoing time at
  `(0,false)` is the same (`0,1,0,1`), and the rightmost at `(0,false)` and `(5,false)` stabilises
  likewise; at `(0,true)` there is no outgoing edge in these windows (`none`: the head of `λ_0` has
  no outgoing edge by time 400, a legitimate `none`, not a defect). A first run with `k` smaller
  than `j - a` showed `none`, as expected (the edge `λ_j` does not exist yet).
  **Monotonicity lemma needed** (stated as `glue_mono`): vertex coincidence at start `a`
  persists for every `a' ≤ a` (vertices never merge, ids of old vertices embed; Lemma 2.7(3));
  with it the outer limit `a → -∞` is an eventually-constant family, and `leftOutPlane` equals
  the paper's leftmost edge once `ξ` is in the a.s. event of Lemma 2.13. Two further lemmas:
  (M1) `leftOut` is constant in `k` once the vertex has left the outer face (degree stabilises:
  Remark 2.10), (M2) the answer at start `a` equals the answer at start `a'` for `a' ≤ a` as soon as
  the vertex is interior in `m_{a,k}` (the local rotation is complete and `m_{a,k} ⊂ m_{a',k}`).
  `β_n^L, β_n^R, β_n` are the iterates (from `-∞`: the reversed construction, swapping tail/head).
* **D7** plane faces: `faceOfDart`, `faceTime`, `faceSideTime`, `faceLeftOf`, `faceRightOf`
  (double limit), `FaceAdjPlane`, `LeftFacesPlane`, `RightFacesPlane` for a set `P` of edge
  times. Lemma 2.13 (second part) then reads `M_{n,∞}`'s faces `= LeftFacesPlane ξ (β_n^L ∪ {n} ∪ β_n^R)`.
* **D10** quadrant map: `stageN`, `ulEntry`, `lrEntryN`, `edgeEnd`, `leftBdyVtx`, `rightBdyVtx`,
  `CutVertex` (Def 3.2: on both boundary vertex sequences).

Independent Python reference for B3 (`lr_ref.py`, run as `python3 -I lr_ref.py` from the repo
root; output `non-unique stages: 0`, `cone maps checked: 300`, and Fig. 3 vertices 3 and 9 give
leftmost darts 20, 30 (edges 10, 15) and rightmost darts 10, 26 (edges 5, 13)):

```python
import sys; sys.path.insert(0, 'tools/ref'); import kmsw
def left_right_out(st):
    D = 2 * len(st.E); phi = st.phi; inv = [0] * D
    for d, p in enumerate(phi): inv[p] = d
    outer = set(kmsw.outer_cycle(st.UL, st.UR, st.LR, st.LL))
    pf = lambda d: d % 2 == 0 and not st.E[d // 2][2]            # present forward dart
    vt = lambda d: st.E[d // 2][0] if d % 2 == 0 else st.E[d // 2][1]
    res = {}
    for v in range(st.nv):
        outs = [d for d in range(D) if pf(d) and vt(d) == v]
        if not outs: continue
        left = lambda d: inv[d] ^ 1; right = lambda d: phi[d ^ 1]  # neighbours at the vertex
        L = [d for d in outs if d in outer or left(d) == d or not pf(left(d))]
        R = [d for d in outs if (d ^ 1) in outer or right(d) == d or not pf(right(d))]
        res[v] = (L, R)
    return res          # asserted: len(L) == len(R) == 1 on 400 walks x 31 prefixes
# cone check: for walks with L>=0 throughout and R ending at its minimum, iterating the leftmost
# (rightmost) outgoing dart from vertex 0 gives exactly st.UL (st.LR): asserted on 300 cone maps.
```

Listing `INF` (infinite maps, boundary vertices, double limits, plane faces, quadrant map):

```lean
noncomputable section
def evLim {α : Type*} (f : ℕ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ k in atTop, f k = some c then some h.choose else none
theorem evLim_eq_some {α : Type*} {f : ℕ → Option α} {c : α} (h : ∀ᶠ k in atTop, f k = some c) :
    evLim f = some c := by
  classical
  have h' : ∃ c, ∀ᶠ k in atTop, f k = some c := ⟨c, h⟩
  unfold evLim
  obtain ⟨k, hk1, hk2⟩ := (h'.choose_spec.and h).exists
  have hc : h'.choose = c := Option.some.inj (hk1.symm.trans hk2)
  rw [dif_pos h', hc]
def evLimBot {α : Type*} (g : ℤ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ a in atBot, g a = some c then some h.choose else none
def lamId (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : ℕ := (stage ξ a k).active
def endId (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stage ξ a k
  let e := s.edge s.active
  if σ then e.head else e.tail
def HalfPlane (_ξ : ℤ → Step) (_a : ℤ) : Type := ℕ
instance (ξ : ℤ → Step) (a : ℤ) : Quiver (HalfPlane ξ a) where
  Hom v w := {k : ℕ // endId ξ a k false = v ∧ endId ξ a k true = w}
def Glue (ξ : ℤ → Step) (p q : ℤ × Bool) : Prop :=
  ∃ a : ℤ, a ≤ min p.1 q.1 ∧ endId ξ a (p.1 - a).toNat p.2 = endId ξ a (q.1 - a).toNat q.2
def Vtx (ξ : ℤ → Step) : Type := Quot (Glue ξ)
instance (ξ : ℤ → Step) : Quiver (Vtx ξ) where
  Hom v w := {j : ℤ // Quot.mk _ (j, false) = v ∧ Quot.mk _ (j, true) = w}
/-! ### Boundary vertices `x_k` (B2: no junk) -/
def lrEntry (ξ : ℤ → Step) (a : ℤ) (m : ℕ) : Option ℕ := evLim fun k => (stage ξ a k).LR[m]?
def westVtx (ξ : ℤ → Step) (a : ℤ) (i : ℕ) : Option ℕ :=
  match i with
  | 0 => some (endId ξ a 0 false)
  | i + 1 => (evLim fun k => (stage ξ a k).LL.reverse[i]?).bind fun e =>
      evLim fun k => (stage ξ a k).E[e]?.map ERec.tail
def HasOut (ξ : ℤ → Step) (a : ℤ) (v : ℕ) : Prop := ∃ k : ℕ, endId ξ a k false = v
def xEast (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Option ℕ :=
  (lrEntry ξ a (k - 1)).bind fun e => evLim fun j => (stage ξ a j).E[e]?.map ERec.head
def WestOut (ξ : ℤ → Step) (a : ℤ) (t : ℕ) : Prop := ∃ v, westVtx ξ a t = some v ∧ HasOut ξ a v
open scoped Classical in
/-- `x_{-i}` is the `i`-th (from 0) vertex of `WestOut`; `none` exactly when fewer than `i+1`
such vertices exist (no `Nat.nth` default: `Nat.count` pins the index). -/
def xWest (ξ : ℤ → Step) (a : ℤ) (i : ℕ) : Option ℕ := by
  exact if h : ∃ t, WestOut ξ a t ∧ Nat.count (WestOut ξ a) t = i then westVtx ξ a h.choose else none
def xk (ξ : ℤ → Step) (a : ℤ) (k : ℤ) : Option ℕ :=
  if 1 ≤ k then xEast ξ a k.toNat else xWest ξ a (-k).toNat
open scoped Classical in
/-- characterisation (so that Thm 1.6 for `k ≤ 0` can be stated with `isSome`):
`xWest ξ a i = some v` iff `v` is the vertex at the `i`-th index of `WestOut`. -/
theorem xWest_eq_some_iff (ξ : ℤ → Step) (a : ℤ) (i : ℕ) (v : ℕ) :
    xWest ξ a i = some v ↔
      ∃ t, WestOut ξ a t ∧ Nat.count (WestOut ξ a) t = i ∧ westVtx ξ a t = some v := by
  sorry
/-- Thm 1.6 for the whole sequence, written without defaults. -/
def HasBoundarySeq (ξ : ℤ → Step) (a : ℤ) (u : ℤ → HalfPlane ξ a) : Prop :=
  ∀ k, xk ξ a k = some (show ℕ from u k)
/-! ### Edge times and the double limit `a → -∞`, `k → ∞` (B3) -/
def edgeTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (e : ℕ) : Option ℤ :=
  ((List.range (k + 1)).find? fun i => lamId ξ a i == e).map fun i => a + i
/-- leftmost / rightmost outgoing edge, as a time, at the vertex that is endpoint `σ` of `λ_j`,
seen from the start `a ≤ j` after `k` steps -/
def leftOutTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (j : ℤ) (σ : Bool) : Option ℤ :=
  ((stage ξ a k).leftOut (endId ξ a (j - a).toNat σ)).bind (edgeTime ξ a k)
def rightOutTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (j : ℤ) (σ : Bool) : Option ℤ :=
  ((stage ξ a k).rightOut (endId ξ a (j - a).toNat σ)).bind (edgeTime ξ a k)
def leftOutHalf (ξ : ℤ → Step) (a : ℤ) (j : ℤ) (σ : Bool) : Option ℤ :=
  evLim fun k => leftOutTime ξ a k j σ
/-- whole-plane leftmost outgoing edge time at the vertex `[(j,σ)]`:
inner `k → ∞`, outer `a → -∞` (the order of Def 2.9: `m_{a,∞}` first, then `a → -∞`). -/
def leftOutPlane (ξ : ℤ → Step) (j : ℤ) (σ : Bool) : Option ℤ :=
  evLimBot fun a => if a ≤ j then leftOutHalf ξ a j σ else none
def rightOutPlane (ξ : ℤ → Step) (j : ℤ) (σ : Bool) : Option ℤ :=
  evLimBot fun a => if a ≤ j then evLim (fun k => rightOutTime ξ a k j σ) else none
/-- Monotonicity lemma needed for the double limit to be the paper's object (statement only):
vertex gluing seen at start `a` persists for all earlier starts (vertices are never merged and
ids of old vertices are embedded). -/
theorem glue_mono (ξ : ℤ → Step) (a a' : ℤ) (h : a' ≤ a) (j j' : ℤ) (hj : a ≤ j) (hj' : a ≤ j')
    (σ σ' : Bool) (h0 : endId ξ a (j - a).toNat σ = endId ξ a (j' - a).toNat σ') :
    endId ξ a' (j - a').toNat σ = endId ξ a' (j' - a').toNat σ' := by
  sorry
/-- the infinite leftmost path from `[(j,σ)]` as a sequence of edge times, step by step:
next vertex = head of the leftmost outgoing edge (`σ = true` endpoint of the edge at that time). -/
def leftPathPlane (ξ : ℤ → Step) : ℕ → ℤ × Bool → Option ℤ
  | 0, p => leftOutPlane ξ p.1 p.2
  | n + 1, p => (leftOutPlane ξ p.1 p.2).bind fun t => leftPathPlane ξ n (t, true)
/-! ### Faces of the whole plane (D7) -/
def faceOfDart (s : KState) (d : ℕ) : Option ℕ :=
  (s.faces.map KState.faceCycle).findIdx? (fun c => d ∈ c) |>.bind fun i => if i < s.faces.length then some i else none
def faceTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (i : ℕ) : Option ℤ :=
  ((stage ξ a k).faces[i]?.bind fun rl => rl.2.head?).bind (edgeTime ξ a k)
def faceSideTime (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (t : ℤ) (right : Bool) : Option ℤ :=
  let s := stage ξ a k
  (((List.range (k + 1)).find? fun (i : ℕ) => a + (i : ℤ) == t).bind fun (i : ℕ) =>
    (faceOfDart s (2 * lamId ξ a i + (if right then 1 else 0))).bind (faceTime ξ a k))
def faceLeftOf (ξ : ℤ → Step) (t : ℤ) : Option ℤ :=
  evLimBot fun a => if a ≤ t then evLim (fun k => faceSideTime ξ a k t false) else none
def faceRightOf (ξ : ℤ → Step) (t : ℤ) : Option ℤ :=
  evLimBot fun a => if a ≤ t then evLim (fun k => faceSideTime ξ a k t true) else none
def FaceAdjPlane (ξ : ℤ → Step) (P : Set ℤ) (j j' : ℤ) : Prop :=
  ∃ t, t ∉ P ∧ faceLeftOf ξ t = some j ∧ faceRightOf ξ t = some j'
def LeftFacesPlane (ξ : ℤ → Step) (P : Set ℤ) : Set ℤ :=
  {j | ∃ t ∈ P, ∃ j₀, faceLeftOf ξ t = some j₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) j₀ j}
def RightFacesPlane (ξ : ℤ → Step) (P : Set ℤ) : Set ℤ :=
  {j | ∃ t ∈ P, ∃ j₀, faceRightOf ξ t = some j₀ ∧
    Relation.ReflTransGen (fun x y => FaceAdjPlane ξ P x y ∨ FaceAdjPlane ξ P y x) j₀ j}
/-! ### Quadrant map (D10): one-sided stages `stageN ζ` -/
def ulEntry (ζ : ℕ → Step) (i : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).UL[i]?
def lrEntryN (ζ : ℕ → Step) (i : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LR[i]?
def edgeEnd (ζ : ℕ → Step) (e : ℕ) (σ : Bool) : Option ℕ :=
  evLim fun k => (stageN ζ k).E[e]?.map fun r => if σ then r.head else r.tail
def leftBdyVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some 0
  | i + 1 => (ulEntry ζ i).bind fun e => edgeEnd ζ e true
def rightBdyVtx (ζ : ℕ → Step) : ℕ → Option ℕ
  | 0 => some 0
  | i + 1 => (lrEntryN ζ i).bind fun e => edgeEnd ζ e true
/-- Def 3.2: `v` lies on both the left and the right boundary -/
def CutVertex (ζ : ℕ → Step) (v : ℕ) : Prop :=
  (∃ i, leftBdyVtx ζ i = some v) ∧ ∃ i, rightBdyVtx ζ i = some v
end
```

## 5. Sides of a path, universal class types, geodesics (design question 5; B4, B5)

Finite sides (`LeftFaces`, `RightFaces`, `SideDarts`, `IsRestriction`) as in Rev 1. Rev 2:
* universal class types `MAll := Σ n ℓ r, Mnlr n ℓ r` and `MapWM` (all maps with missing edges,
  `Σ N, DirectedMapWithMissing (Fin N)` modulo `DIso`), both `Countable` (proved), with `⊤`
  σ-algebras; bipolar finite pieces (`M^L, M^R`, bead `D`) live in `Option MAll`; `G_k, H_k` and
  finite pieces with missing edges in `Option MapWM`. Embedding `MAll → MapWM` (forget) is a lemma.
* `IsSSPath`, `IsXDPGeodesic` (Def 2.16: source-to-sink, extremal length), `IsLeftmostGeodesic`
  (every geodesic has all its darts in `SideDarts M P false`, the closed right side),
  `IsRightmostGeodesic`, `IsLeftPart` (relation, via `IsRestriction`), `leftPart?` by `∃!`-choice.
* **Lemmas required before sealing Lemma 2.19** (statements elaborated with `sorry`):
  (L1) `leftmostGeodesic_exists_unique`: for every `M : Rep n ℓ r` there is exactly one leftmost
  geodesic (existence by the left boundary being a source-sink path and finiteness; uniqueness:
  two leftmost geodesics are weakly right of each other, hence equal as edge sets, hence as
  lists); (L2) `leftPart_isSome`: the class of `M^L` exists and is unique (uses
  `IsRestriction` existence/uniqueness up to `DIso`, `DIso.faceSucc_comm`, planarity/bipolarity of the
  restriction); (L3) `geodLen?` is `some`; (L4) iso invariance of all of the above (so that they
  descend to `Mnlr`); (L5) cut/glue bijection and weight multiplicativity. With L1-L4,
  `M^L, M^R : Mnlr n ℓ r → Option MAll` are functions with `some` values; Lemma 2.19 is
  `IndepFun L R (cond (lawMLR) {m | geodLen m = some h})` for each `h` of positive probability.
* **Infinite sides (Q5)**: `M̊^{L,q}` is an infinite rooted submap with missing edges, i.e. a
  point of `LocalMap` (the flags `missing`/`tail` are already in `RFMap`): its radius-`r` ball is
  the stub ball of the stage map restricted (`IsRestriction`) to `SideDarts` of the geodesic prefix;
  extraction `localOfRel (fun r c => ∀ᶠ k, IsBallAtSub …)`, root the tail dart of the geodesic's first
  edge. `G_k, H_k` are finite and live in `Option MapWM`. Not elaborated beyond `IsRestriction`.

Listing `FIN` (finite carrier, universal class types, sides, geodesics):

```lean
noncomputable section
section fin
variable {N N' : ℕ}
/-- Isomorphism of finite directed maps with missing edges (Def 2.1). `outer` compares FACES
(the marked dart itself is irrelevant). -/
structure DIso (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N')) where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (M.edgeInv d) = M'.edgeInv (e d)
  rot : ∀ d, e (M.rot d) = M'.rot (e d)
  missing : ∀ d, M.missing d ↔ M'.missing (e d)
  tail : ∀ d, M.tail d ↔ M'.tail (e d)
  outer : M'.IsOuter (e M.outer)
theorem DIso.faceSucc_comm {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}
    (h : DIso M M') (d : Fin N) :
    h.e (M.toCombinatorialMap.faceSucc d) = M'.toCombinatorialMap.faceSucc (h.e d) := by
  sorry
/-- Face type of the face through `d` = (#backward darts, #forward darts) of its `faceSucc`-cycle.
CORRECT ONLY when the map has no missing edge (B4): `tail_missing` makes both darts of a missing
edge non-tail.  For stage maps use `KState.faceTypes`. -/
def faceType (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : ℕ × ℕ :=
  (Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ M.tail e},
   Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ M.tail e})
def faceCount (M : DirectedMapWithMissing (Fin N)) (a b : ℕ) : ℕ :=
  Nat.card {q : CombinatorialMap.FaceQuotient M.toCombinatorialMap //
    ∃ d, Quotient.mk _ d = q ∧ ¬ M.IsOuter d ∧ faceType M d = (a, b)}
def leftLen (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ M.tail e}
def rightLen (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ ¬ M.tail e}
abbrev VtxOf (M : DirectedMapWithMissing (Fin N)) :=
  CombinatorialMap.VertexQuotient M.toCombinatorialMap
def IsSourceV (M : DirectedMapWithMissing (Fin N)) (v : VtxOf M) : Prop := ¬ ∃ u, M.directedStep u v
def IsSinkV (M : DirectedMapWithMissing (Fin N)) (v : VtxOf M) : Prop := ¬ ∃ u, M.directedStep v u
structure IsBipolar (M : DirectedMapWithMissing (Fin N)) : Prop where
  noMissing : ∀ d, ¬ M.missing d
  planar : M.toCombinatorialMap.IsPlanar
  acyclic : M.IsAcyclic
  exists_source : ∃ v, IsSourceV M v ∧ ∀ w, IsSourceV M w → w = v
  exists_sink : ∃ v, IsSinkV M v ∧ ∀ w, IsSinkV M w → w = v
  source_outer : ∀ v, IsSourceV M v →
    ∃ d, M.IsOuter d ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v
  sink_outer : ∀ v, IsSinkV M v →
    ∃ d, M.IsOuter d ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v
def IsMnLR (n ℓ r : ℕ) (M : DirectedMapWithMissing (Fin (2 * n))) : Prop :=
  IsBipolar M ∧ leftLen M = ℓ ∧ rightLen M = r
def Rep (n ℓ r : ℕ) := {M : DirectedMapWithMissing (Fin (2 * n)) // IsMnLR n ℓ r M}
theorem DMap_finite (N : ℕ) : Finite (DirectedMapWithMissing (Fin N)) := by
  classical
  refine Finite.of_injective
    (fun M : DirectedMapWithMissing (Fin N) =>
      (M.edgeInv, M.rot, fun d => decide (M.missing d), fun d => decide (M.tail d), M.outer)) ?_
  rintro ⟨⟨e1, a1, b1, r1⟩, m1, mi1, t1, ti1, tm1, o1, mo1⟩
         ⟨⟨e2, a2, b2, r2⟩, m2, mi2, t2, ti2, tm2, o2, mo2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hm, ht, rfl⟩ := h
  have hm' : m1 = m2 := by funext d; have := congrFun hm d; simpa using this
  have ht' : t1 = t2 := by funext d; have := congrFun ht d; simpa using this
  subst hm' ht'
  rfl
theorem diso_equiv : Equivalence (fun (M M' : Σ N, DirectedMapWithMissing (Fin N)) => Nonempty (DIso M.2 M'.2)) := by
  sorry
def MapWM : Type := Quotient (⟨_, diso_equiv⟩ : Setoid (Σ N, DirectedMapWithMissing (Fin N)))
instance : Countable MapWM := by
  have : Countable (Σ N, DirectedMapWithMissing (Fin N)) := by
    refine @instCountableSigma _ _ _ fun N => ?_
    have := DMap_finite N
    exact Finite.to_countable
  unfold MapWM; infer_instance
theorem isoRep_equiv (n ℓ r : ℕ) :
    Equivalence (fun (M M' : Rep n ℓ r) => Nonempty (DIso M.1 M'.1)) := by sorry
def isoSetoid (n ℓ r : ℕ) : Setoid (Rep n ℓ r) := ⟨_, isoRep_equiv n ℓ r⟩
def Mnlr (n ℓ r : ℕ) := Quotient (isoSetoid n ℓ r)
instance (n ℓ r : ℕ) : Finite (Mnlr n ℓ r) := by
  have : Finite (DirectedMapWithMissing (Fin (2 * n))) := DMap_finite _
  have : Finite (Rep n ℓ r) := Subtype.finite
  exact Quotient.finite _
/-- the universal class type (B5): all finite bipolar classes `(n,ℓ,r,class)` -/
def MAll : Type := Σ n ℓ r : ℕ, Mnlr n ℓ r
instance : Countable MAll := by
  have : ∀ n ℓ r, Countable (Mnlr n ℓ r) := fun n ℓ r => Finite.to_countable
  unfold MAll; infer_instance
instance : MeasurableSpace MAll := ⊤
instance : MeasurableSpace (Option MAll) := ⊤
/-! ### sides, restriction, geodesics -/
variable (M : DirectedMapWithMissing (Fin N))
def IsDartPath (P : List (Fin N)) : Prop :=
  (∀ d ∈ P, ¬ M.missing d ∧ M.tail d) ∧ P.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d')
def pathVertex (d : Fin N) : VtxOf M := Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d
def IsSimplePath (P : List (Fin N)) : Prop :=
  IsDartPath M P ∧ (P.map (pathVertex M) ++ (P.getLast?.map (fun d => pathVertex M (M.edgeInv d))).toList).Nodup
abbrev Face := CombinatorialMap.FaceQuotient M.toCombinatorialMap
def faceOf (d : Fin N) : Face M := Quotient.mk _ d
def IsOuterFace (q : Face M) : Prop := ∃ d, faceOf M d = q ∧ M.IsOuter d
def FaceAdj (P : List (Fin N)) (q q' : Face M) : Prop :=
  ∃ d, faceOf M d = q ∧ faceOf M (M.edgeInv d) = q' ∧ ¬ IsOuterFace M q ∧ ¬ IsOuterFace M q' ∧
    d ∉ P ∧ M.edgeInv d ∉ P
def LeftFaces (P : List (Fin N)) : Set (Face M) :=
  {q | ¬ IsOuterFace M q ∧ ∃ d ∈ P, Relation.ReflTransGen (FaceAdj M P) (faceOf M d) q}
def RightFaces (P : List (Fin N)) : Set (Face M) :=
  {q | ¬ IsOuterFace M q ∧ ∃ d ∈ P, Relation.ReflTransGen (FaceAdj M P) (faceOf M (M.edgeInv d)) q}
/-- darts of the closed left (`true`) / right (`false`) side of `P`: path darts, both orientations,
and the darts bounding the side's faces (edge-closed). -/
def SideDarts (P : List (Fin N)) (left : Bool) : Set (Fin N) :=
  {d | d ∈ P ∨ M.edgeInv d ∈ P ∨
    ∃ q ∈ (if left then LeftFaces M P else RightFaces M P), ∃ d', faceOf M d' = q ∧ (d = d' ∨ d = M.edgeInv d')}
def IsRestriction {N'} (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin N) : Prop :=
  (∀ d, ι (M'.edgeInv d) = M.edgeInv (ι d)) ∧
  (∀ d, ∃ k, 0 < k ∧ M.rot^[k] (ι d) = ι (M'.rot d) ∧
      ∀ j, 0 < j → j < k → M.rot^[j] (ι d) ∉ Set.range ι) ∧
  (∀ d, M'.missing d ↔ M.missing (ι d)) ∧ (∀ d, M'.tail d ↔ M.tail (ι d))
inductive XDPKind | ldp | sdp
def IsSSPath (P : List (Fin N)) : Prop :=
  IsDartPath M P ∧ ∃ s t, IsSourceV M s ∧ IsSinkV M t ∧ P ≠ [] ∧
    (P.head?.map (pathVertex M)) = some s ∧ (P.getLast?.map (fun d => pathVertex M (M.edgeInv d))) = some t
/-- Def 2.16: XDP geodesic from source to sink (in an acyclic map every directed path is simple) -/
def IsXDPGeodesic (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsSSPath M P ∧ ∀ Q, IsSSPath M Q → match X with
    | .ldp => Q.length ≤ P.length
    | .sdp => P.length ≤ Q.length
def IsLeftmostGeodesic (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsXDPGeodesic M X P ∧ ∀ Q, IsXDPGeodesic M X Q → ∀ d ∈ Q, d ∈ SideDarts M P false
def IsRightmostGeodesic (X : XDPKind) (P : List (Fin N)) : Prop :=
  IsXDPGeodesic M X P ∧ ∀ Q, IsXDPGeodesic M X Q → ∀ d ∈ Q, d ∈ SideDarts M P true
/-- `x` is (the class of) `M^L` for the leftmost `X`-geodesic of `M` (Lemma 2.19) -/
def IsLeftPart (X : XDPKind) {n ℓ r : ℕ} (M : Rep n ℓ r) (x : MAll) : Prop :=
  ∃ P, IsLeftmostGeodesic M.1 X P ∧ ∃ (N' : ℕ) (M' : DirectedMapWithMissing (Fin N')) (ι : Fin N' ↪ Fin (2 * n)),
    IsRestriction M.1 M' ι ∧ Set.range ι = SideDarts M.1 P true ∧
    (∀ d ∈ P, ∃ d', ι d' = M.1.edgeInv d ∧ M'.IsOuter d') ∧
    ∃ (M'' : Rep x.1 x.2.1 x.2.2.1), x.2.2.2 = Quotient.mk (isoSetoid _ _ _) M'' ∧ Nonempty (DIso M''.1 M')
/-- `M^L` as a FUNCTION on classes, no fallback: `none` iff the class is not uniquely determined
(lemma `leftPart_isSome` shows this never happens) -/
def leftPart? (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Option MAll := by
  classical
  exact if h : ∃! x : MAll, ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ IsLeftPart X M x
    then some h.choose else none
end fin
/-- B5: lemmas to prove before Lemma 2.19 can be sealed -/
theorem leftmostGeodesic_exists_unique (X : XDPKind) {n ℓ r : ℕ} (M : Rep n ℓ r) :
    ∃! P, IsLeftmostGeodesic M.1 X P := sorry
theorem leftPart_isSome (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : (leftPart? X c).isSome := sorry
end
```

## 6. Map-valued random variables, laws, local topology (design question 6)

`LocalMap` (B1) is the compatible sequences of ball classes with NO `none`. Ball: radius-`r` STUB ball
of a rooted flagged map `A`: all darts at vertices of graph distance `≤ r` from the root vertex plus
the far ends of their edges (stubs: flags kept, `rot` = identity, edge pairing kept). It satisfies
`ball r (ball (r+1) A) = ball r A` (lemma) and, by the radius+1 ball, determines BG25 Def 3.8's ball
(vertices within `r`, edges between them, faces) and conversely, so the topology and convergence
are the same (audit Q6). Root = tail dart of the root edge. Compat in DLQG1's sense is
`LocalMap.compat` (needs `ballCls_iso`, `cls_eq_iff`: iso invariance of balls, a routine finite
argument). The BS space of rooted locally finite maps embeds as the points realised by maps;
laws of walk-built maps live on `LocalMap` through `lawOfPartial` (mass `0` where the extraction is
`none`, a proved null set), finite uniformly rooted maps through `LocalMap.ofRooted`.

How statements land (shapes; elaborated where noted): Prop 2.11: `∀ ℓ r (n : ℕ → ℕ), StrictMono n →
(∀ k, c₁ exp(-c₂ (n k)^α) ≤ P[E(n k,ℓ,r)]) → Tendsto (k ↦ μ_k) atTop (𝓝 μ)` in
`ProbabilityMeasure LocalMap`, `μ_k` the average over the tail darts of the edges of `lawMn` of
`lawOfPartial`-pushforwards of `ofRooted`, `μ = lawOfPartial (lawZ ν) (ballOfPlane · 0)`; plus the
existence of `ℓ r n c₁ c₂ α` and the independence of the limit from `(ℓ,r,n_k)`. Lemma 2.14:
`(lawOfPartial (lawZ ν) (ballOfPlane · 0)).map LocalMap.mirror = lawOfPartial (lawZ ν*) (ballOfPlane · 0)`
with `mirror` acting by `rot ↦ rot⁻¹` on `RFMap` (commutes with `ball`; measurability by
`measurable_of_localClass_comp_eq`). Prop 3.7, 4.1, Lemmas 4.5, 4.7: `IndepFun` on
`Option LocalMap` / `Option MAll` / `Option MapWM`-valued variables (`⊤`-measurable on the finite
side); the pair `(M̂, M̂′)` of Prop 4.1 is a pair of `Option LocalMap`.

Listing `LOC` (rooted flagged maps, stub balls, `LocalMap`, criterion, extraction):

```lean
noncomputable section
open Equiv
/-- Finite rooted flagged rotation system on an arbitrary finite dart type.  `tail d` marks the
tail dart of a PRESENT edge; `missing` flags both darts of a missing edge; `root` is a dart
(the TAIL dart of the root edge in all our uses). -/
structure RFMapOn (D : Type) [Fintype D] [DecidableEq D] where
  edgeInv : Perm D
  inv_invol : ∀ d, edgeInv (edgeInv d) = d
  inv_ne : ∀ d, edgeInv d ≠ d
  rot : Perm D
  missing : D → Bool
  tail : D → Bool
  root : D
abbrev RFMap (N : ℕ) := RFMapOn (Fin N)
section ball
variable {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D)
def Reach : ℕ → Set D
  | 0 => {d | A.rot.SameCycle A.root d}
  | r + 1 => Reach r ∪ {d | ∃ e ∈ Reach r, A.rot.SameCycle (A.edgeInv e) d}
theorem reach_rot (r : ℕ) (d : D) : d ∈ Reach A r ↔ A.rot d ∈ Reach A r := by
  induction r with
  | zero => simp [Reach, Equiv.Perm.sameCycle_apply_right]
  | succ r ih => simp [Reach, ih, Equiv.Perm.sameCycle_apply_right]
theorem reach_rot_symm (r : ℕ) (d : D) : d ∈ Reach A r ↔ A.rot.symm d ∈ Reach A r := by
  rw [reach_rot A r (A.rot.symm d)]; simp
theorem reach_root (r : ℕ) : A.root ∈ Reach A r := by
  induction r with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ r ih => exact Or.inl ih
/-- darts kept in the radius-`r` stub ball: all darts at vertices within distance `r`, plus the
far ends (stubs) of their edges.  Stubs keep their flags but have trivial rotation. -/
def Keep (r : ℕ) : Set D := Reach A r ∪ A.edgeInv '' Reach A r
theorem reach_sub_keep (r : ℕ) {d : D} (h : d ∈ Reach A r) : d ∈ Keep A r := Or.inl h
theorem inv_mem_keep (r : ℕ) {d : D} (h : d ∈ Keep A r) : A.edgeInv d ∈ Keep A r := by
  rcases h with h | ⟨e, he, rfl⟩
  · exact Or.inr ⟨d, h, rfl⟩
  · rw [A.inv_invol]; exact Or.inl he
open Classical in
def ballOn (r : ℕ) : RFMapOn {d // d ∈ Keep A r} where
  edgeInv := ⟨fun d => ⟨A.edgeInv d.1, inv_mem_keep A r d.2⟩, fun d => ⟨A.edgeInv d.1, inv_mem_keep A r d.2⟩,
    fun d => Subtype.ext (A.inv_invol _), fun d => Subtype.ext (A.inv_invol _)⟩
  inv_invol := fun d => Subtype.ext (A.inv_invol _)
  inv_ne := fun d h => A.inv_ne d.1 (congrArg Subtype.val h)
  rot := ⟨…⟩  -- bijection with inverse `rot⁻¹` on `Reach`, identity on stubs; 14 lines of proof elided in this listing, elaborated
  missing := fun d => A.missing d.1
  tail := fun d => A.tail d.1
  root := ⟨A.root, reach_sub_keep A r (reach_root A r)⟩
end ball
structure RFIso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (B : RFMapOn D') where
  e : D ≃ D'
  edgeInv : ∀ d, e (A.edgeInv d) = B.edgeInv (e d)
  rot : ∀ d, e (A.rot d) = B.rot (e d)
  missing : ∀ d, A.missing d = B.missing (e d)
  tail : ∀ d, A.tail d = B.tail (e d)
  root : e A.root = B.root
def RFIso.refl {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : RFIso A A where
  e := Equiv.refl D
  edgeInv _ := rfl
  rot _ := rfl
  missing _ := rfl
  tail _ := rfl
  root := rfl
def RFIso.symm {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) : RFIso B A where
  e := h.e.symm
  edgeInv d := by rw [Equiv.symm_apply_eq, h.edgeInv, Equiv.apply_symm_apply]
  rot d := by rw [Equiv.symm_apply_eq, h.rot, Equiv.apply_symm_apply]
  missing d := by rw [h.missing, Equiv.apply_symm_apply]
  tail d := by rw [h.tail, Equiv.apply_symm_apply]
  root := by rw [Equiv.symm_apply_eq, h.root]
def RFIso.trans {D D' D'' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype D''] [DecidableEq D''] {A : RFMapOn D} {B : RFMapOn D'} {C : RFMapOn D''}
    (h : RFIso A B) (h' : RFIso B C) : RFIso A C where
  e := h.e.trans h'.e
  edgeInv d := by simp [h.edgeInv, h'.edgeInv]
  rot d := by simp [h.rot, h'.rot]
  missing d := by simp [h.missing, h'.missing]
  tail d := by simp [h.tail, h'.tail]
  root := by simp [h.root, h'.root]
def RFMapOn.map {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (e : D ≃ D') : RFMapOn D' where
  edgeInv := Equiv.permCongr e A.edgeInv
  inv_invol d' := by simp [Equiv.permCongr_apply, A.inv_invol]
  inv_ne d' h := by
    apply A.inv_ne (e.symm d')
    simpa [Equiv.permCongr_apply] using congrArg e.symm h
  rot := Equiv.permCongr e A.rot
  missing d' := A.missing (e.symm d')
  tail d' := A.tail (e.symm d')
  root := e A.root
def RFMapOn.mapIso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (A : RFMapOn D) (e : D ≃ D') : RFIso A (A.map e) where
  e := e
  edgeInv d := by simp [RFMapOn.map, Equiv.permCongr_apply]
  rot d := by simp [RFMapOn.map, Equiv.permCongr_apply]
  missing d := by simp [RFMapOn.map]
  tail d := by simp [RFMapOn.map]
  root := rfl
def rfSetoid : Setoid (Σ N, RFMap N) where
  r A B := Nonempty (RFIso A.2 B.2)
  iseqv := ⟨fun A => ⟨RFIso.refl _⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩
def BallClass : Type := Quotient rfSetoid
instance : Countable BallClass := by
  have : Countable (Σ N, RFMap N) := by
    refine @instCountableSigma _ _ _ fun N => ?_
    have : Finite (RFMap N) := by
      refine Finite.of_injective
        (fun A : RFMap N => (A.edgeInv, A.rot, A.missing, A.tail, A.root)) ?_
      rintro ⟨a1, b1, c1, d1, e1, f1, g1⟩ ⟨a2, b2, c2, d2, e2, f2, g2⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    exact Finite.to_countable
  unfold BallClass; infer_instance
def RFMapOn.cls {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : BallClass :=
  Quotient.mk rfSetoid ⟨Fintype.card D, A.map (Fintype.equivFin D)⟩
open Classical in
def ballCls {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) (r : ℕ) : BallClass :=
  (ballOn A r).cls
/-- `x` is the radius-`r` ball of some representative of `y` (relational restriction: no
`Quotient.lift`, hence no proof obligation inside the definition) -/
def RestrictRel (r : ℕ) (x y : BallClass) : Prop :=
  ∃ (N : ℕ) (A : RFMap N), A.cls = y ∧ ballCls A r = x
theorem ballCls_iso {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} (h : RFIso A B) (r : ℕ) : ballCls A r = ballCls B r := by
  sorry
theorem cls_eq_iff {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    {A : RFMapOn D} {B : RFMapOn D'} : A.cls = B.cls ↔ Nonempty (RFIso A B) := by
  sorry
/-- Rooted locally finite maps: compatible sequences of finite balls (NO `none`, B1). -/
def LocalMap : Type := {c : ℕ → BallClass // ∀ r, RestrictRel r (c r) (c (r + 1))}
def LocalMap.ball (r : ℕ) (x : LocalMap) : BallClass := x.1 r
theorem LocalMap.compat (r : ℕ) (x y : LocalMap) (h : x.ball (r + 1) = y.ball (r + 1)) :
    x.ball r = y.ball r := by
  obtain ⟨N, A, hA, hx⟩ := x.2 r
  obtain ⟨M, B, hB, hy⟩ := y.2 r
  have hAB : A.cls = B.cls := by rw [hA, hB]; exact h
  obtain ⟨iso⟩ := cls_eq_iff.1 hAB
  show x.1 r = y.1 r
  rw [← hx, ← hy, ballCls_iso iso]
instance : TopologicalSpace LocalMap := localClassTopology (fun r x => LocalMap.ball r x)
instance : MeasurableSpace LocalMap := borel LocalMap
instance : BorelSpace LocalMap := ⟨rfl⟩
example {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {μs : ι → ProbabilityMeasure LocalMap}
    {μ : ProbabilityMeasure LocalMap} :
    Tendsto μs L (𝓝 μ) ↔ ∀ r (c : BallClass), Tendsto (fun i => μs i (LocalMap.ball r ⁻¹' {c})) L
      (𝓝 (μ (LocalMap.ball r ⁻¹' {c}))) :=
  tendsto_iff_localCylinder (fun r x => LocalMap.ball r x) LocalMap.compat
example {Ω : Type*} [MeasurableSpace Ω] (g : Ω → LocalMap) :
    Measurable g ↔ ∀ r (c : BallClass), MeasurableSet (g ⁻¹' (LocalMap.ball r ⁻¹' {c})) :=
  measurable_to_localClass_iff (fun r x => LocalMap.ball r x) LocalMap.compat g
/-! ### Extraction from stages (no fallback: `Option`) -/
def localOfRel (R : ℕ → BallClass → Prop) : Option LocalMap := by
  classical
  exact if h : ∃ x : LocalMap, ∀ r, R r (x.1 r) then some h.choose else none
abbrev KState.Dart (s : KState) := {d : ℕ // d < 2 * s.E.length}
structure KIsoRF {N : ℕ} (s : KState) (r0 : ℕ) (A : RFMap N) where
  e : Fin N ≃ s.Dart
  edgeInv : ∀ d, (e (A.edgeInv d)).1 = (e d).1 ^^^ 1
  phi : ∀ d, s.phi? (e d).1 = some (e (A.rot.symm (A.edgeInv d))).1
  missing : ∀ d, A.missing d = (s.E[(e d).1 / 2]?.map ERec.missing == some true)
  tail : ∀ d, A.tail d = s.presentFwd (e d).1
  root : (e A.root).1 = r0
def IsBallAt (r : ℕ) (s : KState) (r0 : ℕ) (c : BallClass) : Prop :=
  ∃ (N : ℕ) (A : RFMap N), Nonempty (KIsoRF s r0 A) ∧ ballCls A r = c
def ballOfHalf (ξ : ℤ → Step) (a : ℤ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ k in atTop, IsBallAt r (stage ξ a k) (2 * lamId ξ a 0) c
def ballOfPlane (ξ : ℤ → Step) (n : ℤ) : Option LocalMap :=
  localOfRel fun r c => ∀ᶠ a in atBot, ∀ᶠ k in atTop,
    IsBallAt r (stage ξ a k) (2 * lamId ξ a (n - a).toNat) c
def LocalMap.ofRooted {D : Type} [Fintype D] [DecidableEq D] (A : RFMapOn D) : Option LocalMap :=
  localOfRel fun r c => ballCls A r = c
def optMeasure : Option LocalMap → Measure LocalMap
  | none => 0
  | some x => Measure.dirac x
def lawOfPartial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Option LocalMap) :
    Measure LocalMap := μ.bind fun ω => optMeasure (f ω)
end
```

## 7. Paths, distances, geodesics (design question 7)

*Quiver.* Finite maps: DLQG1's `GeneralEndpointGeodesic.mapQuiver`, `IsXDPGeodesic` (generic, finite
acyclic `DirectedMapWithMissing`) or our own `Quiver` on the vertex orbits with present edges only
(Def 1.2, S1-P6(d)); infinite: `HalfPlane ξ a`, `Vtx ξ`. `ldp : WithBot ℕ∞`, `sdp : ℕ∞` (`⊥` = no
path, `⊤` for ldp = unbounded: S1-P5; DLQG1 `LongestDistance.lean` has `ldp_trichotomy`). Def 2.16
(finite leftmost/rightmost XDP geodesic): `IsXDPGeodesic` plus "every geodesic lies weakly right
(left)": expressed with sides, namely the geodesic `P'` has all its edges in `RightFaces ∪ P`'s dart
set (for leftmost `P`), equivalently contained in the submap bounded by `P` and the extreme paths
(the paper's own wording). Def 3.5 (infinite geodesic): `Quiver.Path`-prefix property for all `[a,b]`
on an infinite path `ℕ+ → edge`; leftmost = all other geodesics from `x` lie in `RightFaces`.

*Busemann predicate* (Def 1.5, deterministic, S1-P6; probe A7 compiled): `XDPKind`, `XDPKind.fin?`
(finite value or `none`; S1-P5 finiteness is forced), `Admissible`, `IsBusemann`, `BusemannExists`
with `U : K → ℤ` (not `ℤ → ℤ`, otherwise uniqueness fails outside `K`).

(listing `BUS`, end of §3)

*Statements.* Thm 1.6: `∀ X, ∀ᵐ ξ ∂lawℕ-restricted(ν), (∀ k, (xk ξ 0 k).isSome) ∧ BusemannExists X
Set.univ trivial (HalfPlane-quiver) (u := fun k => (xk ξ 0 k).getD 0)` with `u` read through `isSome`
(or, cleaner, `∃ u, (∀ k, xk ξ 0 k = some (u k)) ∧ BusemannExists …`). Thm 1.7 / Prop 1.8 (AUTO-8
convention of BGW26a): `∀ Xf : (ℤ → Step) → ℤ → ℤ`, Measurable (each `Xf · k`), `(∀ᵐ ξ, IsBusemann … (Xf ξ))` →
(i) `iIndepFun` of increments, (ii) `IdentDistrib`, (iii) pointwise bound a.s., (iv) `¬ ∃ c, ∀ᵐ …, Xf ξ 1 = c`.
This avoids choosing a measurable version inside the definition.

## 8. Quadrant map, cut vertices, beads (design question 8)

D10 refactor done (`stageN`, listing `INF`). The first bead `D` is the finite submap between `λ̂_0^-` and
the first later cut vertex `c` (Def 3.13 as a `Prop` on a class: bipolar, ≥ 1 edge, boundary paths
meet only at the poles); anchor candidate: `D := region` of faces reachable from the left of the
right-boundary segment `[λ̂_0^-, c]` without crossing either boundary segment (`FaceAdjPlane`-style
with barrier `P_L ∪ P_R`), lying in `Option MAll`. Lemma 3.14's proof identifies it with the stage map
`m_{0,T-1}`: a lemma, not a definition.

## 9. Proposed definition anchors (names; one declaration per file; `BipolarBusemann.*`)

Steps/walks: `Step`, `Step.vec`, `Weights`, `Weights.c`, `Weights.nuMass`, `Weights.nu`, `Weights.dual`,
`Step.swap`, `Weights.nuDual`, `lawZ`, `lawN`, `incr`, `Zwalk`.
Finite maps: `DIso`, `faceType`, `faceCount`, `leftLen`, `rightLen`, `IsSourceV`, `IsSinkV`, `IsBipolar`,
`IsMnLR`, `Rep`, `isoSetoid`, `Mnlr`, `weightRep`, `weight`, `lawMn`, `MLR`, `lawMLR`, `MAll`, `MapWM`,
`ConeWalk`, `coneEvent`.
KMSW: `ERec`, `KState`, `KState.init`, `stepEast`, `stepFace`, `KState.step`, `runSteps`, `stageN`, `stage`,
`outerCycle`, `faceCycle`, `phi?`, `phiInv?`, `faceTypes`, `KState.wf` (documented as the fencing predicate),
`KIso`, `KReps`, `presentFwd`, `dartVtx`, `leftNb`, `rightNb`, `isLeftOut`, `isRightOut`, `outDarts`,
`leftOut`, `rightOut`.
Infinite: `evLim`, `evLimBot`, `lamId`, `endId`, `HalfPlane` (+`Quiver`), `Glue`, `Vtx` (+`Quiver`), `lrEntry`,
`westVtx`, `HasOut`, `xEast`, `WestOut`, `xWest`, `xk`, `HasBoundarySeq`, `edgeTime`, `leftOutTime`,
`rightOutTime`, `leftOutHalf`, `leftOutPlane`, `rightOutPlane`, `leftPathPlane`, `faceOfDart`, `faceTime`,
`faceSideTime`, `faceLeftOf`, `faceRightOf`, `FaceAdjPlane`, `LeftFacesPlane`, `RightFacesPlane`, `ulEntry`,
`lrEntryN`, `edgeEnd`, `leftBdyVtx`, `rightBdyVtx`, `CutVertex`, `IsBead`, `firstBead`.
Sides (finite): `IsDartPath`, `IsSimplePath`, `FaceAdj`, `LeftFaces`, `RightFaces`, `SideDarts`,
`IsRestriction`, `IsSSPath`, `IsXDPGeodesic`, `IsLeftmostGeodesic`, `IsRightmostGeodesic`, `IsLeftPart`,
`IsRightPart`, `leftPart?`, `rightPart?`, `geodLen?`.
Local: `RFMapOn`, `RFMap`, `RFIso`, `RFMapOn.map`, `rfSetoid`, `BallClass`, `RFMapOn.cls`, `Reach`, `Keep`, `ballOn`,
`ballCls`, `RestrictRel`, `LocalMap`, `LocalMap.ball`, `KIsoRF`, `IsBallAt`, `localOfRel`, `ballOfHalf`,
`ballOfPlane`, `LocalMap.ofRooted`, `LocalMap.mirror`, `optMeasure`, `lawOfPartial`.
Paths: `XDPKind`, `XDPKind.fin?`, `Admissible`, `IsBusemann`, `BusemannExists`, `Thm16`,
`IsInfiniteGeodesic`, `IsLeftmostInfiniteGeodesic`.
Theorem-shaped anchors elaborated with `sorry`: `thm25`, `cor26` (Rev 1 text), `lemma27_UL`, `lemma28_init`,
`leftmostGeodesic_exists_unique`, `leftPart_isSome`, `xWest_eq_some_iff`, `glue_mono`, `ballCls_iso`, `cls_eq_iff`.

Statement-level theorems (listing `AX`):

```lean
noncomputable section
open MeasureTheory
structure KIso {N : ℕ} (s : KState) (M : DirectedMapWithMissing (Fin N)) where
  e : Fin N ≃ s.Dart
  edgeInv : ∀ d, (e (M.edgeInv d)).1 = (e d).1 ^^^ 1
  phi : ∀ d, s.phi? (e d).1 = some (e (M.toCombinatorialMap.faceSucc d)).1
  missing : ∀ d, M.missing d ↔ ((s.E[(e d).1 / 2]?).map ERec.missing = some true)
  tail : ∀ d, M.tail d ↔ s.presentFwd (e d).1 = true
  outer : (e M.outer).1 ∈ s.outerCycle
def KReps {n ℓ r : ℕ} (s : KState) (c : Mnlr n ℓ r) : Prop :=
  ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ Nonempty (KIso s M.1)
def partSum (w : List Step) (j : ℕ) : ℤ × ℤ := ((w.take j).map Step.vec).sum
def ConeWalk (n ℓ r : ℕ) : Type :=
  {w : List Step // w.length = n - 1 ∧ partSum w (n - 1) = ((ℓ : ℤ) - 1, -(r : ℤ) + 1) ∧
    ∀ j ≤ n - 1, 0 ≤ (partSum w j).1 ∧ -(r : ℤ) + 1 ≤ (partSum w j).2}
theorem thm25 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃ c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) := sorry
/-- Lemma 2.7(1), upper-left count -/
theorem lemma27_UL (ξ : ℤ → Step) (a : ℤ) (k : ℕ) :
    ((stage ξ a k).UL.length : ℤ) = (Zwalk ξ a).1 - (Finset.Icc a (a + k)).inf' ⟨a, by simp⟩ (fun j => (Zwalk ξ j).1) := sorry
/-- Lemma 2.19 (statement form, B5): on `MLR`-like countable spaces; `L, R` are functions into `Option MAll`.
`μ` is the law `lawMLR` transported to the disjoint union of `Mnlr`'s; conditional independence given |P|. -/
theorem wf_init : KState.init.wf = true := by decide
theorem wf_step (s : KState) (t : Step) (h : s.wf = true) : (s.step t).wf = true := sorry  -- B6 invariant
def geodLen? (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Option ℕ := by
  classical
  exact if h : ∃! m : ℕ, ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ ∃ P, IsXDPGeodesic M.1 X P ∧ P.length = m
    then some h.choose else none
end
```

## 10. Probe record (Rev 2)

All files are `module`s (`module`, `public import Mathlib` and DLQG1 modules, `@[expose] public section`
replaced by `noncomputable section` where definitions are noncomputable), run with
`cd ~/bipolar-busemann && lake env lean .lake/probes/spikeA/<F>.lean`; all deleted at the end.
* `R1` (steps, `KState`, `wf`, `faceTypes`, rules): ELABORATED; outputs: `faceTypes` on Fig. 3
  `[(1,5),(2,1),(2,1),(2,2),(2,2),(2,1),(2,1),(3,2)]`; `wf` true on Fig. 3, on 300 walks and on all
  26 prefixes of 300 walks; `uniqueOK` true on Fig. 3 and 400 walks × 31 prefixes; leftmost/rightmost at
  Fig. 3 vertices 3, 9: `(10,5)`, `(15,13)`. FIRST RUN FAILED: `uniqueOK` false at the initial state
  (degree-1 vertex: the left neighbour of `d` is `d`) and at `[face 0 1]` (two outgoing darts, the
  outer corner is the cut); fixed by the clauses `n == d` and `d ∈ outerCycle` (a rule WITHOUT the
  outer-corner clause is wrong; this is the audit's B3). Python reference `lr_ref.py`: agrees (12 seeds checksum,
  Fig. 3, 300 cone maps).
* `P2` (infinite maps): ELABORATED, `sorry` only in `xWest_eq_some_iff`, `glue_mono` (statements).
  `evLim_eq_some` proved. First run failed (`open … in` placed after a docstring; implicit `Decidable`
  for `Nat.count`; `i : ℤ` vs `ℕ` in `find?`); fixed. `P2t`: double-limit numerics reported in §4.
* `P34` (local maps): ELABORATED; `sorry` only in `ballCls_iso`, `cls_eq_iff`. First run failed
  (`Fintype` of the subtype of kept darts: needed `open Classical in` before `ballCls`; `Reach` closure
  lemma induction; `root` membership needed `reach_root`); fixed. DLQG1 `tendsto_iff_localCylinder` and
  `measurable_to_localClass_iff` apply to `LocalMap`.
* `P5` (finite maps, universal classes, sides, geodesics): ELABORATED; `sorry` only in
  `DIso.faceSucc_comm`, `diso_equiv`, `isoRep_equiv`, `leftmostGeodesic_exists_unique`, `leftPart_isSome`.
  First run failed (a `▸` proof of `faceSucc_comm`; `Classical.epsilon` on an empty-able type, replaced
  by `∃ d'`); fixed.
* `Full` = `R1 + P2 + P34 + P5 + Weights + Busemann/Thm16 + statement theorems`: ELABORATED with the
  `sorry`s listed above plus `Weights.dual` fields (not re-proved in the listing), `thm25`, `lemma27_UL`.
* NOT elaborated: `IsBallAtSub` and `M̊`; `LocalMap.mirror`; `IsBead`/`firstBead`; `rightPart?`; Lemma 2.19 and
  Prop 2.11 statements; `ballCls (ballOn …) = ballCls …` (lemma); the claim `stage ξ a = stageN …` is `rfl`.

## 11. Open questions for the orchestrator

* **Q1** (AUTO) `Step` inductive. **Q3** (AUTO) walk-built `M_{0,∞}`; `x_k` from boundary lists.
  **Q4** (AUTO) combinatorial `mirror` for Lemma 2.14. **Q7** (AUTO) `0 < c ≤ 1`, `∑ω < ∞`.
* **Q2** (author) combinatorial finite maps, `source_outer`/`sink_outer`; `DIso.outer` compares faces.
* **Q5** classes with missing edges: `MapWM` as above; confirm that `G_k`, `H_k` need no face statistic.
* **Q6** stub-ball radius convention (distance `≤ r`, stubs for far ends) differs from BG25 Def 3.8 but
  generates the same topology (audit); confirm, or switch to BG25's balls (then `ballOn` keeps faces).
* **Q8** non-vacuity of `Weights` (triangulation weights) and `IsProbabilityMeasure W.nu`.
* **Q9** (new) Thm 1.6 for `k ≤ 0` asserts that `WestOut` is infinite a.s. (a statement the paper
  leaves implicit); the `isSome` form is the honest reading of "the boundary vertices `{x_k}_{k∈ℤ}`".
* **Q10** (new) `lawOfPartial` gives mass 0 on `none`: acceptable only because `none` is proved
  null in every use; alternatively state `AEMeasurable`/`isSome` a.s. as a premise-free conjunct.
* **Q11** (new) `faceType` is not extended to maps with missing edges: the weighted law
  (`lawMn`, `lawMLR`) is only on `Mnlr`; stage maps carry their own `faceTypes`.

## 12. Top risks

1. **Planar side-of-path lemmas** (L1-L5 above, S1-S8 of Rev 1): heaviest content; the relational
   `IsRestriction` and class-level lemmas L1/L2 are where an error in the definition would surface.
2. **Eventual limits.** Every infinite statement carries `isSome`; the double limit needs
   `glue_mono`, (M1), (M2), none proved yet; numerics support them on 4 walks only.
3. **KMSW/`KIso` bookkeeping and `wf_step`**: first thing every file needs; the leftmost rule's
   uniqueness (`uniqueOK`) must be a theorem (it is checked, not proved, on 12,400 stages).
4. **`LocalMap` extraction measurability**: each ball of `ballOfPlane` must be shown measurable
   (stopping-time argument), and `ballCls_iso`/`cls_eq_iff` proved.

