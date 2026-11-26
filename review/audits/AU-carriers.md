# AU-carriers: independent audit of `review/plans/carriers.md` (spike A)

Auditor: fresh Sonnet agent, 2026-11-26. Method: re-derived the semantics of every anchor of carriers.md §9 that
the brief names against PDF pp. 4-8, 10-13, 15-23 (Defs 1.3, 1.5, 2.1-2.3, 2.9, 2.16, 2.17; Thm 1.6-1.7, Prop 1.8,
Thm 2.5, Cor 2.6, Lemma 2.13, 2.14, 2.18, 2.19), `S1.md`, `S2.md` (P2, P3, P9, P10, Q1), `kmsw.py demo`, the DLQG1
sources (`CombinatorialMap.lean`, `MirrorMap.lean`, `LongestDistance.lean`, `BSLocalCriterion.lean`,
`BSLocalCylinderMeasurable.lean`) and BG25 Def 3.8 (`bg25.../tex/prelim.tex:211-222`). Probes (deleted at the end;
decisive text is quoted below) were `module` files importing the real DLQG1 `.olean`s.

## 1. Verdicts

| item | verdict | one line |
|---|---|---|
| D1 steps | ACCEPT | `Step.range_vec`, `vec_injective` re-elaborated as a `module`; matches (1.6)/(2.1). |
| D2 weights, walk laws | ACCEPT-WITH-FIX | statement forms match (1.3)-(1.8); `IsProbabilityMeasure W.nu` instance and a non-vacuity lemma (triangulation weights) must be proved, not sorried. |
| D3 finite-map carrier | ACCEPT-WITH-FIX | conventions are consistent (below); `faceType`/`faceCount` are WRONG on maps with missing edges; add a universal class type; `DIso` symm needs the outer-face conjugation proof. |
| D4 weights on maps | ACCEPT-WITH-FIX | `weightRep` literal (finprod, `0^0=1`); `lawMn`/`lawMLR` fine; add `0<C` => probability lemma, `C<∞` (Lemma 2.18) lemma; universal class type for `M^L, M^R, D`. |
| D5 KMSW state machine | ACCEPT-WITH-FIX | reproduces `kmsw.py demo` exactly (below); junk defaults (`getD`, `edge`, `active`) must be fenced by a proved `Wf` invariant and kept internal. |
| D6 infinite maps | ACCEPT-WITH-FIX (two blockers) | `stage/HalfPlane/Glue/Vtx/evLim` OK; `xWest` has a junk branch; the planned leftmost rule is wrong at boundary sources. |
| D7 sides, restriction | ACCEPT-WITH-FIX | finite part sound; infinite part (`faceLeftOf`, whole-plane rotation) unelaborated: cannot freeze Prop 4.1 / Lemma 4.5 / Def 4.6 on it yet. |
| D8 local topology | REJECT as written | the `LocalMap` compatibility condition forces `none` to propagate downward (junk point, finite-r/infinite-(r+1) unrepresentable). Fix below. |
| D9 distances, Busemann | ACCEPT | quantifiers match Def 1.5 and S1-P5/P6; probe elaborates. |
| D10 quadrant map | ACCEPT-WITH-FIX | `CutVertex` = literal Def 3.2; needs the `stageN` refactor and depends on the D6 fixes. |
| Q1 `Step` inductive | ACCEPT | AUTO-eligible. |
| Q2 combinatorial finite maps | ACCEPT-WITH-FIX | right reading (Euler char 2 + connected + source/sink on outer face); needs author eye; document that `outer` is a dart but only its face matters (`DIso.outer` ignores the dart). |
| Q3 walk-built `M_{0,∞}`, `x_k` from boundary lists | ACCEPT | the paper itself fixes the walk-built map (L1012-1015, Remark 2.12); Def 1.4 as part of Lemma 2.13. `x_k` agree a.s. by Lemma 2.13. |
| Q4 `mirror` for Lemma 2.14 | ACCEPT | `mirror` keeps `tail`, inverts `rot`, sends `outer` to `edgeInv outer`: exactly an orientation-reversing homeomorphism on classes; not a weakening. |
| Q5 class type with missing edges | ACCEPT-WITH-FIX | `Σ N, DirectedMapWithMissing (Fin N)` mod `DIso` is countable and right; but `M̊^{L,q}` (Lemma 4.5) is infinite, so it needs `LocalMap`-type carriers, not only this. |
| Q6 ball radius | ACCEPT-WITH-FIX | interleaved with BG25 Def 3.8 balls (argument below), same topology; fix the root to the TAIL dart; BG25 balls also carry faces (recoverable at radius+1). |
| Q7 `0<c≤1`, `∑ω<∞` | ACCEPT | `∑ω<∞` re-proved from `moment` (probe `sum_omega_lt_top`). |
| Q8 `Weights` fields | ACCEPT-WITH-FIX | fields match (1.3)-(1.5) literally; non-vacuity lemma required (hard rule 3). |

Per-anchor (§9) findings I derived myself: `evLim` ACCEPT; `Glue/Vtx` ACCEPT (evidence 3.2); `xEast` ACCEPT; `xWest` REJECT
(junk); `HalfPlane` ACCEPT as the quiver of present edges; `leftOutgoing/rightOutgoing` REJECT as planned; `LeftFaces/RightFaces`
finite ACCEPT, infinite pending; `IsRestriction` ACCEPT-WITH-FIX (uniqueness lemma, below); `Mnlr` ACCEPT; `weightRep` ACCEPT;
`LocalMap` REJECT; `BallClass` ACCEPT-WITH-FIX; `IsBusemann/BusemannExists` ACCEPT; `faceType/faceCount` ACCEPT-WITH-FIX.

## 2. Required fixes (blockers marked B)

**B1. `LocalMap` (D8).** Definition `{c : ℕ → Option BallClass // ∀ r, c r = (c (r+1)).map restrict}` forces
`c (r+1) = none → c r = none`. So `none` never records "radius r finite, radius r+1 infinite"; the only `none`-containing
points are the single junk point `fun _ => none`. Probe (compiled, module system):
```lean
theorem LocalMap.none_down (x : LocalMap) (r : ℕ) (h : x.ball (r+1) = none) : x.ball r = none := by
  have h2 := x.2 r; have h3 : x.1 (r+1) = none := h; rw [h3] at h2; exact h2
def LocalMap.allNone : LocalMap := ⟨fun _ => none, by intro r; rfl⟩        -- junk inhabitant
theorem LocalMap.no_mixed (x : LocalMap) : ¬ ((x.ball 1).isSome ∧ x.ball 2 = none) := ...
```
Consequences: a walk `ξ` with a vertex of infinite degree at distance 1 from the root has no point of `LocalMap`, so the
total function `ballOf ξ : LocalMap` needed to write "law of `(M_{-∞,∞},λ_0)` on `LocalMap`" (Prop 2.11, Lemma 2.14,
Prop 3.7) needs a fallback. The correct monotonicity (`c (r+1) = some y → c r = some (restrict y)`) violates
DLQG1's `hcompat : b (r+1) x = b (r+1) y → b r x = b r y` (both `none` at r+1, different at r), so
`tendsto_iff_localCylinder` / `measurable_to_localClass_iff` would not apply. Fix: `LocalMap := {c : ℕ → BallClass // ∀ r, c r = restrict r (c (r+1))}`
(locally finite maps only, no `none`; `hcompat` holds, criterion applies; probe below compiled for the `Option` version, the `BallClass`
version is strictly simpler). The statements are then about `ballOf : (ℤ → Step) → Option LocalMap` (or `∀ᵐ ξ, ∃ x, ∀ r, ball r ξ = x.ball r`
plus `Measure.map` of an `AEMeasurable` version); `none` there is the honest "not locally finite", whose null-ness is a proved lemma.
Also: `restrict` must be defined by BG25 Def 3.8 (below), root = initial vertex of the root edge, so `ofRooted` must root at the TAIL
dart of a uniform edge (not a uniform dart: a head dart roots at the wrong vertex; carriers.md says "uniform root dart").

**B2. `xWest` (D6).** `xWest ξ a i := westVtx ξ a (Nat.nth P i)`. `Nat.nth P i = 0` when `P` has fewer than `i+1` elements, so
`xWest ξ a i = westVtx ξ a 0 = x_0` off the a.s. event: a fallback value. Probe (compiled):
```lean
theorem xWest_junk (ξ : ℤ → Step) (a : ℤ) (i : ℕ)
    (h : ¬ Set.Infinite {t | ∃ v, westVtx ξ a t = some v ∧ HasOut ξ a v}) (hi : 0 < i)
    (hf : Nat.nth (fun t => ∃ v, westVtx ξ a t = some v ∧ HasOut ξ a v) i = 0) :
    xWest ξ a i = westVtx ξ a 0
```
(the hypothesis `hf` is satisfied when the set is finite of size ≤ i). Fix: `xWest ξ a i := if Set.Infinite P then westVtx.. (Nat.nth P i) else none`
is a case split; better: define it relationally, `IsXWest ξ a i v := ∃ t, westVtx ξ a t = some v ∧ HasOut ξ a v ∧ Nat.count P t = i ∧ P t`, so
no default exists. Likewise `xEast`'s `k-1` for `k=0` and `xk`'s `toNat` are guarded only by the `if 1 ≤ k` (fine).

**B3. Leftmost/rightmost outgoing dart (D6, Prop 1.8, `y_k`, `z_k`).** The planned rule "present outgoing dart whose left neighbour in σ,
skipping missing darts, is not a present outgoing dart" returns no dart at a boundary vertex with no incoming present edge (all of
`x_0`, `x_{-1}`, in fact all vertices of the lower-left chain that carry edges, which are sources by Lemma 2.7(4)). Probe: on the
Fig. 3 final stage (running the Lean `KState` of 3.1, `rot = edgeInv ∘ phi⁻¹`, orbits = vertices), the vertices with dart orbits
`[4,10,12,20,25]` (vertex 3: present out darts 10,12,20, missing darts 4,25) and `[24,26,30]` (vertex 9: out darts 26,30, missing 24)
have NO dart satisfying the rule in either orientation (3 of 15 vertices fail; the third is the degree-1 vertex 0, trivial). These are
exactly the vertices from which `β_0^V`, `β_{-1}^V` (Prop 1.8) start. The leftmost outgoing edge there is the present out dart adjacent
(not skipping) to the missing/external corner. Fix: do not skip missing darts; rule = "present outgoing dart whose σ-neighbour on the
left is a present incoming dart OR a missing dart OR the corner lies on `outerCycle`", and prove (as a lemma before sealing) that it is
unique for every vertex of every stage state with at least one present outgoing dart, and that the answer is eventually constant on the
a.s. event. The whole-plane double limit (`a → -∞` then `k → ∞`) for `β_n^L, β_n^R` (needed by Prop 4.1, Def 4.6, `M̂_{n,∞}`) is not
designed beyond a sentence; elaborate it before freezing anything that mentions `β_n`.

**B4. `faceType`/`faceCount` on maps with missing edges (D3).** In `DirectedMapWithMissing`, `tail_missing` makes BOTH darts of a
missing edge `¬tail`, so `faceType` counts every missing dart as a backward (left) dart. The paper's type `(y+1,x+1)` of a face with
missing edges uses the reference orientation (S1-P4), which the carrier cannot express. Probe (Lean `KState` of the Fig. 3 walk;
`(#¬tail, #tail)` over each inner face cycle vs the paper's `(y+1,x+1)`):
```
carrier faceType: [(4, 2), (2, 1), (2, 1), (2, 2), (3, 1), (2, 1), (2, 1), (3, 2)]
paper (y+1,x+1):  [(1, 5), (2, 1), (2, 1), (2, 2), (2, 2), (2, 1), (2, 1), (3, 2)]
```
The 1st and 5th faces (those with missing edges) differ. On `Mnlr` (no missing edges) the definition is correct. Fix: state in the
docstring and in a lemma that `faceType` is the paper's type only when `¬ ∃ d, M.missing d`; `faceCount`/`weightRep` are then used only on
bipolar maps; never use `faceType` for a stage map with missing edges (the type of `f_j` in a stage is recorded in the state, `faces`).

**B5. D7 restriction and sides.** (a) Before sealing Lemma 2.19: prove `∀ M ∈ M_{ℓ,r}, ∃! (leftmost XDP geodesic P)` (the paper says "it is
clear", S2-P9) and `∃! class (M^L)` for `IsLeftPart`; otherwise the random variables `M^L, M^R` need `Classical.choose` on a relation
(arbitrary witness) or an `Option`-valued extraction whose `none`-probability is not known to be 0 (statement could be read vacuously).
(b) `M^L ∈ M_{ℓ,h}` where `h = |P|` is random: Lemma 2.19 needs one class type independent of `h`, e.g.
`MAll := Σ n ℓ r, Mnlr n ℓ r` (countable, `⊤` σ-algebra), also for the bead `D` of Def 3.13 and `G_k, H_k` (via `RepM`). §9 only lists `MLR ℓ r`.
(c) Semantics checked and sound for finite bipolar `M` with `P` source-to-sink: faces left of a forward dart of `P` that are not the external
face, closed under crossing non-`P` edges, never the external face; each connected "pocket" between `P` and `UL` touches a `P`-edge (the
pocket is bounded by a `P`-segment), and a bridge on the outer face lies on every source-sink path so is in `P`; hence starting from ALL
`P`-darts is complete and `M^L` = darts bounding those faces plus darts of `P`. Vertices/edges ON `P` are included by that clause.

**B6. D5 fencing.** `KState.edge` (`getD ⟨0,0,false⟩`), `active` (`getD 0`), `stepFace` (`k-1`, `headD`, `getD`) have junk values on states
violating `Wf`. They are only applied to reachable states, but the anchor is `KState.step : KState → Step → KState` total. Required: `Wf`
(UL nonempty, ids < `E.length`, cycles partition `{d < 2|E|}`) proved invariant (the plan's step (i)) before sealing Thm 2.5; document in the
docstring that `step` is defined faithfully only on `Wf` states, and keep `KState.cls?` internal.

**Smaller:** `Weights` instance `IsProbabilityMeasure W.nu` (total mass `c(1+∑ω)=1`) must be proved (finiteness of `∑ω` re-proved here,
see 3.1); `IsOuter`'s dart `outer` in `DIso.symm` needs the face-conjugation lemma (provable: `faceSucc` commutes with `e`);
`HalfPlane` is a `def` over `ℕ`: it needs `@[expose]` and its own `Quiver` instance; `u k := (xk ..).getD 0` must NOT be used in Thm 1.6 (use the
`∃ u, ∀ k, xk ξ 0 k = some (u k)` form already proposed); Prop 2.11: the premise "ℓ, r, n_k as aforementioned" is the first part's output,
so write the convergence as `∀ ℓ r n, (the c₁,c₂,α bound for them) → Tendsto ...`; `MeasurableSpace` on `Mnlr`, `MLR` as `⊤` fine.

## 3. Evidence

### 3.1 Module-system probes (all in `.lake/probes/auC/`, run with `lake env lean`, deleted afterwards)

* `M1.lean` (`module`, `public import Mathlib.Probability.ProductMeasure`, `@[expose] public section`): `Step` (with `MeasurableSpace := ⊤`,
  `MeasurableSingletonClass`, `DiscreteMeasurableSpace`), `Step.vec`, `vec_injective`, `range_vec`, `Weights` (all fields),
  `Weights.c/nuMass/nu`, `Weights.dual` (all four fields PROVED, not sorried), `lawZ/lawN` (`Measure.infinitePi`), `incr`, `Zwalk`.
  ELABORATED. `M1b`: `sum_omega_lt_top` (`∑ω ≤ moment sum < ∞`, using `1 ≤ a^{2+η}`) PROVED; the total-mass identity needs
  `ENNReal.tsum_option` (not found in this Mathlib; use `tsum_option`/`Summable`) and was left as `sorry`: elaborated except there.
* `M2.lean` (`public import DirectedDistances.PlanarMap.CombinatorialMap`, `...MirrorMap`, Mathlib measure/finprod imports): `Finite (DirectedMapWithMissing (Fin N))`
  PROVED by injection into `Perm × Perm × (Fin N → Prop)² × Fin N`; `DIso`, `faceType`, `faceCount`, `leftLen`, `rightLen`, `VtxOf`, `IsBipolar`, `IsMnLR`, `Rep`,
  `DIso.refl` (proved) and `DIso.symm` (all fields proved except `outer`: sorry). ELABORATED (deprecation warnings only: `Measure.Dirac`, `Data.Finite.Prod`).
* `M3.lean` (`public import DirectedDistances.DirectedPath.LongestDistance`): `ERec`, `KState`, `init`, `edge`, `active`, `stepEast`, `stepFace`, `step`, `outerCycle`,
  `faceCycle`, `cycles`, `phi?`, `runSteps`. ELABORATED. `#eval` on the Fig. 3 walk reproduces `python3 -I tools/ref/kmsw.py demo "1,-1;-4,0;0,1;1,-1;0,1;-1,1;-1,1;0,1;1,-1;1,-1;1,-1;0,1;-1,2"` exactly:
  `sizes = (4,2,3,4)`, `UL=[15,16,19]`, `UR=[20,21,18,9]`, `LL=[12,2,3,4]`, the 22 edge records `(tail,head,missing)` and all 44 `phi` values. Vertex count from the orbits of
  `rot = edgeInv ∘ phi⁻¹` is 15 = `nv`; `V-E+F = 15-22+9 = 2`.
* `M3b/M3c` (extra `#eval`s, see B3/B4).
* `M4.lean` (`public import ...BSLocalCriterionSubspace`, `...BSLocalCylinderMeasurable`, `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`): `stage`, `endId`, `HalfPlane` + `Quiver` instance,
  `Glue`, `Vtx` + `Quiver` instance, `evLim` (+ PROVED `evLim_spec`: `(∀ᶠ k, f k = some c) → evLim f = some c`, so the `Classical.choose` is the unique eventual value, i.e. legitimate),
  `lrEntry`, `westVtx`, `HasOut`, `xEast`, `xWest`, `xk`, `XDPKind.fin?`, `Admissible`, `IsBusemann`, `BusemannExists`, a Thm 1.6 shape
  `∃ u : ℤ → HalfPlane ξ 0, (∀ k, xk ξ 0 k = some (u k)) ∧ BusemannExists X Set.univ _ u` (compiles; `ldp/sdp` apply to the `HalfPlane` quiver), `LocalMap` (design version) with
  `instance : TopologicalSpace LocalMap := DirectedDistances.Probability.localClassTopology ..`, `MeasurableSpace := borel`, `BorelSpace := ⟨rfl⟩`, and the `tendsto_iff_localCylinder`
  example. ALL ELABORATED as `module`s. No failure from `MeasurableSpace Step := ⊤`, the `Countable` derivations or `noncomputable` (inside `public section` + `@[expose]`); the only errors met were my own
  (wrong namespace `DirectedDistances.localClassTopology`; the real one is `DirectedDistances.Probability.localClassTopology`) and fixed. Nothing about the module system blocks the design.
  Not exercised: the `RFMap`/`BallClass` countability and `rfSetoid.iseqv` (plain-file spike result stands, untouched by the module system; the proof is a `Finite`-injection and `Quotient` instance).

### 3.2 Semantics derived (not trusted)

* **Face/orientation convention.** DLQG1: `faceSucc = rot⁻¹ * edgeInv`, orbit = face on the left of the dart. For KMSW, `faceCycle = fwd(right) ++ bwd(rev left)`: forward darts of the lower (right)
  boundary have the face above on their left, backward darts of the upper (left) boundary likewise; `faceType = (#¬tail, #tail) = (#backward, #forward) = (|left|, |right|) = (y+1,x+1)` agrees with
  `ν(-x,y) = c ω_{y+1,x+1}` (S1 conv. 2, 11). Outer: `fwd UL` (outer face above, on the left), `bwd rev LR`: `leftLen` = #forward outer darts = `#UL`, `rightLen` = #backward = `#LR`. `mirror` keeps `tail`, replaces
  `rot` by `rot⁻¹`, `outer` by `edgeInv outer`; `mirror_faceSucc: faceSucc' = edgeInv * faceSucc⁻¹ * edgeInv` sends faces to `edgeInv`-images of faces, `tail (edgeInv d) = ¬ tail d` swaps `(a,b)`, and
  `leftLen mirror = rightLen`. Consistent with `weightRep ω.dual (mirror M) = weightRep ω M`.
* **KReps well-defined.** Two `KIso`s of the same state give a `DIso` of the representatives (`edgeInv` and `faceSucc` are preserved, hence `rot = edgeInv ∘ faceSucc⁻¹`; outer lies in `outerCycle`, which is a full
  `phi?`-orbit on `Wf` states), so `KReps s c` determines `c`. `Rep n ℓ r` has `2n` darts since `edgeInv` is fixed-point free and there are no missing edges (`IsBipolar.noMissing`).
* **Glue/Vtx.** Whole-plane vertices are classes of endpoints of the edges `λ_j`, and every vertex of `M_{-∞,∞}` is such an endpoint, so `Vtx` has no phantom vertices. S2-P2 says the vertex map
  `m_{n,T} → m_{n',T}` is injective and well defined, so identifications seen from earlier start times add nothing for endpoints of `λ_j`, `j ≥ n`. Checked in Lean (`M4c`, 200 random walks,
  windows `[0,8]`, all 18×18 endpoint pairs, start times `a = 0, -6, -14`): `#(equal at a=0 but not at a=-6) = 0`, `#(equal at -6 but not at 0) = 0`, `#(-6 vs -14) = 0`. So `Glue` is monotone and independent of
  `a ≤ min`; it may be simplified to `a = min p.1 q.1` (the `∃ a` is harmless). Edge `λ_j` with `p.1 - a ≥ 0` is `endId ξ a (j-a)`: `stage ξ a k` consumes `ξ (a+1) .. ξ (a+k)` = `Z|[a,a+k]` increments, active edge `λ_{a+k}`. Correct.
* **`xEast`/`westVtx`.** `LR` only grows by append and `E[e].head/tail` never change, so the eventual values exist whenever the entry exists (a.s. by (2.10)); `LL.reverse[i]` stable (new LL edges are prepended); the east end
  of the lower-left chain is always vertex 0 = tail of `λ_a` (induction on `stepFace`: the chain ends at `uOld`, the tail of the first UL edge, which is the west end of the previous chain), so `westVtx` enumerates the paper's `β_0^L` vertices, and filtering by `HasOut` is S1-P8. `HasOut` counts all present edges (`λ_{a+k}`), including
  promoted missing edges. `xk` for `k ≥ 1`: `x_1 = head λ_0`, as in the paper (`λ_0` points from `x_0` to `x_1`).
* **`evLim`**: unique eventual value (`evLim_spec`, PROVED), `none` conflates "eventually none" and "no limit" (acceptable: `none` = paper object undefined).
* **IsBusemann.** per `(w, k, k')` the threshold `∀ᶠ j` (S1-P6(b)), finiteness enforced by `fin? = some`, `U : K → ℤ`, `U 0 = 0`, `Admissible` per `k ∈ K` eventual reachability, `Injective w`: all literal Def 1.5.
  `BusemannExists` = admissible sequence exists ∧ `∃!` such `U`. `K` an arbitrary `Set ℤ` containing 0 (superset of "sub-interval").
* **Cor 2.6 / Thm 2.5 shapes.** `ConeWalk` conditions match (2.3); `thm25`'s two conjuncts give existence of a class for every cone walk (inside `Rep n ℓ r`: bipolar with the right `ℓ, r`, `n` edges) and a unique cone walk per class, which
  with `KReps`' uniqueness of the class (above) is the bijection. `cor26` equals Cor 2.6 given `hpos` (`0 < C` follows).
* **Q6.** BG25 Def 3.8: ball = vertices at undirected distance ≤ r from the initial vertex of the root edge, edges with both endpoints inside, faces whose boundary vertices are all inside. The design's ball
  (edges with an endpoint at distance ≤ r-1, induced rotation) satisfies `design_r ⊆ BG25_r` and `BG25_{r-1} ⊆ design_r`, and each is determined by the other at the neighbouring radius (the face/hole distinction
  of BG25 is visible in the radius+1 induced ball: a non-face region inside a cycle contains a vertex adjacent to the cycle). Hence the same topology and the same convergence; Prop 2.11 and Lemma 2.14 only use convergence in law.

## 4. Statements that cannot be written on these carriers as designed

1. Any `LocalMap`-valued law (Prop 2.11, Lemma 2.14, Prop 3.7 (pair of rooted classes)): needs the B1 repair; otherwise a fallback (`allNone` junk) appears.
2. Prop 1.8 (`y_k, z_k`) and everything with `β_n^{L,R}` (Prop 4.1, Lemma 4.5, Def 4.6, 4.11, Lemma 4.7, 4.10): need the repaired leftmost rule (B3) and the whole-plane double limit, neither elaborated.
3. Thm 1.6 for `k ≤ 0`: needs the junk-free `xWest` (B2) (a.s. every `x_{-i}` exists; the a.s. proof is S1-Q5/Remark 2.4's "infinitely many" is not needed, only that infinitely many chain vertices carry an edge; this follows from (2.10) and Lemma 2.8).
4. Lemma 2.19: needs the existence/uniqueness lemma for the leftmost geodesic and `M^L` (B5a) and the universal class type (B5b). Without them the conditional independence must be phrased through `Classical.choose`.
5. Lemma 4.7 / `G_k, H_k` classes: need `RepM` (Q5), and `faceType` must not be used on them (B4).
6. Prop 2.11 root: uniform TAIL dart of a uniform edge (B1).
No statement needs an extra probabilistic premise beyond: `0 < C_{ℓ,r}` (Lemma 2.19, S2-P10) and `0 < ℙ[E(n,ℓ,r)]` (Cor 2.6), both literal in the paper.

## 5. Residual risks

* The planar side lemmas (S1-S8 of carriers.md §5) remain the heaviest content; the finite definitions are sound but unproved.
* `kmsw.py` agreement of the Lean state machine was re-checked on ONE walk (Fig. 3: lists, edges, `phi`) by me; the spike reports 40 random walks and 3 hand walks.
* I did not re-derive `Lemma 2.13`'s a.s. event nor the whole-plane limits; I accepted S2-P2/P3's evidence and my own 200-walk Glue check.
* `RFMap`/`BallClass.restrict`/`rfSetoid.iseqv`, `IsRestriction`, beads and `faceLeftOf` were not elaborated by me (design only).
