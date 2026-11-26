# Spike A': design of the proof of Thm 2.5 (KMSW bijection, general faces), Cor 2.6, Lemmas 2.7, 2.8, 2.18, 2.14-finite

Author: worker SA2. Status: design plus a tested Python oracle (`tools/ref/kmsw_inverse.py`). **No Lean was written**
(no probe was needed for the design; the only Lean-side facts used were read from `.lake` / DLQG1 sources and are marked
"read, not elaborated"). Conventions: those of `tools/ref/kmsw.py` and `review/plans/carriers.md` Rev 2 (`KState`, `KIso`,
`KReps`, `Mnlr`, `ConeWalk`, `thm25` as stated there). Source route: KMSW19 Thms 1-2 (paper's convention is its reflection,
S1 Q4); the construction below is KMSW19's "easternmost downward edge was the last edge adjoined", transcribed to the paper's
convention, with the extra bookkeeping (three cases, boundary lists) made explicit and tested.

## 0. Result in one screen

* The cone statement is not inductive, but its **prefix closure is**: for a cone walk (L >= 0 throughout) every prefix state has
  `LL = []` (no missing lower-left edges). So the induction class is the *one-sided* class **Q1** of marked maps
  (a bipolar map B with a marked vertex T on its left boundary path), not the full KMSW class with `LL`. (The full two-sided class Q
  is also tested and also works, Section 2; it is needed only if one wants KMSW19 Thm 1 itself, not for Thm 2.5.)
* Induction structure of surjectivity (and injectivity): strong induction on `P(M)` = number of present edges of `M ∈ Q1`:
  `peel : Q1 → Step × Q1` (defined from `φ`, the orientation flags and the four boundary lists only, so it commutes with `DIso`),
  with `glue M' t` (one forward step as map surgery) satisfying `glue (peel M).2 (peel M).1 ≅ M` and
  `peel (glue M' t) = (t, M')`. Peeling decides between three cases by LOCAL dart tests at the active edge `λ` (Section 3).
* Planarity of every stage by **Euler inequality**, not by tracking vertex rotation cycles: `χ ≤ 2` for connected maps is already in
  DLQG1 (`CombinatorialMapEulerBound.eulerChar_le_two_of_isConnected`, closure 3 modules / 1483 lines, read, not elaborated); so one needs
  only the *lower* bound `V ≥ nv` from "the vertex-id partition of darts is `σ`-invariant" (a local fact on face cycles),
  `F` explicit, `E` explicit. This removes the hardest part of the DLQG1 triangle development (`StageRotation`, `StageOuterWord*`: ~5k lines).
* The one genuinely non-local lemma is **FS (face shape)**: in a planar acyclic oriented map with unique source and sink every face has exactly
  two "extremal corners", i.e. is a forward run followed by a backward run, and the outer face (source and sink on it) is
  `UL`-run + `LR`-run. Proof by an Euler double count over corners (Section 5, packet K2). It is used to *start* the surjectivity induction
  (turn an arbitrary `M ∈ Rep n ℓ r` into a `Q1` object) and inside `peel`.

## 1. Oracle: what was run

`tools/ref/kmsw_inverse.py` (standard library only; imports `kmsw.py` read-only; peels on rotation systems `(φ, missing flags, UL, UR, LR, LL)`;
the inverse never reads stage ids, creation labels or the `faces` record). Command:

    cd ~/bipolar-busemann && python3 -I tools/ref/kmsw_inverse.py selftest --nmax 8 --qmax 7 --jobs 16     # 51 s, 32 cores

| test | content | result |
|---|---|---|
| T1 | `peel(step(M', t)) = (t, M')` up to isomorphism (canonical code incl. missing flags and active edge) on EVERY state of every general word (LL allowed, not only cone) with <= 5 steps coords <= 2 (111,110 states); <= 4 steps coords <= 3 (88,740 states); 400 random words 10-40 steps coords <= 5 (9,944 states) | PASS; cases 1a / 1b / 2 all exercised (e.g. 10,428 / 683 / 99,999) |
| T3 | `inverse_walk(forward(w)) = w` and `forward(inverse(M)) = M` on ALL cone walks, n = 1..8 (1, 2, 6, 22, 92, 422, 2074, 10754 = Baxter) | PASS |
| T4 | independent rotation-system enumeration (the kmsw.py brute force, all bipolar plane maps with n edges, source/sink on a chosen face), n = 1..5 (1, 2, 6, 22, 92 maps): the inverse of each map is a cone walk for its (ℓ, r), forward of it is the map, the walks are pairwise distinct | PASS |
| T5 | **intrinsic class Q** (no procedure involved): all markings `(T, sp)` of all bipolar maps with N edges (N <= 7; maps taken from the cone walks, complete by the Baxter count) satisfying the definition of Section 3 (P3 degree conditions + disjointness): every one peels to the initial state, `forward(inverse) = M` exactly; number of markings equals the number of walks whose state has N edges (missing included): N=1..7: 1, 2, 8, 35, 162, 794, 4086 | PASS, no failure |
| T5' | one-sided subclass Q1 (`LL = []`) vs one-sided words (`x <= |UL|-1`), N = 1..7: 1, 2, 7, 28, 123, 582, 2922 on both sides; recovered walks have L >= 0 | PASS (ad-hoc run, same script) |
| T6 | negative controls at N = 5: dropping (P3) gives 248 "markings" vs 162 words, with peel failures in all of: pendant test, case 1a with `|UL|=1`, `UR`-prefix of the face, LL-prefix of the face; dropping disjointness gives 279 vs 162 | PASS (conditions are needed) |

Not tested: n > 8 for cone walks, N > 7 for Q, and anything in Lean. Run time of T4 at n = 5 is the limit of the brute force (n = 6 would need 11! rotations x 12).

Dictionary used by the oracle (equal to kmsw.py): edge `e` has darts `2e` (forward, tail -> head) and `2e+1`; `φ(d)` = next dart of the face on the
LEFT of `d`; `σ = α φ^{-1}` has the vertices as cycles; external face = `fwd(UL) fwd(UR) bwd(rev LR) bwd(rev LL)`; missing edges = `UR ∪ LL`, all carrying
the reference orientation (west to east). In `carriers.md` terms: `faceSucc = rot⁻¹ * edgeInv`, so `φ = faceSucc`, `σ = rot⁻¹`-like (the oracle's `σ` is the inverse
rotation; vertex orbits are the same).

## 2. The class Q (intermediate objects)

Why not `DirectedMapWithMissing`: its missing edges carry no orientation (`tail` is false on both darts), but the peeling needs the reference orientation of
the missing edges (to read `y`, `m`, and to decide F's run structure). **Decision**: own structure `QMap` on an arbitrary finite dart type, transported to
`DirectedMapWithMissing (Fin N)` only at the very end for maps without missing edges (one transport lemma, Section 8, packet K7).

```lean
structure QMap (D : Type) [Fintype D] [DecidableEq D] where
  α : Equiv.Perm D            -- edge involution
  φ : Equiv.Perm D            -- face successor (= CombinatorialMap.faceSucc)
  fwd : D → Bool              -- total orientation: exactly one of d, α d is forward
  miss : D → Prop             -- α-invariant
  UL UR LR LL : List D        -- edges, each listed by its FORWARD dart
-- derived: tailV/headV : D → Vertex (σ-orbits), outdeg v, outerCycle := UL ++ UR ++ (rev LR).map α ++ (rev LL).map α
structure QMap.IsQ (M : QMap D) : Prop where     -- Q (two-sided)
  planar : M.toCombinatorialMap.IsPlanar         -- connected, χ = 2 (carrier definition)
  acyclic : no directed cycle
  pole : unique source u, unique sink tp (counting missing edges), both on the outer cycle
  outer : outerCycle is a φ-cycle; UL, LR ≠ []
  missing_iff : miss d ↔ edge of d ∈ UR ∪ LL; UL ∪ LR ∪ UR ∪ LL pairwise disjoint as edge sets
  paths : UL, UR, LR, LL are directed paths, UL·UR and LL·LR are the two outer paths from u to tp (T = end of UL, sp = end of LL)
  P3_UR : every vertex of the UR-path other than tp has exactly one outgoing edge (the next UR edge)   -- "no present outgoing edge"
  P3_LL : every vertex of the LL-path other than u has exactly one incoming edge (the previous LL edge) -- "no present incoming edge"
def QMap.IsQ1 (M) := M.IsQ ∧ M.LL = []
def QMap.IsFinal (M) := M.IsQ ∧ M.UR = [] ∧ M.LL = []     -- = Rep: bipolar, no missing edges
```

`present M` = number of non-missing edges (`= |E| - |UR| - |LL|`). Non-vacuity (rule 3): `IsQ init`, and `IsQ M → IsQ (glue M t)` give
inhabitants; `IsFinal` is equivalent to `IsMnLR`-data (Section 8); T5 is the satisfiability evidence (4086 distinct inhabitants at N = 7).
(P3) is exactly Lemma 2.7(4) read in the completed map B (missing edges counted): vertices on `LL` have no incoming present edge, vertices on `UR` no
outgoing present edge; T6 shows it cannot be dropped.

## 3. peel and glue (the statements)

Notation: `λ := UL.last` (active edge), `T := head λ`, `s := tail λ`. Everything below is a function of `φ`, `fwd`, `UL...` only.

```lean
inductive PeelCase | pendant | missingize | face
def QMap.peelCase (M) : PeelCase :=
  if φ (2λ) = α (2λ) then .pendant               -- (a)  T has degree 1                      (KMSW19: east move, new top vertex)
  else if fwd (φ (α λ)) then .face               -- (c)  the face right of λ has source s    (KMSW19: m_{i,j})
  else .missingize                                -- (b)  s has exactly one outgoing edge     (KMSW19: east move onto a missing edge)
```
(In the oracle the tests were `deg T = 1`, `outdeg s = 1`, else; the dart tests above are equivalent by FS, Section 5, and are what Lean should use;
the oracle checks `outdeg` form, so equivalence of the two forms is lemma `peelCase_iff` of packet K4 and is itself covered by T1/T3 only through the outdeg form.)

* (a) `peel`: delete `λ` and `T`; `UL := UL[:-1]`, `LR := LR[:-1]`; `UR` is empty. Step `east`.
* (b) `peel`: `miss λ := true`, `UL := UL[:-1]`, `UR := λ :: UR`; `φ` unchanged. Step `east`. (Needs `|UL| ≥ 2`: if `UL = [λ]` then `s = u` has degree 1 and
  the P3 hypothesis at `T` is violated (`T` would have two outgoing edges `LR[1]` and `UR[0]`); this is a lemma, T6 shows the failure without P3.)
* (c) `peel`: let `c = (α λ) :: φ(α λ) :: …` be the φ-cycle of `α λ`; its leading forward darts are `μ_1..μ_q` (`x := q-1`), its remaining backward darts (`y+1` of them, `y := #bwd - 1`) end with `α λ`, and the first `y` are
  exactly `α UR[y-1], …, α UR[0]`; the first `m` of the `μ`'s are `LL[:m]` (missing), the rest `consumed` are present. New data:
  `UL := UL[:-1] ++ consumed`, `UR := UR[y:]`, `LL := LL[m:]`; delete the edges `λ, UR[:y], LL[:m]` (and the vertices `head λ, head UR[0..y-2]`, `sf`-chain, which have degree 2
  by the corner argument of Section 5); the external cycle is rebuilt as `outerCycle` of the new lists. Step `face x y`.
  (`m > 0` forces `UL = [λ]`; in Q1, `m = 0` always.)

```lean
def QMap.peel (M : QMap D) (hQ : M.IsQ) (h : 2 ≤ M.present) : Σ D', Step × QMap D'    -- D' := subtype of kept darts (no Fin re-indexing)
theorem peel_isQ     : (M.peel).2.IsQ ∧ present decreases by 1; IsQ1 preserved
theorem glue_peel    : glue (peel M).2 (peel M).1 ≅ M                                       -- ≅ = QIso (dart bijection commuting with α φ fwd miss and the four lists)
theorem peel_glue    (M' : QMap D') (h : M'.IsQ) (t : Step) (ht : Admissible M' t) : IsQ (glue M' t) ∧ peel (glue M' t) ≅ (t, M')
theorem peel_iso     (e : QIso M N) : (peel M).1 = (peel N).1 ∧ QIso (peel M).2 (peel N).2   -- by construction: only φ, fwd, lists used
```
`Admissible M' t` := `t = east`, or `t = face x y` with `x ≤ |UL| - 1` (Q1; this is `L ≥ 0` of the walk) -- in two-sided Q: all `x,y`.
`glue M' east` = (pendant extension if `UR = []`, else make `UR[0]` present); `glue M' (face x y)` = add the face with right run `UL[-(x+1):]` and left run
`y` new missing edges + new active edge `λ` from `s` to the old top (exactly Def 2.3(2) with `m = 0`).
Dart types: `D' = {d // kept}`; `glue` uses `D ⊕ Fin (2(1+y))`; `QIso` absorbs reindexing, so no `Fin` arithmetic occurs inside the induction.

## 4. Forward direction (answers question 1)

Define `kmap : KState → QMap (Dart s)` (the dart type of `KIso`, `s.Dart`, ids `< 2|E|`; `φ := s.phi?`, `fwd d := even`, `miss` from `E`, lists from `UL..`).
Invariant list along `KState.step` (all for states reached from `init` by steps satisfying Admissible; names are the Lean lemma names to be proved):

| id | invariant | how proved | where used |
|---|---|---|---|
| I1 `wf` | list-level wf of carriers.md B6 (cycles partition darts, ids in range, flags per list) | induction on `step`, case split east-a/east-b/face; pure list lemmas | everything; (a) |
| I2 vertex-class | `tail(φ d) = head d` for all `d` (stored ids: `dartVtx (φ d) = dartVtx (α d)`) | local: only the replaced outer cycle and the new face cycle change | planarity V-bound |
| I3 connected | `IsConnected` (`rot`/`edgeInv` reachability) | each step attaches new edges to existing vertices; reuse DLQG1 `IsConnected` API (read, not elaborated) | planarity |
| I4 counts | `nv - |E| + (1 + |faces|) = 2` | each step: `Δnv = m + y`, `ΔE = 1 + m + y`, `Δfaces = 1` (east 1b: `Δnv = ΔE = 1`, 1a: 0,0) | planarity |
| I5 `IsPlanar` | `χ = 2`: `χ ≥ nv - E + F = 2` by I2 (every vertex id class is a union of σ-orbits and non-empty, so `V ≥ nv`) and I4; `χ ≤ 2` by `eulerChar_le_two_of_isConnected` | I2-I4 + DLQG1 lemma (closure to be approved: `DLQG1Imports.lean` does not list it) | (b) |
| I6 acyclic | any directed path from `T_old` stays on the UR path (P3_UR) hence cannot reach `sf ∈ UL`; new edges go `sf -> T_old` | invariant: "out-reach set of a UR vertex is a subset of UR vertices"; part of I9 | (c) |
| I7 boundary lengths | Lemma 2.7(1): `|LL| = L(0)-min L`, `|LR| = R(0)-min R+1`, `|UL| = L(b)-min L+1`, `|UR| = R(b)-min R`; (2.7)(2) monotonicity of `LL`, `LR` (suffix/prefix); (4) sources/sinks | list-level induction in `b` (no maps!) | Lemma 2.7 anchors, (d), (f) |
| I8 ids | UL, LR, UR, LL vertex lists are `Nodup`; `tail(LR[0]) = tail(UL[0]) ↔ LL = []`, `head(UL[-1]) = head(LR[-1]) ↔ UR = []`, plus the creation-id decreasing property of 2.7(3) (needs the `a`-indexed family; see Section 7) | list-level | Lemma 2.8 |
| I9 `IsQ (kmap s)` | all of Section 2: poles, P3, disjointness, outer cycle, path structure | induction through `peel_glue` (the forward half): `IsQ M' → IsQ (glue M' t)`; then `kmap (s.step t) ≅ glue (kmap s) t` | (a)-(c), (f) |
| I10 faces | the non-outer φ-cycles are exactly `s.faces`, with types `(y+1, x+1)` | I1 + disjointness of the cycle list | (f), Cor 2.6 |
| I11 cone | for a `ConeWalk n ℓ r`: final state has `UR = LL = []`, `|UL| = ℓ`, `|LR| = r`, `|E| = n`, `present = n` | I7 at `a = 0`, `b = n-1` (`min L = 0`, `R(end) = min R = 1-r`) | (f) |

(d) = I7 and I8 (Lemma 2.7, 2.8) need **no** map structure: they are statements about `KState` lists; they should be separate packets (K0) so Lemma 2.7/2.8
anchors do not wait for planarity. (e) Lemma 2.8: `λ_s`, `λ_t` initial endpoints agree iff `|LL| = 0 ∧ |UL| = 1` in `m_{s,t}`, ids Nodup (I8) turns this into the (2.8) condition;
the reduction "consider the KMSW procedure of `Z|[s,t]`" is `stage ξ s = stageN (shift)`, proved by `rfl` in carriers.md.
(f) `coneClass : ConeWalk n ℓ r → Mnlr n ℓ r`: take the final state, `kmap` restricted to `Fin (2n)` by the equivalence `Dart s ≃ Fin (2n)` (`|E| = n`, no missing edges, `wf`
gives `2|E|` darts), `IsMnLR` from I5, I6, I9 (poles and `source_outer`/`sink_outer` read off `IsQ.pole`), `leftLen = |UL|`, `rightLen = |LR|` from the outer cycle.
Well-definedness: `KReps` is relational, so `coneClass` is `Classical.choose`-free: `thm25.1` only asserts `∃ c, KReps (runSteps w) c`, and the representative's class is unique
by `KIso` composition (`DIso` is closed under composition: `diso_equiv`).

## 5. The face-shape lemma FS (the only non-local ingredient)

Statement (for any `QMap`-style rotation system `(α, φ, fwd)` that is connected, `χ = 2`, with `fwd` acyclic and exactly one source `s` and one sink `t`):
(i) each non-pole vertex has exactly two switch corners (in-block then out-block around it); (ii) each face has exactly two extremal corners, so its φ-cycle is
one forward run and one backward run; (iii) poles have no switch corners; if a face contains both poles then its two extremal corners are the corners at `s` and `t`.

Proof (double count over corners; a corner is a dart `d`, sitting at `head d`, face of `d`): extremal-corner(d) := `(fwd d, fwd(φ d)) ∈ {(T,F), (F,T)}`, switch otherwise.
Per face: >= 2 extremal corners (no all-forward cycle by acyclicity; a cyclic 0/1 word has an even number of changes; an all-backward cycle is also a directed cycle). Per non-pole vertex:
>= 2 switches (has an in- and an out-edge since it is neither source nor sink). Pole: 0 switches. Sum over faces: `2F ≤ Σ_f ext(f) = Σ_v (deg v - sw v) ≤ 2E - 2(V-2) = 2F`
using `Σ_v deg = 2E` and `χ = 2`. All inequalities are equalities. (Oracle: the shape facts "F has `y+1` backward and `x+1` forward darts", "outer = fwd run then bwd run"
are asserted inside `peel` on every one of the 111k+ states and 4086 Q-markings; no assertion ever fired.)
Corollaries used by `peel`: (1) `λ` is pendant iff `φ(2λ) = 2λ+1`; else the face `F` of `α λ` is inner; (2) `φ(αλ)` forward iff `s` has a second outgoing edge: if `φ(αλ)` is backward the
corner at `s` is a switch, and on the other side of `λ` the outer corner at `s` between `UL[-2]` and `λ` is also a switch, so `λ` is a one-element out-block, i.e. `outdeg s = 1`
(a pole `s = u` has no switch corner, so `φ(αλ)` is forward); (3) the two corners of `F` are `s` (bottom) and the top `w`; the backward run is `y+1` long; its first `y` edges are `UR[0..y-1]`
because at `T` (outdegree <= 1 by P3_UR) the only possible backward dart before `αλ` is `α UR[0]`, and a vertex `v` with `outdeg = 1` on UR has the same dichotomy, so the run follows UR until the
first vertex where `φ^{-1}` is forward (the top); the internal vertices have degree 2 (the outer corner and the F corner are adjacent on both sides), so they can be deleted.
Size: ~700 lines (packet K2).

Start of the surjectivity induction: for `M ∈ Rep n ℓ r` (`IsBipolar`: planar, acyclic, poles on the outer face): by FS (iii) the outer φ-cycle is `fwd run (ℓ)` + `bwd run (r)`;
set `UL := fwd run`, `LR := rev(bwd run)`, `UR = LL = []`: `IsFinal`. (This is also the only place `source_outer`/`sink_outer` are used.)

## 6. Injectivity

Claim: `w ↦ coneClass w` injective. Proof: `peel (kmap (runSteps w)) = (last step, kmap (runSteps w.dropLast))` (`peel_glue`) and `peel_iso`: if `coneClass w ≅ coneClass w'` (`DIso`), then the
marked maps `kmap` are `QIso` (the marked data `UL, LR` are recovered from the outer face of the underlying map via FS(iii), hence preserved by `DIso`, which preserves faces, `tail` and `outer`); equal
walks by induction on length: `peel` returns equal last steps and `QIso` predecessors, which are `kmap` of the prefixes. Base: `n = 1`, init. Cone-ness of the prefix is not needed here.
Size: 400 lines once `peel_glue`, `peel_iso` exist (packet K6).
Oracle: T3 (inverse recovers the walk, 10754 maps at n = 8) and T4 (92 independent maps at n = 5 give 92 distinct walks).

## 7. Surjectivity (question 3): the induction in detail

Statement `Surj(P)`: for every `D` and `M : QMap D` with `IsQ1 M` and `present M = P`, there is a word `w` of length `P - 1` with `Admissible` steps such that
`Nonempty (QIso (kmap (runSteps w)) M)`.
* `P = 1`: `IsQ1 M` and `present = 1` force `M ≅ kmap init` (single edge; `UR = []` by disjointness: an edge in `UR` and in `LR` simultaneously is excluded, so no missing edge exists; T6
  without disjointness fails exactly with "nothing to peel").
* `P ≥ 2`: `(t, M') := peel M`; `IsQ1 M'` and `present M' = P-1` (`peel_isQ`); IH gives `w'`; `peel_glue`/`glue_peel` give `kmap (runSteps (w' ++ [t])) ≅ glue M' t ≅ M`.
  Admissibility of `t` is `x ≤ |UL'| - 1`, which holds because `consumed ⊂ UL'` (the right run of `F` is a present run ending at the top).
* Final: from `c : Mnlr n ℓ r` choose a representative, build `IsFinal` marked map (Section 5), apply `Surj(n)`, obtain `w`; the cone conditions on `w` come from I7/I11 read backwards:
  `UR = []` iff `R(end) = min R`, `LL = []` iff `min L = 0` (so L ≥ 0 at all times), `|UL| = ℓ` iff `L(end) = ℓ - 1`, `|LR| = r` iff `min R = 1-r`. Then `KReps (runSteps w) c` by `kmap ≅ M` and `QIso → KIso`.
  Uniqueness: Section 6.

What the induction runs over: **Q1 (resp. Q)**, never the cone class; intermediate maps are *not* bipolar maps in `Rep` (they have a missing chain `UR` and a marked `T`).
This is KMSW19's Theorem 1 restricted to one-sided states; the paper's cone statement is the case `UR = []` at the end.
Alternative considered and rejected: induction on `n` inside `Mnlr` (peel the last *face*, stay in no-missing-edge maps): the prefix of a cone walk is not a no-missing map (`UR ≠ []`
in general, e.g. Fig. 3 at `m10`: `#UR = 2`), so no such induction exists. Counting (injective + `|Mnlr| ≤ |ConeWalk|`) is unavailable (Baxter numbers are not in Mathlib).

Honest gaps/where the induction was NOT shown to close: **none found at oracle level** (T1, T3, T4, T5 all pass; T5 includes two-sided markings). Two places where the Lean proof is not
yet clear-cut (not oracle failures): (G1) `peel_isQ` for case (c) must show `P3` for `M'` at the new top `w` (it needs "the removed edges do not start at `w`", from `outdeg w ≤ 1`)
and *disjointness/path-ness* of the new lists after deleting a degree-2 chain; each is local but long. (G2) `QIso` vs `DIso` on maps that have only `φ, α, fwd` data: carriers.md's `DIso.outer`
compares faces; since `QMap` stores the lists, `QIso` must be derived from `DIso` using FS(iii) (the lists are determined by the outer face and `fwd`).

## 8. Cor 2.6, Lemma 2.18, weighted mirror symmetry (question 5)

Bridge to the carrier (packet K7): `IsFinal M ↔ ∃ M0 : DirectedMapWithMissing (Fin (2n)), IsMnLR n ℓ r M0 ∧ KIso…` (transport along `Fintype.equivFin`; `tail`, `missing = ⊥`, `rot` from `φ`,
`outer` := a dart of the outer cycle); `faceCount M0 a b = #{faces of kmap with type (a,b)}` by I10 and the φ-cycle count definition in `carriers.md` (`faceType` is correct since no missing edges).

**Cor 2.6.** For `w : ConeWalk n ℓ r` with image `c`: `∏_{j=1}^{n-1} ν(w_j) = c^{n-1} · ∏_{a,b} ω_{a,b}^{f_{a,b}(c)}`: `ν(east) = c` contributes one factor `c` per east step; `ν(-x,y) = c ω_{y+1,x+1}`; and
`#{j : w_j = (-x,y)} = f_{y+1,x+1}(c)` by I10 (faces ↔ non-east steps, type `(y+1,x+1)`), `n - 1 = #east + #face`.
Then `P[E(n,ℓ,r)] = Σ_{w ∈ ConeWalk} ∏ ν = c^{n-1} Σ_{c ∈ Mnlr} weight c = c^{n-1} C_{n,ℓ,r}` by the bijection (Thm 2.5), where `ConeWalk n ℓ r` must be shown a *finite* set
(partial sums in a box: `|x| ≤ ℓ + n`, `y ≤ n + r`; `Finite` via injection into `Fin (n-1) → Fin B × Fin B`, ~80 lines) and `E(n,ℓ,r)` is a finite union of cylinder events, so `P[E] = Σ P[cylinder]` by `Measure.infinitePi` on cylinders (`Measure.pi` marginal; the shape of `lawN` in carriers.md). The conditional-law statement is
`P[M_n = m | E] = weight m / C` = `P[Z = w | E]` (bijectivity again). Statement-level: `Cor26 : 0 < P E → law of (coneClass ∘ Z | E) = lawMn ∧ C = P E / c^{n-1}`.
Oracle for the numerics: `kmsw.py check_cor26` (exact rationals, `n ≤ 6`, 20 random Ω): pass (S1 / carriers.md); not re-run here.

**Lemma 2.18.** The set of stopped walks `Z|[0,τ_r - 1]` with `E(r)` is the disjoint union over `(n,ℓ)` of the cone walks of `E(n,ℓ,r)` (the stopping rule `τ_r` = first time `R = -r`
means the walk ends with a `(1,-1)` step at its minimum, which is exactly "the walk's last point is its running minimum of R" -- the cone condition for `R(end) = min R`; and `L ≥ 0` is `E(r)`).
Formal route: events on `ℕ → Step`: `E(r) = ⋃_{n,ℓ} {first n-1 coordinates form a cone walk ending at (ℓ-1,-r+1)} ∩ {step n = east}`; countable disjoint union; then (2.17) applied termwise
(the same product formula as Cor 2.6 with `s(m) = n`), sum over `Mr`. Packets: K8 (about 400 lines; the new content is the identification `E(r) = ⊔ E(n,ℓ,r)·{east}` and `P[E(r)] = Σ_m c^{s(m)} ∏ ω^f` in `ℝ≥0∞`, i.e. convergence is automatic since `P ≤ 1`).

**Weighted finite mirror symmetry (Lemma 2.14 finite input).** `C_{n,ℓ,r}(Ω) = C_{n,r,ℓ}(Ω*)` follows from the class-level mirror alone: `mirror : Mnlr n ℓ r ≃ Mnlr n r ℓ` (from DLQG1 `DirectedMapWithMissing.mirror`,
`mirror_faceSucc`, `mirror_isAcyclic_iff`, read) with `weightRep Ω* (mirror M) = weightRep Ω M` (faces of the mirror are the `edgeInv`-images of faces, so the
type `(a,b)` becomes `(b,a)`, and `ω*_{b,a} = ω_{a,b}`), `leftLen (mirror M) = rightLen M`, `IsBipolar (mirror M)` (source/sink swap roles: mirror keeps `tail` and inverts `rot`, so source/sink stay but left/right swap). Thm 2.5 is then used only to
pass to probabilities: `P_ν[E(n,ℓ,r)] = c^{n-1} C_{n,ℓ,r}(Ω) = c^{n-1} C_{n,r,ℓ}(Ω*) = P_{ν*}[E(n,r,ℓ)]` with the same `c` (`c Ω* = c Ω`, `Weights.dual`).
**Rejected alternative**: KMSW19's walk-level proof (time reversal + swap `(-x,y) ↦ (-y,x)`, 180-degree rotation): the oracle confirms it (`kmsw.py reversal_tests`) but a Lean proof needs the stage-reversal
map equivalence, i.e. a second structural induction. Oracle for the product identity and `P_ν[E(n,ℓ,r)] = P_{ν*}[E(n,r,ℓ)]`: `check_dual_probability` (not re-run).

## 9. Packets (Sonnet-sized; sizes are Lean line estimates, not measured)

Dependencies: K0 -> K1 -> K3 -> K4 -> K5 -> K6/K7; K2 independent of K1.

| id | content | statements (Lean-like) | est. lines | order |
|---|---|---|---|---|
| K0 | list-level forward invariants of `KState.step`: `wf_step` (B6), Lemma 2.7(1),(2),(4) for `stage`, nodup/id facts I8, `step` admissible cone facts (`L ≥ 0 ↔ x ≤ |UL|-1`) | `wf_step`, `lemma27_*`, `lemma28_iff` (needs `stage ξ a (b-a)` shift lemma) | 900 + 400 (2.8) | first, parallel |
| K1 | `QMap`, `QIso`, `outerCycle`, vertices as σ-orbits (`headV`, `tailV`, `outdeg` via `Nat.card`), `IsQ` (Section 2), `kmap`, `kmap (s.step t) ≅ glue (kmap s) t` | `QMap`, `IsQ`, `kmap_step` | 700 | after K0 |
| K2 | FS: switches/extremal corners double count (Section 5) and its corollaries (1)-(3) | `faceShape : IsPlanar → acyclic → poles → ∀ f, ext f = 2`; `outer_runs`; `peelCase_iff` | 800 | independent |
| K3 | planarity of `kmap`: I2-I5, import approval of `CombinatorialMapEulerBound`; `IsQ.planar` | `kmap_isPlanar` | 600 | after K1 |
| K4 | `glue` and `peel` definitions, `peel_glue` (forward half of I9: `IsQ (glue M t)`, acyclic/poles/P3/disjoint/paths) | `glue_isQ`, `peel_glue` | 1200 (3 cases x ~350) | after K1, K2 |
| K5 | `peel_isQ`, `glue_peel` (cases a, b, c; G1) | `peel_isQ`, `glue_peel` | 1300 | after K4 |
| K6 | `peel_iso`, injectivity, `Surj` induction | `thm25.2` uniqueness, `surj_Q1` | 700 | after K5 |
| K7 | transport QMap <-> `DirectedMapWithMissing (Fin 2n)`/`Rep`/`Mnlr`; `coneClass`; start of surjectivity via FS(iii); `thm25` assembly | `thm25`, `coneClass`, `isFinal_iff_isMnLR` | 900 | after K3, K6 |
| K8 | Cor 2.6 (finite set, product formula, law), Lemma 2.18, `P_ν[E] = c^{n-1} C`, mirror-weight lemma and the dual-probability corollary | `cor26`, `lemma218`, `mirror_weight`, `C_dual`, `PE_dual` | 1100 | after K7 (mirror part: independent of K7 except for class types) |

Total ~8500-9500 lines (compare DLQG1: 7.5k for surjectivity alone plus ~18k for the stage layer, triangles only). Files must be split to <= 1500 lines: K4, K5 each into three files by case.

## 10. Risks

1. **`peel_isQ` / `glue_peel` bookkeeping (K4/K5)**: three cases, each with vertex deletion and list surgery, all through subtype dart types. Most likely place for the schedule to slip; mitigated by the fact that
   each case is about 350 lines of list reasoning and the oracle's `_compact` is a direct model of the Lean `kept` subtype. Fallback: do only Q1 (no `LL`), which kills `m > 0` entirely.
2. **FS (K2)**: elementary but permutation-heavy (corner double counts with `Equiv.Perm` cycles, `Finset.sum` over faces/vertices as `Quotient` classes, Euler equality `χ = 2` as the only global input). If it resists, the fallback is to put "outer
   = fwd run + bwd run, every face bipolar-shaped" into `IsQ` and prove it forward by induction (it holds for every stage) while only the *start* of the surjectivity induction needs FS; the latter is exactly where
   `Rep` comes in, so FS cannot be avoided for `thm25.2`.
3. **Euler import**: `CombinatorialMapEulerBound` (3 modules, 1483 lines, closure measured with `clos.py`) is not in `DLQG1Imports.lean`; needs orchestrator approval. If refused, the lower-bound trick needs `χ ≤ 2` proved
   independently (the cycle-space dimension argument is ~800 lines in DLQG1).
4. **`QIso` vs `DIso` (G2)**: `DIso` has a marked outer dart compared via faces, and `QMap` carries lists; derived equivalence needs FS(iii) and uniqueness of the outer-face decomposition.
5. **Finiteness of `ConeWalk`** and the measure-theoretic side of Cor 2.6 (cylinder events of `infinitePi`) are routine but must not be forgotten: `Finite (ConeWalk n ℓ r)` is a hypothesis of every finite sum.
6. Not covered by the oracle: n > 8 (cone), Q beyond N = 7, general-face bounds of `x,y` (the alphabet is infinite; tests used coords <= 5).

## 11. Open questions

* **Q-A** approve `CombinatorialMapEulerBound` for `DLQG1Imports.lean` (Risk 3).
* **Q-B** orchestrator: confirm that Lemma 2.7(3) (decreasing `UL`/`UR` in `a`; needs the creation-id families `m_{a,b}` for different `a`) belongs to a separate packet (K0'), not to Thm 2.5; the
  Thm 2.5 proof does not use it. Lemma 2.7(1),(2),(4) and Lemma 2.8 (K0) use only one run per `(a,b)`.
* **Q-C** `thm25` as stated (carriers.md) quantifies `KReps` over `Mnlr` classes; the design above proves both clauses; the existence clause (1) is where `IsPlanar` etc. of the produced map is needed and the
  uniqueness clause (2) uses `peel`. If the author wants (1) alone for early downstream use, K3-K4's forward half suffices (no K2, K5).
* **Q-D** the paper's footnote 8 (reflection) is already built into kmsw.py and into `Def 2.3` as transcribed; the KMSW19 text is NOT used in Lean, only as the model of the argument (S1 Q4, as recommended).
