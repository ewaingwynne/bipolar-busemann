# Spike A: Lean carriers for maps, the KMSW procedure, infinite maps, local topology

Author: worker SA. Status: design, all key definitions elaborated in untracked probes (deleted; the
final text is in the code blocks below, excerpted: blank lines dropped, proofs that were elaborated
are elided where marked). Sources: PDF pages and `paper.txt` L80-1300, L1440-1620, L1905-2300,
L2405-2535, L2660-2725; `review/source-audit/S1.md`; `tools/ref/kmsw.py`; DLQG1 files named in
`review/M0-survey-maps.md`. Everything is in a namespace `BipolarBusemann.*` in the real files (probes
used `Probe`); module-system boilerplate (`module`, `public import`, `@[expose] public section`) is
omitted in the listings and was NOT exercised by the probes (they are plain files importing the
module-system DLQG1 `.olean`s). Probes were run as
`cd ~/bipolar-busemann && lake env lean .lake/probes/spikeA/<F>.lean`.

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
| D8 | local topology | `LocalMap := {c : ℕ → Option BallClass // compat}`; topology = DLQG1 `localClassTopology`; `BallClass` = iso classes of finite rooted flagged rotation systems; `none` = ball not finite | def anchors |
| D9 | distances | DLQG1 `ldp : WithBot ℕ∞`, `sdp : ℕ∞` on a `Quiver`; Busemann predicate deterministic with finiteness (`XDPKind.fin?`) | def anchors |
| D10 | quadrant map | `stage` of a one-sided step sequence `ℕ → Step`; cut vertices and the first bead from eventual boundary lists | def anchors |

Principle used everywhere: a carrier is either a total function with no junk branch, or an
`Option`/relation whose domain predicate IS the paper's side condition (e.g. "the radius-r ball is a
finite map"). No `if h then … else default` appears in a source-facing definition.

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

Probe A1 (compiled, no errors; two linter warnings):

```lean
inductive Step
  | east                    -- (1,-1)
  | face (x y : ℕ)          -- (-x, y)
  deriving DecidableEq
instance : MeasurableSpace Step := ⊤
instance : MeasurableSingletonClass Step := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace Step := ⟨fun _ => trivial⟩
def Step.vec : Step → ℤ × ℤ
  | .east => (1, -1)
  | .face x y => (-(x : ℤ), (y : ℤ))
theorem Step.vec_injective : Function.Injective Step.vec := by
  intro s t h
  cases s <;> cases t <;> simp [Step.vec, Prod.ext_iff] at h ⊢ <;> omega
theorem Step.range_vec : Set.range Step.vec =
    {v : ℤ × ℤ | v = (1, -1) ∨ (v.1 ≤ 0 ∧ 0 ≤ v.2)} := by
  ext v; constructor
  · rintro ⟨s, rfl⟩; cases s <;> simp [Step.vec]
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨.east, rfl⟩
    · exact ⟨.face (-v.1).toNat v.2.toNat, by simp [Step.vec, Prod.ext_iff]; omega⟩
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
noncomputable def c : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞))⁻¹
noncomputable def nuMass : Step → ℝ≥0∞
  | .east => W.c
  | .face x y => W.c * (W.ω ⟨y + 1, by omega⟩ ⟨x + 1, by omega⟩ : ℝ≥0∞)
noncomputable def nu : Measure Step := Measure.sum fun s => W.nuMass s • Measure.dirac s
def dual : Weights := { ω := fun a b => W.ω b a, η := W.η, η_pos := W.η_pos,
  nonDiag := _, sum_left := _, sum_right := _, moment := _ }
def Step.swap : Step → Step
  | .east => .east
  | .face x y => .face y x
noncomputable def nuDual : Measure Step := (W.nu).map Step.swap
end Weights
noncomputable def lawℤ (ν : Measure Step) [IsProbabilityMeasure ν] : Measure (ℤ → Step) :=
  Measure.infinitePi fun _ => ν
noncomputable def lawℕ (ν : Measure Step) [IsProbabilityMeasure ν] : Measure (ℕ → Step) :=
  Measure.infinitePi fun _ => ν
def incr (ξ : ℤ → Step) (m n : ℤ) : ℤ × ℤ :=
  ∑ k ∈ Finset.Ioc m n, (ξ k).vec
def Zwalk (ξ : ℤ → Step) (n : ℤ) : ℤ × ℤ :=
  if 0 ≤ n then incr ξ 0 n else - incr ξ n 0
```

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

Probe A2 (compiled; `sorry` only in `iseqv`, `weightRep_iso`, `mirrorRep`):

```lean
theorem DMap_finite (N : ℕ) : Finite (DirectedMapWithMissing (Fin N)) := by
  -- injection into Perm × Perm × (Fin N → Bool) × (Fin N → Bool) × Fin N (elaborated)
  sorry
/-- Isomorphism of finite directed maps with missing edges (Def 2.1): dart bijection commuting with
the rotation system, preserving missing flags and edge orientations, and the external face. -/
structure DIso {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N'))
    where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (M.edgeInv d) = M'.edgeInv (e d)
  rot : ∀ d, e (M.rot d) = M'.rot (e d)
  missing : ∀ d, M.missing d ↔ M'.missing (e d)
  tail : ∀ d, M.tail d ↔ M'.tail (e d)
  outer : M'.IsOuter (e M.outer)
noncomputable def faceType {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (d : Fin N) : ℕ × ℕ :=
  (Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ M.tail e},
   Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ M.tail e})
noncomputable def faceCount {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (a b : ℕ) : ℕ :=
  Nat.card {q : CombinatorialMap.FaceQuotient M.toCombinatorialMap //
    ∃ d, Quotient.mk _ d = q ∧ ¬ M.IsOuter d ∧ faceType M d = (a, b)}
noncomputable abbrev size {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ := M.numPresentEdges
/-- Outer-face dart counts: `ℓ` = #forward darts, `r` = #backward darts on the external face. -/
noncomputable def leftLen {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ M.tail e}
noncomputable def rightLen {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ ¬ M.tail e}
/-- Vertex of the map (rotation orbit). -/
abbrev VtxOf {N : ℕ} (M : DirectedMapWithMissing (Fin N)) := CombinatorialMap.VertexQuotient M.toCombinatorialMap
/-- Bipolar with source and sink on the external face (Def 1.1, S1-P3). -/
structure IsBipolar {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Prop where
  noMissing : ∀ d, ¬ M.missing d
  planar : M.toCombinatorialMap.IsPlanar
  acyclic : M.IsAcyclic
  exists_source : ∃ v : VtxOf M, (¬ ∃ u, M.directedStep u v) ∧ ∀ w, (¬ ∃ u, M.directedStep u w) → w = v
  exists_sink : ∃ v : VtxOf M, (¬ ∃ u, M.directedStep v u) ∧ ∀ w, (¬ ∃ u, M.directedStep w u) → w = v
  source_outer : ∀ v : VtxOf M, (¬ ∃ u, M.directedStep u v) →
    ∃ d, M.IsOuter d ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v
  sink_outer : ∀ v : VtxOf M, (¬ ∃ u, M.directedStep v u) →
    ∃ d, M.IsOuter d ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v
/-- The set `M_{n,ℓ,r}` of reps: darts `Fin (2n)`. -/
def IsMnLR (n ℓ r : ℕ) (M : DirectedMapWithMissing (Fin (2 * n))) : Prop :=
  IsBipolar M ∧ leftLen M = ℓ ∧ rightLen M = r
def Rep (n ℓ r : ℕ) := {M : DirectedMapWithMissing (Fin (2 * n)) // IsMnLR n ℓ r M}
def isoSetoid (n ℓ r : ℕ) : Setoid (Rep n ℓ r) where
  r M M' := Nonempty (DIso M.1 M'.1)
  iseqv := sorry
/-- `M_{n,ℓ,r}`: the isomorphism classes (S1 convention 1). -/
def Mnlr (n ℓ r : ℕ) := Quotient (isoSetoid n ℓ r)
instance (n ℓ r : ℕ) : Finite (Mnlr n ℓ r) := by
  have : Finite (DirectedMapWithMissing (Fin (2 * n))) := DMap_finite _
  have : Finite (Rep n ℓ r) := Subtype.finite
  exact Quotient.finite _
instance (n ℓ r : ℕ) : MeasurableSpace (Mnlr n ℓ r) := ⊤
/-- (1.2): `∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` literally (finprod; `0^0 = 1`). -/
noncomputable def weightRep (ω : ℕ+ → ℕ+ → ℝ≥0) {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℝ≥0 :=
  ∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M p.1 p.2
theorem weightRep_iso (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r} (M M' : Rep n ℓ r) (h : isoSetoid n ℓ r M M') :
    weightRep ω M.1 = weightRep ω M'.1 := sorry
noncomputable def weight (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r} : Mnlr n ℓ r → ℝ≥0 :=
  Quotient.lift (fun M => weightRep ω M.1) (fun _ _ h => weightRep_iso ω _ _ h)
/-- Def 1.3: law of `M_n` (normalization `C_{n,ℓ,r}`; a probability measure iff `0 < C < ∞`). -/
noncomputable def lawMn (ω : ℕ+ → ℕ+ → ℝ≥0) (n ℓ r : ℕ) : MeasureTheory.Measure (Mnlr n ℓ r) :=
  (∑' m : Mnlr n ℓ r, (weight ω m : ℝ≥0∞))⁻¹ • MeasureTheory.Measure.sum fun m : Mnlr n ℓ r => (weight ω m : ℝ≥0∞) • MeasureTheory.Measure.dirac m
/-- `M_{ℓ,r}` (Def 2.17): all sizes. -/
def MLR (ℓ r : ℕ) := Σ n : ℕ, Mnlr n ℓ r
instance (ℓ r : ℕ) : Countable (MLR ℓ r) := by
  have : ∀ n, Finite (Mnlr n ℓ r) := inferInstance
  unfold MLR; infer_instance
instance (ℓ r : ℕ) : MeasurableSpace (MLR ℓ r) := ⊤
noncomputable def weightLR (ω : ℕ+ → ℕ+ → ℝ≥0) {ℓ r} : MLR ℓ r → ℝ≥0∞ := fun m => (weight ω m.2 : ℝ≥0∞)
/-- Def 2.17 with `c^{s(m)}`. -/
noncomputable def lawMLR (ω : ℕ+ → ℕ+ → ℝ≥0) (c : ℝ≥0∞) (ℓ r : ℕ) : MeasureTheory.Measure (MLR ℓ r) :=
  (∑' m : MLR ℓ r, c ^ m.1 * weightLR ω m)⁻¹ •
    MeasureTheory.Measure.sum fun m : MLR ℓ r => (c ^ m.1 * weightLR ω m) • MeasureTheory.Measure.dirac m
/-- mirror on reps -/
def mirrorRep {n ℓ r} (M : Rep n ℓ r) : Rep n r ℓ := sorry
```

## 3. KMSW procedure (design question 3)

State `KState` = `E : List ERec` (tail vertex id, head vertex id, missing flag; the orientation
west to east is the reference orientation of S1-P4, kept also for missing edges), `nv`, the four
boundary lists `UL UR LR LL` (edge ids listed in direction of orientation; `UL` ends with the active
edge), and `faces : List (right boundary edges × left boundary edges)`. Edge ids and vertex ids are
creation counters, never reused or merged; edge `λ_j` of step `j` is `UL.getLast` after step `j`.

`stepEast` is Def 2.3(1): (a) the first element of `UR` (the missing edge east of `λ_{j-1}`) becomes
`λ_j`, flag cleared, appended to `UL`; (b) a new edge from the terminal vertex of `λ_{j-1}`, appended
to `UL` and `LR`. `stepFace x y` is Def 2.3(2) with the S1-P4 placement: `sU = min (#UL-1) x` edges
west of `λ_{j-1}` are used (`consumed`), `m = x - sU` new missing edges form a chain ending at the old
initial vertex of the westernmost used edge and are prepended to `LL`; the new face has right
boundary `newLL ++ consumed` and left boundary `λ_j :: newMissing` where the `y` new missing edges are
prepended to `UR`; `UL` is truncated to the part west of the used edges and `λ_j` appended. The face
type is `(y+1, x+1)`: `y+1` edges on the left boundary, `x+1` on the right (`sU+1+m = x+1`).

**Reading the map off the state.** The dart permutation is `phi? s d`: the successor of `d` on the
cycle containing it among `outerCycle` (`fwd UL ++ fwd UR ++ bwd (rev LR) ++ bwd (rev LL)`) and the
cycles `faceCycle` of the recorded faces (`fwd right ++ bwd (rev left)`); darts are `2e` (forward) and
`2e+1`. This is exactly the update rule of `tools/ref/kmsw.py` (overwrite the outer cycle and the new
face cycle). `phi?` is `Option`-valued so that no junk is invented; the invariant `Wf s` (the
cycles partition all darts, are nodup) makes it a bijection and is proved by induction (below). The
abstract map is attached relationally: `KIso s M` for `M : DirectedMapWithMissing (Fin N)` says the
dart bijection `Fin N ≃ {d < 2|E|}` commutes with `edgeInv` (xor 1), sends `faceSucc` to `phi?`,
and matches missing, tail (`2e` and present), and the outer dart lies in `outerCycle`. `KReps s c`
says `s` represents the class `c`. Because `KIso` is a relation, Thm 2.5 and Cor 2.6 are stated with
no proof inside a definition (anchors stay free of `sorry` in definition bodies). For map-valued
random variables the class is extracted by `Option`-valued choice (`KState.cls?`, internal).

**Verification against the reference model** (probe A3): Fig. 3 walk gives sizes
`(#LL,#LR,#UL,#UR) = (4,2,3,4)`, 22 edges, 15 vertices as in `kmsw.py demo`; two hand walks with
`x > #UL-1` and `y > 0`, and 40 pseudo-random walks of 14 steps (an LCG over a 12-letter alphabet
with coordinates ≤ 4) were compared with the Python model on `E` (tail, head, flag), `UL, UR, LR, LL`
and `phi` on every dart: **0 mismatches**.

**Induction plan (sketch only).**
(i) `Wf` invariant: `outerCycle` and the face cycles are pairwise disjoint, nodup, cover `{d < 2|E|}`;
each step replaces the outer cycle by a new one and adds one face cycle (a rotation of consumed
darts), a list identity. (ii) Euler: for the map read off by `KIso`, `V - E + F = 2` with `V = nv`
minus unattached vertices (none: every vertex id is an endpoint of an edge, even missing ones),
`E = |E|`, `F = 1 + |faces|`; each step adds either (1)(b): 1 edge + 1 vertex (`ΔV-ΔE=0`,
`ΔF=0`) or (1)(a): nothing, or (2): `x-s` chain edges + vertices, `1+y` edges and `y` vertices,
`ΔF=1` (so `ΔV-ΔE+ΔF=0`). Connectedness: every new edge is attached to an existing vertex. (iii)
Acyclicity: every directed (present) edge points from an older vertex to a newer one or inside the
same step from `sf` to `T`; the S1 evidence is `check_stage`, "acyclic including missing edges";
formal: a potential function `pos : vertex id → ℤ` (position along the boundary chain) strictly
increasing along present edges, or induction using Lemma 2.7(4). (iv) Lemma 2.7(1)-(4) and 2.8 are
induction statements on `KState` (`lemma27_UL` and `lemma28_init` below elaborate with `sorry`).

Probe A3 (kernel of the listing; compiled, outputs compared with Python as stated above):

```lean
/-- An edge record: tail vertex id, head vertex id (reference orientation west to east), missing flag. -/
structure ERec where
  tail : ℕ
  head : ℕ
  missing : Bool
  deriving DecidableEq, Repr
/-- State of the KMSW procedure (Def 2.3): `UL` ends with the active edge; boundary lists are
listed west to east (in the direction of the orientation).  `faces` records, for each non-external
face, its right boundary edges (west to east; new missing lower-left edges first) and its left
boundary edges (`λ_j` first, then the new missing edges). -/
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
/-- `(m_0, λ_0)`: one edge `0 → 1`. -/
def init : KState where
  E := [⟨0, 1, false⟩]
  nv := 2
  UL := [0]
  UR := []
  LR := [0]
  LL := []
  faces := []
def edge (s : KState) (e : ℕ) : ERec := s.E.getD e ⟨0, 0, false⟩
/-- the active edge `λ_j` (last edge of the upper-left boundary) -/
def active (s : KState) : ℕ := s.UL.getLast?.getD 0
/-- Step case (1) of Def 2.3: `(1,-1)`. -/
def stepEast (s : KState) : KState :=
  match s.UR with
  | e :: UR' =>   -- (1)(a): the missing edge east of λ_{j-1} becomes λ_j
    { s with E := s.E.set e { s.edge e with missing := false }, UL := s.UL ++ [e], UR := UR' }
  | [] =>         -- (1)(b): new edge hanging off the terminal vertex of λ_{j-1}
    let e := s.E.length
    { s with E := s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩], nv := s.nv + 1,
             UL := s.UL ++ [e], LR := s.LR ++ [e] }
/-- Step case (2) of Def 2.3: `(-x, y)`, with the S1-P4 placement of the new missing edges. -/
def stepFace (s : KState) (x y : ℕ) : KState :=
  let k := s.UL.length
  let sU := min (k - 1) x                       -- number of UL edges west of λ_{j-1} that are used
  let m := x - sU                               -- number of new missing lower-left edges
  let consumed := s.UL.drop (k - 1 - sU)        -- λ_{j-1} and the sU edges west of it
  let told := (s.edge s.active).head            -- terminal vertex of λ_{j-1}
  let uOld := (s.edge (consumed.headD 0)).tail  -- initial vertex of the westernmost used edge
  -- vertices of the lower-left chain, west to east: nv, …, nv+m-1, uOld
  let chain : List ℕ := (List.range m).map (s.nv + ·) ++ [uOld]
  let nE := s.E.length
  let nEdges : List ℕ := (List.range m).map (nE + ·)
  let nRecs : List ERec := (List.range m).map fun i => ⟨chain.getD i 0, chain.getD (i + 1) 0, true⟩
  let sf := chain.headD 0                       -- source of the new face
  let nv1 := s.nv + m
  -- left boundary vertices: sf, y new vertices, told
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
/-- Outer face cycle of darts (Def 2.2 / S1 convention 2). -/
def outerCycle (s : KState) : List ℕ :=
  s.UL.map (2 * ·) ++ s.UR.map (2 * ·) ++ (s.LR.reverse.map (2 * · + 1)) ++ (s.LL.reverse.map (2 * · + 1))
/-- Cycle of darts of the `i`-th inner face. -/
def faceCycle (rl : List ℕ × List ℕ) : List ℕ :=
  rl.1.map (2 * ·) ++ (rl.2.reverse.map (2 * · + 1))
def cycles (s : KState) : List (List ℕ) := s.outerCycle :: s.faces.map faceCycle
/-- Face successor on darts: next dart on the cycle containing `d` (no junk branch needed once the
invariant `d ∈ some cycle` holds; stated as an `Option`). -/
def phi? (s : KState) (d : ℕ) : Option ℕ :=
  (s.cycles.find? (fun c => d ∈ c)).bind (fun c => (c.drop ((c.idxOf d + 1) % c.length)).head?)
def sizes (s : KState) : ℕ × ℕ × ℕ × ℕ := (s.LL.length, s.LR.length, s.UL.length, s.UR.length)
end KState
def runSteps (l : List Step) : KState := l.foldl KState.step KState.init
```

## 4. Infinite maps (design question 4)

**Representation.** For `ξ : ℤ → Step` and a start time `a`, `stage ξ a k : KState` is the state after
steps `ξ (a+1) … ξ (a+k)` (probe A4). Ids persist along the run (never reused, never merged), so a
vertex or edge of `M_{a,j}` is the same object in `M_{a,j'}`, `j' ≥ j`; the increasing union of
Def 2.9 needs no quotient. Consequently:
* `M_{a,∞}` for finite `a` is `HalfPlane ξ a := ℕ` (vertex ids) with `Quiver` arrows
  `Hom v w := {k // endId ξ a k false = v ∧ endId ξ a k true = w}` (the present edges are exactly
  `λ_a, λ_{a+1}, …`, S1 convention 9 / paper L953-954). This works for EVERY `ξ` (pointwise, no
  hypothesis); degenerate walks give vertices of infinite degree, which the quiver does not mind.
  A directed path is a `Quiver.Path`; `ldp`/`sdp` of DLQG1 apply verbatim.
* `M_{-∞,∞}`: edges `ℤ` (the paper's own enumeration `λ_n`), faces `{j | ξ j ≠ east}` (face `f_j`
  created at step `j`; its boundary edge times are eventual limits), vertices
  `Vtx ξ := Quot (Glue ξ)` over `ℤ × Bool` (endpoint `σ` of `λ_j`), where `Glue` identifies two endpoints that
  carry the same id in some half-plane build `M_{a,∞}`, `a ≤ min`. Vertices are never merged by later
  steps (S1 conv 5), so the relation is monotone in `a`; it is NOT used as a characterization (Lemma
  2.8 is a lemma). `Vtx ξ` carries `Quiver` with arrows `Hom v w := {j // ⟦(j,false)⟧ = v ∧ ⟦(j,true)⟧ = w}`
  (no `Quot.lift`, so no invariance proof inside a definition).
* **Rotation, leftmost/rightmost.** Defined from the finite stages by eventual limits, `evLim f :=
  some c` iff `f k = some c` for all large `k` (else `none`). A leftmost outgoing dart at `v`
  in the stage-`k` map is the present outgoing dart `d` whose left neighbour in `σ = α∘φ⁻¹`
  (skipping missing darts) is not an outgoing present dart (S1-Q2: "leftmost non-missing outgoing";
  at interior vertices it is the unique outgoing dart whose left neighbour is incoming); `leftOut ξ a v :=
  evLim (k ↦ leftOut at stage k)`, also in `M_{-∞,∞}` by the double limit `a → -∞` then `k → ∞`.
  The leftmost path from `v` is the iterate; "from `-∞`" uses the reversed construction (swap
  tail/head, mirror) exactly as in the paper (L330-331). These are `Option`-valued: `none` exactly
  where the paper's object does not exist; Lemma 2.13 and local finiteness give a.s. totality.
* Boundaries: `lrEntry ξ a m`, `westVtx ξ a i`, `xEast`, `xWest`, `xk ξ a k : Option ℕ` (probe A4):
  `x_k` for `k ≥ 1` is the terminal vertex of the `(k-1)`-th lower-right edge (the lists only grow
  by appending, so entries are eventually constant); `x_{-i}` is the `i`-th vertex, going west along
  the lower-left chain, that has an outgoing present edge (`Nat.nth`), which is the paper's
  enumeration (L372-374; P8: chain-internal vertices without edges are skipped). `y_k`, `z_k`:
  vertices of the leftmost path from `x_0`, `x_{-1}` in `M_{0,∞}` (Q2 reading); `β_n^L, β_n^R, β_n`:
  leftmost/rightmost paths in `M_{-∞,∞}` as above; M_{0,∞} is `HalfPlane ξ 0`.
* `M̂_{n,∞}`, `M̂′_{n,∞}` ((4.1), L2148-2168): submaps of `HalfPlane ξ n` cut by `β_n`; defined through
  the side machinery of §5. Remark 4.0 / Lemma 4.2 (reachability from `λ_n^-`) is the lemma that
  identifies `M̂` with the set of vertices reachable from `λ_n^-`.

**Where the paper's "separate definition" (L955-956) stands.** The paper equates the walk-built
`M_{0,∞}` with the geometric Def 1.4 (left of `β_0^L ∪ λ_0 ∪ β_0^R`) via Lemma 2.13. Our frozen
`M_{0,∞}` is the walk-built one (plan §6); Def 1.4 as a geometric statement is a lemma
(Lemma 2.13, second part) stated with `LeftFaces`. Open question Q3 asks whether the author wants an
anchor for the geometric Def 1.4 as well.

**Compared with DLQG1's colimit** (`WholePlaneEdge W := Quotient` on `Σ N, ℕ`, shift transition maps
`kmswWindowEdgeMapInf`, rotation as a hypothesis structure `WholePlaneRotationHypothesis`): the
window index and transition maps exist because DLQG1 renumbers edges per window; persistent
creation ids make them unnecessary here; the half-plane case is a plain quiver on ℕ with no
quotient, and the whole plane needs one `Quot` on `ℤ × Bool` for vertices only (edges and faces are
indexed by ℤ). The rotation hypothesis is replaced by `Option`-valued eventual limits, i.e. the
statement "rotation exists" is the a.s. fact `isSome`, not a hypothesis carried through theorems.

Probe A4 (compiled; two unused-variable warnings):

```lean
/-! ## Stage families of a step sequence `ξ : ℤ → Step` (increment `Z(j) - Z(j-1) = ξ j`) -/
def stage (ξ : ℤ → Step) (a : ℤ) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stage ξ a k).step (ξ (a + k + 1))
def lamId (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : ℕ := (stage ξ a k).active
def endId (ξ : ℤ → Step) (a : ℤ) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stage ξ a k
  let e := s.edge s.active
  if σ then e.head else e.tail
/-! ### Half-plane map `M_{a,∞}` as a quiver on vertex ids: arrows = the present edges λ_{a+k} -/
/-- Quiver of present (non-missing) directed edges of `M_{a,∞}`: vertex ids are naturals,
the arrows from `v` to `w` are the times `k ≥ 0` with `λ_{a+k}` from `v` to `w`. -/
def HalfPlane (ξ : ℤ → Step) (a : ℤ) := ℕ
instance (ξ : ℤ → Step) (a : ℤ) : Quiver (HalfPlane ξ a) where
  Hom v w := {k : ℕ // endId ξ a k false = v ∧ endId ξ a k true = w}
noncomputable def ldpHP (ξ : ℤ → Step) (a : ℤ) (v w : HalfPlane ξ a) := DirectedDistances.ldp v w
noncomputable def sdpHP (ξ : ℤ → Step) (a : ℤ) (v w : HalfPlane ξ a) := DirectedDistances.sdp v w
/-! ### Whole plane: vertices as classes of edge endpoints -/
/-- Two endpoints `(j,σ), (j',σ')` of whole-plane edges are glued when they coincide in some
half-plane build `M_{a,∞}` with `a ≤ min j j'` (Def 2.9: increasing union, vertices never merged). -/
def Glue (ξ : ℤ → Step) (p q : ℤ × Bool) : Prop :=
  ∃ a : ℤ, a ≤ min p.1 q.1 ∧
    endId ξ a (p.1 - a).toNat p.2 = endId ξ a (q.1 - a).toNat q.2
def Vtx (ξ : ℤ → Step) := Quot (Glue ξ)
instance (ξ : ℤ → Step) : Quiver (Vtx ξ) where
  Hom v w := {j : ℤ // Quot.mk _ (j, false) = v ∧ Quot.mk _ (j, true) = w}
/-! ### Eventual limits (pointwise, `Option`-valued; `some` iff the limit exists) -/
open Filter in
noncomputable def evLim {α : Type*} (f : ℕ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ k in atTop, f k = some c then some h.choose else none
/-- `m`-th entry of the lower-right boundary list of the stage-`k` map (lists only grow by append,
so this is eventually constant iff `LR` is eventually longer than `m`). -/
noncomputable def lrEntry (ξ : ℤ → Step) (a : ℤ) (m : ℕ) : Option ℕ :=
  evLim fun k => (stage ξ a k).LR[m]?
/-- `i`-th vertex going west along the lower-left boundary: `v_0 = tail λ_a`, then tails of the
lower-left edges from the east (reverse list order). -/
noncomputable def westVtx (ξ : ℤ → Step) (a : ℤ) (i : ℕ) : Option ℕ :=
  match i with
  | 0 => some (endId ξ a 0 false)
  | i + 1 => (evLim fun k => (stage ξ a k).LL.reverse[i]?).bind fun e =>
      evLim fun k => (stage ξ a k).E[e]?.map ERec.tail
def HasOut (ξ : ℤ → Step) (a : ℤ) (v : ℕ) : Prop := ∃ k : ℕ, endId ξ a k false = v
noncomputable def xEast (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : Option ℕ :=
  (lrEntry ξ a (k - 1)).bind fun e => evLim fun j => (stage ξ a j).E[e]?.map ERec.head
noncomputable def xWest (ξ : ℤ → Step) (a : ℤ) (i : ℕ) : Option ℕ := by
  classical
  exact (Nat.nth (fun t => ∃ v, westVtx ξ a t = some v ∧ HasOut ξ a v) i : ℕ) |> fun t => westVtx ξ a t
noncomputable def xk (ξ : ℤ → Step) (a : ℤ) (k : ℤ) : Option ℕ :=
  if 1 ≤ k then xEast ξ a k.toNat else xWest ξ a (-k).toNat
```

## 5. Left and right of a path without the Jordan curve theorem (design question 5)

*Finite maps.* For a simple directed path `P` (a list of tail darts, consecutive darts glued at a
rotation orbit, distinct vertices; `IsSimplePath`), `LeftFaces M P` is the set of inner faces
reachable, by crossing edges not in `P` and never passing through the external face, from a face
immediately to the left of a dart of `P`; `RightFaces` likewise from the right (probe A5). For `P`
from the source to the sink of a finite bipolar map, `M^L` / `M^R` of Lemma 2.19 are the maps whose
inner faces are `LeftFaces` / `RightFaces`, with all vertices and edges of `P`: stated by the relation
`IsRestriction M M' ι` (`M'` has dart set `range ι`, `rot' =` first-return of `rot` to `range ι`, the
flags restricted) together with `range ι = darts of P ∪ darts bounding LeftFaces` and the external
face of `M'` containing the reversed darts of `P`. Using a relation avoids constructing a
permutation by first return in a definition; the class of `M^L` as a random variable is `Option`
extracted. Needed lemmas, all finite: (S1) `LeftFaces ∪ RightFaces ∪ {outer}` = all faces and the
two sets are disjoint when `P` joins source to sink (Euler-characteristic / induction on faces);
(S2) `IsRestriction` has a solution, it is bipolar, planar and its boundary lengths are
`(|P|, ℓ)`-type data: `M^L` has left boundary `= left boundary of M`, right boundary `P`; (S3)
cut/glue bijection (Lemma 2.19: `(M^L, M^R) ↔ M` for fixed `|P|`), weights multiply (`f_{a,b}`
additive over the two sides); (S4) `P` leftmost geodesic ⇒ `M^L` contains no other geodesic
(Def 2.16 characterization).

*Infinite maps.* On `M_{-∞,∞}` the faces are indexed by `{j | ξ j ≠ east}` and each edge `λ_t` has
`faceLeftOf t`, `faceRightOf t : Option ℤ` (eventual stage lookups; they are `some` a.s.). For a
bi-infinite simple path `P` (a set of times), `LeftFaces ξ P` is dual reachability with
crossings of edges not in `P`, no external face needed. Lemma 2.13 (second part) says `M_{n,∞}`'s
faces are exactly `LeftFaces ξ (β_n^L ∪ {λ_n} ∪ β_n^R)`: its proof uses Lemma 2.7(2)-(4) and the
boundary induction of the paper (proof L989-1046), not a Jordan argument. For half-plane maps and
`M̊^{L,q}, M̊^{R,q}` (Lemma 4.5), `G_k` (Def 4.6), `H_k` (Def 4.11): the same dual reachability inside
`HalfPlane ξ 0`, with the two (infinite) q-most geodesics as barriers; `G_k` is the region between
`P_{x_{k-1}}[1..θ_k^-]` and `P_{x_k}[1..θ_k]`: faces reachable from the faces right of the first path
and left of the second without crossing either (finite, because the paths merge at their endpoints).
Basic lemmas the later proofs consume: (S5) sides partition the faces (infinite version, a.s.);
(S6) edges of the half-plane map lie on one side or on `P`; (S7) restriction of a walk-built map
to one side is again walk-built (this is the content of Lemma 2.13 and of Prop 4.1's first part);
(S8) finiteness of `G_k, H_k` (merge times exist a.s.).

## 6. Map-valued random variables, laws, independence, local topology (design question 6)

*Finite.* `M_n` (Def 1.3), `M` (Def 2.17), `M^L, M^R`, `G_k, H_k`, bead `D` are random elements of
countable class types with the ⊤ σ-algebra (`Mnlr`, `MLR`; for `G_k, H_k` the class type is that of
bipolar maps with missing edges, defined by the same recipe with `missing` allowed, or `Mnlr` after
filling in; open question Q5). Independence statements are `IndepFun` on `Option class` valued
measurable functions (all functions on a countable ⊤ space are measurable).

*Infinite rooted maps.* `LocalMap := {c : ℕ → Option BallClass // ∀ r, c r = (c (r+1)).map restrict}`
with `localClassTopology (fun r x => x.1 r)` and its Borel σ-algebra, instance chain
`TopologicalSpace → MeasurableSpace (borel) → BorelSpace` exactly as in DLQG1's own use (probe A6, compiles
with DLQG1's `tendsto_iff_localCylinder` and `measurable_to_localClass_iff`; `hcompat` is a one-line
proof from the subtype condition). `BallClass` = iso classes of finite rooted flagged rotation systems
(`RFMap`: `edgeInv`, `rot`, `missing`, `tail` as a flag, root dart; no outer face: balls are not
planar maps with an external face). `Countable BallClass` is proved in the probe. Why a sequence
space and not a quotient of infinite maps: BS equivalence of rooted locally finite maps IS equality
of all ball classes ([BG25, Def 3.8], paper L927-928), so `LocalMap` is the (Polish) completion in
which the BS space embeds; laws of walk-built maps live on it with no infinite isomorphism relation.
`none` (the ball is not a finite map: infinite degree or non-stabilised) is part of the type, so
`ballOfStage`-limits are total with no fallback.

Ball extraction (design, not elaborated): `ball r (M, root dart) :=` restriction of `M`
(first-return rotation) to the edges with an endpoint at undirected distance `≤ r-1` from the root
vertex, class in `BallClass`; for a stage state `ballAt r s root : BallClass`, and for walk-built
infinite maps `ballOf r ξ a root := evLim (k ↦ some (ballAt r (stage ξ a k) root))` lifted to
`LocalMap` (compatibility from `restrict (ballAt (r+1)) = ballAt r`). For finite rooted maps
`LocalMap.ofRooted`. The mirror acts on `RFMap` by `rot ↦ rot⁻¹` and on `LocalMap` coordinatewise
(`mirror` commutes with `restrict`); continuity and measurability are then
`measurable_of_localClass_comp_eq`.

How each statement lands (shapes, not elaborated except where marked):
* **Prop 2.11.** `∃ ℓ r (n : ℕ → ℕ) (c₁ c₂ α)`, StrictMono, `n k` with nonempty classes, bound
  `c₁ exp(-c₂ (n k)^α) ≤ lawℕ ν (Ev (n k) ℓ r)`, and `Tendsto (k ↦ μ_k) atTop (𝓝 μ)` in
  `ProbabilityMeasure LocalMap` where `μ_k` = mean over uniform root dart of `ofRooted`
  of `lawMn ω (n k) ℓ r`, `μ` = `(lawℤ ν).map (ξ ↦ ballOf … M_{-∞,∞} λ_0)`; uniqueness of the limit
  (independence of ℓ, r, n_k) is a second conjunct. Premise "`Mnlr` nonempty" appears as `0 < C`.
* **Lemma 2.14.** `((lawℤ ν).map M_{-∞,∞}).map LocalMap.mirror = (lawℤ ν*).map M_{-∞,∞}` (the paper's `ϕ`
  acting on combinatorial maps is `mirror`; this is the interpretation of "orientation-reversing
  homeomorphism", plan §6; it changes the topological formulation to a combinatorial one; open
  question Q4).
* **Prop 3.7, Prop 4.1, Lemmas 4.5, 4.7.** `IndepFun` of measurable `Ω → LocalMap` (or into
  `Option (class)`) under the walk law; "law of `M̂_{n,∞}` equals the quadrant-map law" is
  `Measure.map … = Measure.map …`; measurability of each map is by `measurable_to_localClass_iff`
  (each ball is a function of finitely many steps once stabilised: needs a stopping argument).

```lean
/-! ### Relating the KMSW state to the abstract carrier (relational, no proof obligations) -/
abbrev KState.Dart (s : KState) := {d : ℕ // d < 2 * s.E.length}
structure KIso {N : ℕ} (s : KState) (M : DirectedMapWithMissing (Fin N)) where
  e : Fin N ≃ s.Dart
  edgeInv : ∀ d, (e (M.edgeInv d)).1 = (e d).1 ^^^ 1
  phi : ∀ d, s.phi? (e d).1 = some (e (M.toCombinatorialMap.faceSucc d)).1
  missing : ∀ d, M.missing d ↔ ((s.E[(e d).1 / 2]?).map ERec.missing = some true)
  tail : ∀ d, M.tail d ↔ ((e d).1 % 2 = 0 ∧ ¬ M.missing d)
  outer : (e M.outer).1 ∈ s.outerCycle
/-! ### Ball classes and the local space -/
structure RFMap (N : ℕ) where
  edgeInv : Equiv.Perm (Fin N)
  inv_invol : ∀ d, edgeInv (edgeInv d) = d
  inv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm (Fin N)
  missing : Fin N → Bool
  tail : Fin N → Bool
  root : Fin N
structure RFIso {N N'} (A : RFMap N) (B : RFMap N') where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (A.edgeInv d) = B.edgeInv (e d)
  rot : ∀ d, e (A.rot d) = B.rot (e d)
  missing : ∀ d, A.missing d = B.missing (e d)
  tail : ∀ d, A.tail d = B.tail (e d)
  root : e A.root = B.root
def rfSetoid : Setoid (Σ N, RFMap N) where
  r A B := Nonempty (RFIso A.2 B.2)
  iseqv := sorry
def BallClass := Quotient rfSetoid
instance : Countable BallClass := by
  have : Countable (Σ N, RFMap N) := by
    refine @instCountableSigma _ _ _ fun N => ?_
    have : Finite (RFMap N) := by
      refine Finite.of_injective (fun A : RFMap N => (A.edgeInv, A.rot, A.missing, A.tail, A.root)) ?_
      rintro ⟨a1, b1, c1, d1, e1, f1, g1⟩ ⟨a2, b2, c2, d2, e2, f2, g2⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    exact Finite.to_countable
  unfold BallClass; infer_instance
def BallClass.restrict (r : ℕ) : BallClass → BallClass := sorry
/-- Space of rooted locally finite map classes: compatible sequences of ball classes; `none` records
that the radius-`r` ball is not a finite map (infinite degree / not stabilised). -/
def LocalMap : Type :=
  {c : ℕ → Option BallClass // ∀ r, c r = (c (r + 1)).map (BallClass.restrict r)}
def LocalMap.ball (r : ℕ) (x : LocalMap) : Option BallClass := x.1 r
theorem LocalMap.compat : ∀ r (x y : LocalMap), LocalMap.ball (r + 1) x = LocalMap.ball (r + 1) y →
    LocalMap.ball r x = LocalMap.ball r y := by
  intro r x y h
  simp only [LocalMap.ball] at h ⊢
  rw [x.2 r, y.2 r, h]
instance : TopologicalSpace LocalMap := localClassTopology (fun r x => LocalMap.ball r x)
instance : MeasurableSpace LocalMap := borel LocalMap
instance : BorelSpace LocalMap := ⟨rfl⟩
example {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {μs : ι → ProbabilityMeasure LocalMap}
    {μ : ProbabilityMeasure LocalMap} :
    Tendsto μs L (𝓝 μ) ↔ ∀ r (c : Option BallClass), Tendsto (fun i => μs i (LocalMap.ball r ⁻¹' {c})) L
      (𝓝 (μ (LocalMap.ball r ⁻¹' {c}))) :=
  tendsto_iff_localCylinder (fun r x => LocalMap.ball r x) LocalMap.compat
example {Ω : Type*} [MeasurableSpace Ω] (g : Ω → LocalMap) :
    Measurable g ↔ ∀ r (c : Option BallClass), MeasurableSet (g ⁻¹' (LocalMap.ball r ⁻¹' {c})) :=
  measurable_to_localClass_iff (fun r x => LocalMap.ball r x) LocalMap.compat g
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

```lean
inductive XDPKind | ldp | sdp
noncomputable def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact match X with
  | .ldp => if h : ∃ n : ℕ, DirectedDistances.ldp a b = ((n : ℕ∞) : WithBot ℕ∞) then some h.choose else none
  | .sdp => if h : ∃ n : ℕ, DirectedDistances.sdp a b = (n : ℕ∞) then some h.choose else none
variable {V : Type*} [Quiver V]
def Admissible (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in atTop, Nonempty (Quiver.Path (u k) (w j))
def IsBusemann (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible K u w → ∀ k k' : K, ∀ᶠ j in atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧
      U k' - U k = (m : ℤ) - n
/-- "The Busemann function of `M` along `{u_k}_{k∈K}` exists" (deterministic part of Def 1.5):
a sequence as in (1) exists and there is exactly one function `U` with `U 0 = 0` satisfying (1.12). -/
def BusemannExists (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) : Prop :=
  (∃ w, Admissible K u w) ∧ ∃! U : K → ℤ, IsBusemann X K h0 u U
```

*Statements.* Thm 1.6: `∀ X, ∀ᵐ ξ ∂lawℕ-restricted(ν), (∀ k, (xk ξ 0 k).isSome) ∧ BusemannExists X
Set.univ trivial (HalfPlane-quiver) (u := fun k => (xk ξ 0 k).getD 0)` with `u` read through `isSome`
(or, cleaner, `∃ u, (∀ k, xk ξ 0 k = some (u k)) ∧ BusemannExists …`). Thm 1.7 / Prop 1.8 (AUTO-8
convention of BGW26a): `∀ Xf : (ℤ → Step) → ℤ → ℤ`, Measurable (each `Xf · k`), `(∀ᵐ ξ, IsBusemann … (Xf ξ))` →
(i) `iIndepFun` of increments, (ii) `IdentDistrib`, (iii) pointwise bound a.s., (iv) `¬ ∃ c, ∀ᵐ …, Xf ξ 1 = c`.
This avoids choosing a measurable version inside the definition.

## 8. Quadrant map, cut vertices, beads (design question 8)

`quadStage (ζ : ℕ → Step) k := stage` of the one-sided sequence (`stage ξ 0` with `ξ j := ζ (j-1)`;
refactor `stage` through a generic `stageN : (ℕ → Step) → ℕ → KState` so that no junk value of `ξ` at
negative times exists in the statement); `M̂` is `HalfPlane`-like on ids with no missing edges a.s.
(Def 3.1). Law `P̂` is the h-transform measure on `ℕ → Step` built in spike B; carrier only here.
Left boundary = edges that stay in `UL` forever: `ulEntry ζ i := evLim (k ↦ (stage k).UL[i]?)`;
right boundary = `lrEntry`. `CutVertex ζ v` (Def 3.2) := `v` is an endpoint-vertex of both boundary
lists. The equivalent description "removing `v` disconnects `M̂`" is Lemma-level. Bead (Def 3.13): a
finite `Rep`-like map (`IsBipolar` with ≥ 1 edge, ℓ,r arbitrary) whose left and right boundary paths
meet only at source and sink (a `Prop` on a class: the boundary paths are the forward/backward darts
of the external face; vertex sets disjoint besides the poles). First bead `D`: the finite submap
between `λ̂_0^-` and the first subsequent cut vertex: `D := region between the left and right
boundary segments` via dual reachability (§5), anchor candidate; Lemma 3.14's proof identifies it
with the stage map `m_{0,T-1}` (`T` = first positive time with `λ_T^-` a cut vertex): that identification
is a lemma. `P̂[D = d]` is the measure of `{ζ | firstBead ζ = some (class d)}`.

## 9. Proposed definition anchors (names; one declaration per file; `BipolarBusemann.*`)

Steps/walks: `Step`, `Step.vec`, `Weights`, `Weights.c`, `Weights.nuMass`, `Weights.nu`,
`Weights.dual`, `Step.swap`, `Weights.nuDual`, `walkLawZ`, `walkLawN`, `incr`, `Zwalk`.
Finite maps: `DIso`, `faceType`, `faceCount`, `leftLen`, `rightLen`, `IsBipolar`, `Rep`, `isoSetoid`,
`Mnlr`, `weightRep`, `weight`, `lawMn`, `MLR`, `lawMLR`, `ConeWalk`, `coneEvent`.
KMSW: `ERec`, `KState`, `KState.init`, `KState.stepEast`, `KState.stepFace`, `KState.step`, `runSteps`,
`KState.outerCycle`, `KState.faceCycle`, `KState.phi?`, `KIso`, `KReps`.
Infinite: `stage`, `lamId`, `endId`, `HalfPlane` (+ `Quiver` instance), `Glue`, `Vtx` (+ `Quiver`
instance), `evLim`, `lrEntry`, `westVtx`, `HasOut`, `xEast`, `xWest`, `xk`, `leftOutgoing`,
`rightOutgoing`, `leftPath`, `rightPath` (β's, y_k, z_k), `quadStage`, `ulEntry`, `CutVertex`, `IsBead`,
`firstBead`.
Sides: `IsDartPath`, `IsSimplePath`, `FaceAdj`, `LeftFaces`, `RightFaces`, `IsRestriction`,
`IsLeftPart`, `IsRightPart` (M^L, M^R), `HatSide`, `HatPrimeSide` (M̂, M̂′), `SliceG`, `SliceH`.
Local: `RFMap`, `RFIso`, `rfSetoid`, `BallClass`, `BallClass.restrict`, `ballAt`, `LocalMap`,
`LocalMap.ball`, `LocalMap.ofRooted`, `LocalMap.mirror`.
Paths: `XDPKind`, `XDPKind.fin?`, `Admissible`, `IsBusemann`, `BusemannExists`, `IsLeftmostGeodesic`
(Def 2.16), `IsInfiniteGeodesic` (Def 3.5), `IsLeftmostInfiniteGeodesic`.
Theorem-shaped anchors elaborated in the probes with `sorry`: Thm 2.5 (`thm25`), Cor 2.6 (`cor26`),
Lemma 2.7(1) (`lemma27_UL`), Lemma 2.8 (`lemma28_init`).

## 10. Probe record

All run with `lake env lean .lake/probes/spikeA/<F>.lean` (PATH as in CLAUDE.md); all deleted afterwards.
* `A1_Weights` ELABORATED (linter warnings only): `Step`, `vec_injective`, `range_vec`, `Weights`, `c`,
  `nuMass`, `nu`, `dual` (four fields proved), `nuDual`, `lawℤ`, `lawℕ`, `incr`, `Zwalk`.
* `A2_FinMap`: first run FAILED (`iso_refl` is not a `Setoid` field, it is `iseqv`; then implicit
  `n ℓ r` not inferable in a `tsum`); fixed, ELABORATED, `sorry` only in `iseqv`, `weightRep_iso`,
  `mirrorRep`. `Finite (DirectedMapWithMissing (Fin N))` proved.
* `A3_Kmsw`, `A3b` ELABORATED; Fig. 3 gives `(4,2,3,4)`; 40 random walks and 3 hand walks agree with
  `tools/ref/kmsw.py` on `E`, the four lists and `phi` (0 mismatches). One syntax failure (`c[i]?`
  under `bind fun c =>`) fixed.
* `A4_Infinite`: first run FAILED (nested `Option` in `evLim`, `GetElem?` mismatch, no
  `DirectedDistances.Reachable`); fixed, ELABORATED. `A5_Sides` ELABORATED. `A6_Local` ELABORATED with
  DLQG1's `tendsto_iff_localCylinder` and `measurable_to_localClass_iff` (`sorry` only in
  `rfSetoid.iseqv`, `BallClass.restrict`). `A7_Busemann` ELABORATED (a `U : ℤ → ℤ` version discarded:
  uniqueness fails). `Anchors` (A1-A7 concatenated + `thm25`, `cor26`, `lemma27_UL`, `lemma28_init`)
  ELABORATED after renaming the keyword `partial`.
* NOT elaborated (shapes only, §§4-8): leftmost/rightmost outgoing, `ballAt`/`ballOf`,
  `LocalMap.mirror`, infinite `LeftFaces`/`faceLeftOf`, `IsLeftPart`, beads and cut vertices, Lemma 2.19
  and Prop 2.11 statements.

Statement-level anchors (elaborated):

```lean
/-! ## Statement-level anchors (sorry bodies only in probes) -/
/-- cone walks (2.3)-(Thm 2.5): step lists of length `n-1` from `(0,0)` to `(ℓ-1,-r+1)` in `[0,∞)×[-r+1,∞)`. -/
def partSum (w : List Step) (j : ℕ) : ℤ × ℤ := ((w.take j).map Step.vec).sum
def ConeWalk (n ℓ r : ℕ) : Type :=
  {w : List Step // w.length = n - 1 ∧ partSum w (n - 1) = ((ℓ : ℤ) - 1, -(r : ℤ) + 1) ∧
    ∀ j ≤ n - 1, 0 ≤ (partSum w j).1 ∧ -(r : ℤ) + 1 ≤ (partSum w j).2}
/-- the state represents the class `c` -/
def KReps {n ℓ r : ℕ} (s : KState) (c : Mnlr n ℓ r) : Prop :=
  ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧ Nonempty (KIso s M.1)
/-- Theorem 2.5 (statement form). -/
theorem thm25 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃ c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) := sorry
/-- Event `E(n,ℓ,r)` on `ℕ → Step`-walks. -/
def Ev (n ℓ r : ℕ) : Set (ℕ → Step) :=
  {ξ | ∃ w : ConeWalk n ℓ r, ∀ i < n - 1, ξ i = w.1.getD i .east}
instance (W : Weights) : IsProbabilityMeasure W.nu := sorry
/-- Corollary 2.6 (statement form). -/
theorem cor26 (W : Weights) (n ℓ r : ℕ) (hpos : 0 < (lawℕ W.nu) (Ev n ℓ r)) :
    ∀ m : Mnlr n ℓ r,
      (ProbabilityTheory.cond (lawℕ W.nu) (Ev n ℓ r)) {ξ | KReps (runSteps (List.ofFn fun i : Fin (n - 1) => ξ i)) m}
        = lawMn W.ω n ℓ r {m} := sorry
```

## 11. Open questions for the orchestrator (all mark possible deviations)

* **Q1** `Step` as an inductive type instead of the subset `I ⊆ ℤ²`: equivalent via `Step.range_vec`;
  AUTO candidate (convention choice).
* **Q2** Finite maps are combinatorial (rotation systems with a marked external face, planar =
  connected and Euler char 2) rather than topological planar maps; the identification is the S1-P3
  reading; `source_outer`/`sink_outer` encode "source and sink on the external face". Needs author's
  eye because Thm 2.5's class `M_{n,ℓ,r}` is defined through it.
* **Q3** Frozen `M_{0,∞}` is the walk-built map (paper L955); the geometric Def 1.4 appears only as
  part of Lemma 2.13. Likewise `x_k` are read off the lower boundary lists of the walk-built map
  (the paper's own reading after Lemma 2.13, L986-987), not from `β_0^L, β_0^R` defined inside
  `M_{-∞,∞}`; the two agree by Lemma 2.13. Which should be the anchor?
* **Q4** Lemma 2.14 stated with the combinatorial `mirror` instead of "orientation-reversing
  homeomorphism" (plan §6 already decided; flagged because it is a weakening if read literally).
* **Q5** Class type for maps with missing edges (`G_k`, `H_k`, `M̊^{L,q}`): `G_k` has missing edges only
  where `M_{0,∞}` has (left of `x_0`); reps with `missing` allowed need `N` not equal to `2n`;
  proposal: `RepM s := Σ N, DirectedMapWithMissing (Fin N) with s present edges`, quotient by `DIso`, which
  is countable (sigma of finite types). Not probed.
* **Q6** Ball radius convention (edges with an endpoint within distance `≤ r-1`) and that balls forget
  faces beyond the rotation: BG25 Def 3.8 convention must be checked; any choice satisfying
  compatibility and generating the same topology on locally finite maps works. Recommend choosing
  the one that makes the proof of Prop 2.11 easiest (spike C).
* **Q7** `IsProbabilityMeasure ν` and finiteness of `c`: S1-P1 repair (`0 < c ≤ 1`, `∑ω < ∞`) used.
* **Q8** `ω : ℕ+ → ℕ+ → ℝ≥0` (nonneg reals) with `ℝ≥0∞` sums; hypotheses (1.4), (1.5) as fields of
  `Weights`; it needs a non-vacuity lemma (the weights of triangulations, `ω_{2,1}=ω_{1,2}=1`,
  satisfy them; spike must supply it, hard rule 3).

## 12. Top risks

1. **Planar side-of-path lemmas (S1-S8).** The dual-reachability definition is Jordan-free but the
   facts the proofs of Lemmas 2.13, 2.19, 4.2, 4.5, Prop 4.1 consume (sides partition, restriction is
   bipolar/planar with the right boundary data, cut/glue is a bijection preserving weights) are the
   heaviest planar-topology content; DLQG1's equivalent is 21.5k lines (`PlanarPathCut*/Glue*`).
   Mitigation: prove them by induction on the KMSW procedure where possible (restriction of a
   walk-built map to a side is walk-built), and keep `IsRestriction` relational.
2. **Eventual-limit infinite maps.** `Option`-valued eventual limits make every infinite statement
   carry `isSome` obligations; a.s. totality of leftmost/rightmost edges and of the ball classes
   needs (2.10) and an argument that no vertex has infinite degree (Remark 2.10), and measurability
   of `ballOf` is by a stopping-time argument for each radius. Mitigation: prove once a single
   lemma "for a.e. `ξ`, every vertex id stabilises" and derive the rest from it. The double limit
   (`a → -∞`, `k → ∞`) for the whole plane additionally requires monotonicity in `a`, proved from
   Lemma 2.7(3) (UL decreasing in `a`) plus the invariance of ids; this is the least explored part.
3. **Thm 2.5 and `KIso` bookkeeping.** `Represents` is relational (good for anchors) but the
   injectivity/surjectivity proofs (peeling) must construct darts bijections `Fin (2n) ≃ {d < 2|E|}`
   and handle the arbitrary `phi?` lookups; the planarity/acyclicity induction (§3) is the first
   thing every later file needs (estimated 5-8k lines, DLQG1's triangle analogue is 17.7k in 46
   `Stage*` files). Also: the module-system compile of the carrier files (`@[expose]`, instances like
   `MeasurableSpace` on `Step` as `⊤`) was not exercised.
