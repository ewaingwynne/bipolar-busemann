# M1–M2 statement packet — Appendix B: the 265 definitions (index)

Every definition below is in the candidate `.lake/probes/surface/Surface.lean` (sha256 `ca0e162d…a8f`), with its full
body and docstring (paper locator). Audited in `review/audits/AU-M1-defs.md` (259 ACCEPT + 6 fixed).

| # | kind | name | docstring (first 150 characters) |
|---|---|---|---|
| 1 | inductive | `Step` | A step of the encoding walk: the set `I = {(1, -1)} ∪ {(-x, y) : x, y ∈ ℤ≥0}` of (1.6) and (2.1) (`paper.txt:L233-234`, `paper.txt:L533`). `east` i... |
| 2 | def | `Step.vec` | The increment `(L, R) ∈ ℤ²` of a step: `east ↦ (1, -1)`, `face x y ↦ (-x, y)` (`paper.txt:L233-234`, `paper.txt:L533`). |
| 3 | def | `Step.swap` | The duality on steps behind (2.12)-(2.13): `(1, -1)` is fixed and `(-x, y) ↦ (-y, x)` (`paper.txt:L1050-1062`). |
| 4 | instance | `instMeasurableSpaceStep` | The discrete σ-algebra on the countable type of steps. Source: `paper.txt:L233-234`. |
| 5 | structure | `Weights` | A set of weights `Ω = (ω_{a,b})_{a,b ≥ 1}` with the constant `η` satisfying the standing assumptions (1.3), (1.4), (1.5) (`paper.txt:L185-229`). Th... |
| 6 | def | `Weights.c` | The constant `c = (1 + ∑_{a,b ≥ 1} ω_{a,b})⁻¹` of (1.7) and (2.14), as an element of `ℝ≥0∞` (`paper.txt:L238-240`, `paper.txt:L1196`). By (1.5) the... |
| 7 | def | `Weights.nuMass` | The mass `ν(s)` of a step `s ∈ I` by (1.8): `ν(1, -1) = c` and `ν(-x, y) = c · ω_{y+1, x+1}` (`paper.txt:L248-251`). |
| 8 | def | `Weights.nu` | The step distribution `ν` on `I` of (1.8) (`paper.txt:L248-251`), as a sum of Dirac masses on `Step`. |
| 9 | instance | `instIsProbabilityMeasureNu` | `ν` is a probability measure (S1-P1: `∑ ω < ∞` follows from (1.5) because `a^{2+η} + b^{2+η} ≥ 2` for `a, b ≥ 1`; the total mass is then `c (1 + ∑ ... |
| 10 | def | `Weights.dual` | The dual set of weights `Ω*` of (2.12): `ω*_{a,b} = ω_{b,a}` (`paper.txt:L1050-1059`). The fields (1.3)-(1.5) for `Ω*` are proved by the reindexing... |
| 11 | def | `nuDual` | The dual distribution `ν̃*` of a distribution `ν̃` on `I` of (2.13): `ν̃*(-x, y) = ν̃(-y, x)` (`paper.txt:L1060-1062`), the push-forward under `Ste... |
| 12 | def | `Weights.lawN` | The law of the one-sided walk increments: `ζ i = Z(i+1) - Z(i)` for `i ∈ ℕ`, i.i.d. with distribution `ν` (`paper.txt:L711-712`, `paper.txt:L932`). |
| 13 | def | `Weights.lawZ` | The law of the two-sided walk increments: `ξ j = Z(j) - Z(j-1)` for `j ∈ ℤ`, i.i.d. with distribution `ν`; the KMSW procedure depends only on the i... |
| 14 | def | `incr` | The increment `Z(n) - Z(m) = ∑_{m < k ≤ n} ξ k` of the walk with increments `ξ` (`m ≤ n`). Source: `paper.txt:L711-712`. |
| 15 | def | `Zwalk` | The two-sided walk `Z = (L, R) : ℤ → ℤ²` with `Z(0) = (0, 0)` and `Z(j) - Z(j-1) = (ξ j).vec` (`paper.txt:L711-712`). |
| 16 | def | `ZwalkN` | The one-sided walk `Z : ℕ → ℤ²` with `Z(0) = (0, 0)` and increments `Z(i+1) - Z(i) = (ζ i).vec` (`paper.txt:L711-712`, `paper.txt:L932`). |
| 17 | def | `partSum` | The sum of the first `j` increments of a finite list of steps, `Z(j) - Z(0)` for the walk with these increments (`paper.txt:L604-607`). |
| 18 | def | `walkPrefix` | The list of the increments `ξ 1, …, ξ k` of the walk, i.e. the restriction `Z/[0,k]` as a list of steps (the argument of the KMSW procedure in Coro... |
| 19 | structure | `DIso` | An isomorphism of finite directed maps with missing edges (Definitions 2.1 and 2.2 together with the conventions of S1-P3): a bijection of darts co... |
| 20 | def | `dmapSetoid` | The isomorphism relation of finite directed maps with missing edges, on all maps `DirectedMapWithMissing (Fin N)` (`N` arbitrary), as a setoid; `is... |
| 21 | def | `faceType` | The face type of the face through the dart `d`: the pair (number of backward darts, number of forward darts) on its `faceSucc`-cycle, i.e. `(a, b)`... |
| 22 | def | `faceCount` | `f_{a,b}(M)`: the number of non-external faces of type `(a, b)` (`paper.txt:L192-196`, `paper.txt:L1186`). Faces are the `faceSucc`-orbits; the ext... |
| 23 | def | `leftLen` | The number of edges on the left boundary of the external face: the present forward (tail) darts on the external face, i.e. the edges oriented with ... |
| 24 | def | `rightLen` | The number of edges on the right boundary of the external face: the present backward darts on the external face, i.e. the edges oriented with the e... |
| 25 | def | `IsSourceV` | A vertex with no incoming present edge: a source (`paper.txt:L102-108`, `paper.txt:L558-559`). |
| 26 | def | `IsSinkV` | A vertex with no outgoing present edge: a sink (`paper.txt:L102-108`, `paper.txt:L558-559`). |
| 27 | structure | `IsBipolar` | A finite bipolar-oriented planar map (Definition 1.1 with the convention of `paper.txt:L108-110` and S1-P3): no missing edges, planar (connected, E... |
| 28 | def | `IsMnLR` | `M` is (a representative of) an element of `M_{n,ℓ,r}`: a bipolar map with `n` edges (`2n` darts), left boundary length `ℓ` and right boundary leng... |
| 29 | def | `Rep` | Representatives of `M_{n,ℓ,r}`: bipolar maps on the dart set `Fin (2n)`. Source: `paper.txt:L183-185`. |
| 30 | def | `isoSetoid` | The isomorphism relation on `Rep n ℓ r`, restricted from `dmapSetoid`. Source: `paper.txt:L183-185`. |
| 31 | def | `Mnlr` | The class type `M_{n,ℓ,r}` of Definition 1.3: bipolar-oriented planar maps with `n` edges, `ℓ` left and `r` right boundary edges, up to isomorphism... |
| 32 | instance | `instFiniteDMap` | There are finitely many directed maps with missing edges on a given dart set `Fin N`. Source: `paper.txt:L547-556`. |
| 33 | instance | `instFiniteMnlr` | The class types `M_{n,ℓ,r}` are finite. Source: `paper.txt:L183-185`. |
| 34 | instance | `instMeasurableSpaceMnlr` | The discrete σ-algebra on the finite class type `M_{n,ℓ,r}`. Source: `paper.txt:L183-185`. |
| 35 | def | `MLR` | The set `M_{ℓ,r} = ∪_n M_{n,ℓ,r}` of Definition 2.17 (`paper.txt:L1179-1181`), as the disjoint union over the size `n`. |
| 36 | instance | `instCountableMLR` | The class types `M_{ℓ,r}` are countable. Source: `paper.txt:L1179-1181`. |
| 37 | instance | `instMeasurableSpaceMLR` | The discrete σ-algebra on `M_{ℓ,r}`. Source: `paper.txt:L1179-1181`. |
| 38 | def | `MAll` | The universal class type of finite bipolar maps: all triples `(n, ℓ, r)` together with a class in `M_{n,ℓ,r}`. The finite pieces `M^L`, `M^R` of Le... |
| 39 | instance | `instCountableMAll` | The universal class type is countable. Source: `paper.txt:L1272-1285`. |
| 40 | instance | `instMeasurableSpaceMAll` | The discrete σ-algebra on `MAll`. Source: `paper.txt:L1272-1285`. |
| 41 | instance | `instMeasurableSpaceOptionMAll` | The discrete σ-algebra on `Option MAll`. Source: `paper.txt:L1272-1285`. |
| 42 | def | `MapWM` | The class type of finite planar maps with missing edges and an acyclic orientation (Definition 2.1; `paper.txt:L547-556`) up to isomorphism: planar... |
| 43 | instance | `instCountableMapWM` | The class type of planar acyclic maps with missing edges is countable. Source: `paper.txt:L547-556`. |
| 44 | instance | `instMeasurableSpaceMapWM` | The discrete σ-algebra on `MapWM`. Source: `paper.txt:L547-556`. |
| 45 | instance | `instMeasurableSpaceOptionMapWM` | The discrete σ-algebra on `Option MapWM`. Source: `paper.txt:L547-556`. |
| 46 | def | `weightRep` | The weight `∏_{a,b ≥ 1} ω_{a,b}^{f_{a,b}(M)}` of a representative, with `0^0 = 1` (S1-P2; `paper.txt:L190-206`, `paper.txt:L219`). The product is a... |
| 47 | def | `weight` | The weight `∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of a class `m ∈ M_{n,ℓ,r}` (`paper.txt:L190-206`). It is the `Quotient.lift` of `weightRep`; the proof th... |
| 48 | def | `Weights.massMn` | The normalizing constant `C_{n,ℓ,r} = ∑_{m ∈ M_{n,ℓ,r}} ∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of (1.2), as an element of `ℝ≥0∞` (`paper.txt:L197-203`). The... |
| 49 | def | `Weights.lawMn` | The law of the random `Ω`-weighted bipolar-oriented planar map `M_n` of size `n` with left boundary length `ℓ` and right boundary length `r` (Defin... |
| 50 | def | `Weights.massMLR` | The normalizing constant `C_{ℓ,r} = ∑_{m ∈ M_{ℓ,r}} c^{s(m)} ∏_{a,b} ω_{a,b}^{f_{a,b}(m)}` of (2.14) (`paper.txt:L1192-1197`), as an element of `ℝ≥... |
| 51 | def | `Weights.lawMLR` | The law of the Boltzmann `Ω`-weighted bipolar-oriented planar map `M = M_{ℓ,r}` with `ℓ` left and `r` right boundary edges (Definition 2.17, (2.14)... |
| 52 | structure | `ERec` | An edge record of the KMSW state: the vertex ids of its tail and head (all edges, also missing ones, carry the reference orientation west to east, ... |
| 53 | structure | `KState` | A stage `(m_j, λ_j)` of the KMSW procedure (Definition 2.3, `paper.txt:L604-679`; AUTO-2 / S1-P4 for the placement and reference orientation of new... |
| 54 | def | `KState.init` | The stage `(m_0, λ_0)`: a single directed active edge `λ_0` (west to east) with `∂^L m_0 = ∂^R m_0 = {λ_0}` (`paper.txt:L609-611`). |
| 55 | def | `KState.edge` | The edge record of the edge `e`. The value `⟨0, 0, false⟩` for `e ≥ /E/` is a total-function convention that is never reached on well-formed states... |
| 56 | def | `KState.active` | The active edge `λ_j`: the last edge of the upper-left boundary. The value `0` for `UL = []` is a total-function convention that is never reached o... |
| 57 | def | `KState.stepEast` | Step `(1, -1)` of Definition 2.3 (1) (`paper.txt:L617-660`): in case (a) (`UR` non-empty) the missing edge of `UR` immediately east of the active e... |
| 58 | def | `KState.stepFace` | Step `(-x, y)` of Definition 2.3 (2) (`paper.txt:L661-678`, placement S1-P4): a new face of type `(y+1, x+1)` whose right boundary is the active ed... |
| 59 | def | `KState.step` | One step of the KMSW procedure (Definition 2.3, `paper.txt:L604-679`). `KState.step` is a total function; its value on states that violate `KState.... |
| 60 | def | `runSteps` | The state `m_{n}` obtained from the walk with the given list of increments, started at `m_0` (Definition 2.3 for `Z/[0,n]`; the map depends only on... |
| 61 | def | `KState.outerCycle` | The `phi`-cycle (face permutation cycle) of the external face as a list of darts: `fwd(UL) ++ fwd(UR) ++ bwd(reversed LR) ++ bwd(reversed LL)` (S1 ... |
| 62 | def | `KState.faceCycle` | The `phi`-cycle of a recorded face with right boundary `rl.1` (forward darts) and left boundary `rl.2` (traversed backwards, reversed). Source: `pa... |
| 63 | def | `KState.cycles` | All `phi`-cycles of the state: the external face first, then the recorded faces. Source: `paper.txt:L573-587`. |
| 64 | def | `KState.phi?` | The face permutation `phi` of the map of the state (`phi d` is the next dart on the boundary of the face on the left of `d`; vertices are the cycle... |
| 65 | def | `KState.faceTypes` | The face types of the recorded faces: the `i`-th face has type `(/left boundary/, /right boundary/) = (y + 1, x + 1)` for the `i`-th face step `(-x... |
| 66 | def | `KState.wf` | Decidable well-formedness of a state (the fencing predicate for the total-function conventions of `KState.edge`, `KState.active`, `KState.stepFace`... |
| 67 | def | `KState.Dart` | The darts `{d : d < 2/E/}` of the map of a state. Source: `paper.txt:L604-679`. |
| 68 | def | `KState.presentFwd` | The dart `d` is a present (non-missing) forward dart: `d = 2e` with `e` a non-missing edge. Source: `paper.txt:L547-556, L604-679`. |
| 69 | structure | `KIso` | The state `s` represents the abstract map `M`: a bijection of the darts of `M` with the darts of `s` commuting with the edge involution (`d ↦ d xor... |
| 70 | def | `KReps` | The state `s` represents the class `c ∈ M_{n,ℓ,r}`: some representative of `c` is `KIso` to `s` (Theorem 2.5: the map produced from a cone walk; `p... |
| 71 | def | `IsConeWalk` | The walks of Theorem 2.5 as a predicate on a list of steps: the walk has `n - 1` steps (so `n ≥ 1`), starts at `(0, 0)`, ends at `(ℓ - 1, -r + 1)`,... |
| 72 | def | `ConeWalk` | The set of walks of Theorem 2.5 (`paper.txt:L702-706`): walks with increments in `I`, starting at `(0, 0)`, ending at `(ℓ - 1, -r + 1)`, with `n - ... |
| 73 | def | `coneEvent` | The event `E(n, ℓ, r) = {Z(n - 1) = (ℓ - 1, -r + 1), (Z(j))_{0 ≤ j ≤ n-1} ⊆ [0, ∞) × [-r + 1, ∞)}` of (2.3) (`paper.txt:L713-715`) for the walk `Z`... |
| 74 | def | `tauR` | The hitting time `τ_r`: the smallest `n ∈ ℤ≥1` with `R(n) = -r` (Lemma 2.18, `paper.txt:L1211-1214`), valued in `ℕ∞` (`⊤` if there is no such `n`; ... |
| 75 | def | `eventR` | The event `E(r) = {L(n) ≥ 0 for all n ∈ [0, τ_r] ∩ ℤ}` of (2.15) (`paper.txt:L1215-1217`); if `τ_r = ⊤` the condition is read for all `n ∈ ℕ`. |
| 76 | inductive | `XDPKind` | The two extremal directed path problems `XDP ∈ {LDP, SDP}` (Definition 1.2, `paper.txt:L112-117`). |
| 77 | def | `XDPKind.dist` | `XDP(a, b)` in a quiver (Definition 1.2, `paper.txt:L112-117`), via DLQG1's `ldp : WithBot ℕ∞` (`⊥` if there is no path, `⊤` if the path lengths ar... |
| 78 | def | `IsDartPath` | A directed dart path of the quiver of present directed edges of `M` (DLQG1 `mapQuiver`): a list of present forward darts (Definition 2.1: missing e... |
| 79 | def | `IsSimplePath` | A simple directed dart path: a dart path whose successive vertices are pairwise distinct. Source: `paper.txt:L112-117, L1159-1164`. |
| 80 | def | `IsDartPathFromTo` | `P` is a directed dart path from the vertex `s` to the vertex `t` (the empty path only if `s = t`). Source: `paper.txt:L112-117, L1159-1164`. |
| 81 | def | `IsXDPGeodesic` | An XDP geodesic from the source to the sink of a bipolar map (Definition 2.16, `paper.txt:L1159-1164`; S2-P9: the definition is used only from the ... |
| 82 | def | `MapFace` | The faces of a finite map: the `faceSucc`-orbits of darts. Source: `paper.txt:L176-181, L1274-1279`. |
| 83 | def | `faceOf` | The face on the left of the dart `d`. Source: `paper.txt:L176-181, L1274-1279`. |
| 84 | def | `IsOuterFace` | The external face. Source: `paper.txt:L82, L1274-1279`. |
| 85 | def | `FaceAdj` | Adjacency of non-external faces across an edge not on the path `P`: the faces on the two sides of an edge `{d, edgeInv d}` with neither dart in `P`... |
| 86 | def | `LeftFaces` | The non-external faces strictly on the left of the path `P`: those reachable by dual adjacency (`FaceAdj`) from a face on the left of a dart of `P`... |
| 87 | def | `RightFaces` | The non-external faces strictly on the right of the path `P`: those reachable by dual adjacency from a face on the left of a reversed dart of `P`. ... |
| 88 | def | `SideDarts` | The darts of the closed left side (`left = true`) or closed right side (`left = false`) of the path `P` (`paper.txt:L1276-1279`): the darts of `P` ... |
| 89 | def | `IsRestriction` | `M'` is the restriction of `M` to the dart set `ι(Fin N')` (closed under `edgeInv`): `ι` commutes with the edge involution, preserves the flags, an... |
| 90 | def | `IsLeftmostGeodesic` | The leftmost XDP geodesic from the source to the sink of `M` (Definition 2.16, `paper.txt:L1160-1167`; S2-P9): an XDP geodesic `P` such that every ... |
| 91 | def | `IsRightmostGeodesic` | The rightmost XDP geodesic from the source to the sink of `M` (Definition 2.16): every XDP geodesic lies weakly to the left of `P`, i.e. in the clo... |
| 92 | def | `IsLeftPart` | `x ∈ MAll` is (the class of) `M^L` for the leftmost XDP geodesic `P` of the representative `M` (Lemma 2.19, `paper.txt:L1274-1279`): the restrictio... |
| 93 | def | `IsRightPart` | `x ∈ MAll` is (the class of) `M^R` for the leftmost XDP geodesic `P` of the representative `M` (Lemma 2.19): the restriction of `M` to the closed r... |
| 94 | def | `leftPart?` | `M^L` as a function of the class `c`: `some x` when the class `x` of the left part of the leftmost XDP geodesic is uniquely determined by `c`, and ... |
| 95 | def | `rightPart?` | `M^R` as a function of the class `c`: `some x` when the class `x` of the right part of the leftmost XDP geodesic is uniquely determined by `c`, and... |
| 96 | def | `geodLen?` | The length `/P/ = XDP_M(x, y)` of the XDP geodesics from the source to the sink, as a function of the class `c`: `some h` when `h` is the unique le... |
| 97 | def | `IsBead` | A bead (Definition 3.13, `paper.txt:L1915-1917`): a finite bipolar-oriented planar map (which has at least one edge, as every `DirectedMapWithMissi... |
| 98 | def | `evLim` | The eventual value of a sequence of optional values: `some c` if `f k = some c` for all large `k`, and `none` otherwise. The value `c` is unique wh... |
| 99 | def | `evLimBot` | The eventual value of a family `g a`, `a → -∞`, of optional values: `some c` if `g a = some c` for all sufficiently negative `a`, and `none` otherw... |
| 100 | def | `stageN` | The stage `m_{0,k}` of the one-sided infinite KMSW procedure for the step sequence `ζ`, where `ζ i` is the `(i+1)`-st increment `Z(i+1) - Z(i)` (De... |
| 101 | def | `shiftSeq` | The increments `ξ (a + 1), ξ (a + 2), …` of a two-sided step sequence, as a one-sided sequence: the increments of `Z/[a, ∞)` (`paper.txt:L847-856`,... |
| 102 | def | `stage` | The stage `m_{a,a+k}` of the KMSW procedure for the two-sided step sequence `ξ` started at time `a ∈ ℤ` (Definition 2.9, `paper.txt:L847-856`): the... |
| 103 | def | `lamId` | The id (index in the edge list) of the edge `λ_k`, `k ≥ 0`, in the maps built from `ζ`: the active edge of `stageN ζ k`. Ids are persistent, so thi... |
| 104 | def | `endId` | The vertex id of the initial (`σ = false`) or terminal (`σ = true`) vertex of `λ_k`, `k ≥ 0`, in the maps built from `ζ`. Vertex ids are persistent... |
| 105 | def | `edgeEnd` | The vertex id of the initial (`σ = false`) or terminal (`σ = true`) vertex of the edge with id `e` in the half-plane map built from `ζ` (eventual v... |
| 106 | def | `IsActiveEdge` | The edge with id `e` is a (non-missing) edge `λ_k` of the half-plane map `m_{0,∞}` built from `ζ`: the edges of `m_{0,∞}` are exactly `{λ_k : k ≥ 0... |
| 107 | def | `HalfPlane` | The vertex set of the half-plane map `M_{a,∞}` built from the step sequence `ζ` (Definition 2.9, `paper.txt:L847-876`): the vertex ids `ℕ`. Ids not... |
| 108 | instance | `instQuiverHalfPlane` | The quiver of present directed edges of the half-plane map `M_{0,∞}` built from `ζ`: the edges from `v` to `w` are the ids `e` of edges `λ_k` (non-... |
| 109 | def | `Glue` | Two edge endpoints `(j, σ)`, `j ∈ ℤ`, `σ ∈ {tail = false, head = true}` of edges `λ_j` of the whole-plane map are the same vertex of `M_{-∞,∞}`: th... |
| 110 | def | `Vtx` | The vertex set of the whole-plane map `M_{-∞,∞}` (Definition 2.9, `paper.txt:L868-876`): endpoints of edges `λ_j`, `j ∈ ℤ`, modulo the equivalence ... |
| 111 | instance | `instQuiverVtx` | The quiver of the whole-plane map `M_{-∞,∞}`: the edges from `v` to `w` are the times `j ∈ ℤ` such that `λ_j` goes from `v` to `w`. Source: `paper.... |
| 112 | def | `ulEntry` | The `m`-th edge (from the west, `m ≥ 0`) of the upper-left boundary of `m_{0,k}`, as `k → ∞`: the edge id that stays at position `m` of `∂^L m_{0,k... |
| 113 | def | `lrEntry` | The `m`-th edge (from the west, `m ≥ 0`) of the lower-right boundary `∂^R m_{0,k}` as `k → ∞`; the edges of the lower-right boundaries increase to ... |
| 114 | def | `llEntry` | The `m`-th edge (counted from the east, `m ≥ 0`) of the lower-left boundary `∂^L m_{0,k}` as `k → ∞`: the lower-left boundaries increase (Lemma 2.7... |
| 115 | def | `westVtx` | The `i`-th vertex (`i ≥ 0`) of the boundary of `M_{0,∞}` going west from `λ_0^-`: the vertex `0 = λ_0^-` for `i = 0`, and the initial vertex of the... |
| 116 | def | `eastVtx` | The `i`-th vertex (`i ≥ 0`) of the boundary of `M_{0,∞}` going east from `λ_0^-`: `λ_0^-` for `i = 0` and the terminal vertex of the `(i-1)`-st edg... |
| 117 | def | `HasOut` | The vertex id `v` has an outgoing edge in `M_{0,∞}`: it is the initial vertex of some edge `λ_k` (`paper.txt:L372-381`). |
| 118 | def | `WestOut` | The `t`-th western boundary vertex exists and has an outgoing edge in `M_{0,∞}` (`paper.txt:L372-381`). |
| 119 | def | `EastOut` | The `t`-th eastern boundary vertex exists, is not `λ_0^-` and has an outgoing edge in `M_{0,∞}` (`paper.txt:L372-381`). |
| 120 | def | `xWest` | `x_{-i}`, `i ≥ 0`: the `i`-th (from `0`) of the boundary vertices west of and including `λ_0^-` that have an outgoing edge in `M_{0,∞}`, in directe... |
| 121 | def | `xEast` | `x_{i+1}`, `i ≥ 0`: the `i`-th (from `0`) of the boundary vertices east of `λ_0^-` that have an outgoing edge in `M_{0,∞}`, in directed order (`pap... |
| 122 | def | `xk` | The boundary vertex `x_k`, `k ∈ ℤ`, of `M_{0,∞}` built from `ζ` (`paper.txt:L372-381`, `paper.txt:L372-381`): the vertices on the boundary `β_0^R ∪... |
| 123 | def | `KState.phiInv?` | The inverse `phi⁻¹` of the face permutation of the map of the state, as a partial function on darts (`none` on darts in no cycle; total on well-for... |
| 124 | def | `KState.leftNb` | The dart immediately to the left of `d` at its vertex, i.e. `rot d` (the next dart counter-clockwise; `rot = edgeInv ∘ phi⁻¹`, the carrier conventi... |
| 125 | def | `KState.rightNb` | The dart immediately to the right of `d` at its vertex, i.e. `rot⁻¹ d = phi (d xor 1)`. Source: `paper.txt:L316-333`. |
| 126 | def | `KState.dartVtx` | The vertex id at which the dart `d` starts (the tail of the edge for the forward dart `2e`, its head for the reverse dart `2e + 1`). Source: `paper... |
| 127 | def | `KState.presentBwd` | The dart `d = 2e + 1` is the reverse of a present edge `e` (an incoming present dart at its vertex). Source: `paper.txt:L547-556, L604-679`. |
| 128 | def | `KState.isLeftOut` | The present outgoing dart `d` is the leftmost outgoing dart at its vertex (`paper.txt:L316-333`): the dart immediately to its left is not a present... |
| 129 | def | `KState.isRightOut` | The present outgoing dart `d` is the rightmost outgoing dart at its vertex: the dart immediately to its right is not a present outgoing dart, or th... |
| 130 | def | `KState.isLeftIn` | The present incoming dart `d` (the reverse of a present edge into its vertex) is the leftmost incoming edge at its vertex, seen along the direction... |
| 131 | def | `KState.isRightIn` | The present incoming dart `d` is the rightmost incoming edge at its vertex, seen along the direction of travel: the dart immediately to its left is... |
| 132 | def | `KState.outDarts` | The present outgoing darts at the vertex id `v`. Source: `paper.txt:L316-333`. |
| 133 | def | `KState.inDarts` | The present incoming darts (reverse darts of present edges) at the vertex id `v`. Source: `paper.txt:L316-333`. |
| 134 | def | `KState.leftOut` | The id of the leftmost outgoing edge at the vertex id `v` of the stage map (`paper.txt:L316-333`): `some e` if exactly one outgoing dart satisfies ... |
| 135 | def | `KState.rightOut` | The id of the rightmost outgoing edge at the vertex id `v` of the stage map (`paper.txt:L316-333`); `none` unless exactly one outgoing dart satisfi... |
| 136 | def | `KState.leftIn` | The id of the leftmost incoming edge at the vertex id `v` (`paper.txt:L324-333`); `none` unless exactly one incoming dart satisfies `isLeftIn`. |
| 137 | def | `KState.rightIn` | The id of the rightmost incoming edge at the vertex id `v` (`paper.txt:L324-333`); `none` unless exactly one incoming dart satisfies `isRightIn`. |
| 138 | def | `edgeTime` | The index `i ≤ k` with `lamId ζ i = e`, i.e. the time offset at which the edge with id `e` is the active edge `λ_i`, among the first `k + 1` stages... |
| 139 | def | `leftOutHalf` | The id of the leftmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` built from `ζ` (the leftmost outgoing edge in the sense of `... |
| 140 | def | `rightOutHalf` | The id of the rightmost outgoing edge at the vertex `v` of the half-plane map `M_{0,∞}` built from `ζ` (eventual value of `KState.rightOut`). Sourc... |
| 141 | def | `leftPathHalf` | The edge ids of the infinite leftmost directed path in the half-plane map `M_{0,∞}` built from `ζ` starting from the vertex `v`: the `(n+1)`-st edg... |
| 142 | def | `rightPathHalf` | The edge ids of the infinite rightmost directed path in the half-plane map `M_{0,∞}` built from `ζ` starting from the vertex `v`: the `(n+1)`-st ed... |
| 143 | def | `leftVtxHalf` | The vertex ids `u_0 = v, u_1, …` of the leftmost directed path of `leftPathHalf ζ · v`: `u_k` is the vertex reached after `k` edges. `y_k = leftVtx... |
| 144 | def | `yVtx` | The vertices `y_k`, `k ∈ ℤ≥0`, of the leftmost directed path `β_0^V` in `M_{0,∞}` from `x_0` to `∞`, labelled in directed order with `y_0 = x_0` (`... |
| 145 | def | `zVtx` | The vertices `z_k`, `k ∈ ℤ≥0`, of the leftmost directed path `β_{-1}^V` in `M_{0,∞}` from `x_{-1}` to `∞`, labelled in directed order with `z_0 = x... |
| 146 | def | `planeLim` | The time `j ∈ ℤ` of the edge selected by `f` (a function of a stage and a vertex id returning an edge id) at the vertex `[(j, σ)]` of the whole-pla... |
| 147 | def | `leftOutPlane` | The time of the leftmost outgoing edge at the vertex `[(j, σ)]` of `M_{-∞,∞}` (`paper.txt:L316-333`). |
| 148 | def | `rightOutPlane` | The time of the rightmost outgoing edge at the vertex `[(j, σ)]` of `M_{-∞,∞}` (`paper.txt:L316-333`). |
| 149 | def | `leftInPlane` | The time of the leftmost incoming edge at the vertex `[(j, σ)]` of `M_{-∞,∞}` (the first step of the leftmost path from `-∞` to the vertex, `paper.... |
| 150 | def | `rightInPlane` | The time of the rightmost incoming edge at the vertex `[(j, σ)]` of `M_{-∞,∞}` (`paper.txt:L324-333`). |
| 151 | def | `leftPathPlane` | The times of the edges of the leftmost directed path in `M_{-∞,∞}` from the vertex `p = [(j, σ)]` to `∞`: the `(n+1)`-st edge, `n ≥ 0`, by iteratin... |
| 152 | def | `rightPathPlane` | The times of the edges of the rightmost directed path in `M_{-∞,∞}` from `p` to `∞` (`paper.txt:L316-333`). |
| 153 | def | `leftInPathPlane` | The times of the edges of the leftmost directed path in `M_{-∞,∞}` from `-∞` to the vertex `p`, listed backwards from `p`: the `(n+1)`-st edge from... |
| 154 | def | `betaL` | `β_n^L(k)`, `k ≥ 1`: the `k`-th edge, in the reverse direction, of the leftmost directed path in `M_{-∞,∞}` from `-∞` to `λ_n^-`, as a time (`paper... |
| 155 | def | `betaR` | `β_n^R(k)`, `k ≥ 1`: the `k`-th edge, following the orientation, of the rightmost directed path in `M_{-∞,∞}` from `λ_n^+` to `∞`, as a time (`pape... |
| 156 | def | `betaV` | `β_n(k)`, `k ≥ 1`: the `k`-th edge of the leftmost directed path in `M_{-∞,∞}` from `λ_n^-` to `∞`, as a time ((4.1), `paper.txt:L2105-2118`). |
| 157 | def | `faceIdOfDart` | The id of the recorded face of the state that has the dart `d` on its boundary cycle (the face on the left of `d`), identified with the id of the n... |
| 158 | def | `faceSidePlane` | The face on the right (`right = true`) or on the left (`right = false`) of the edge `λ_t` of the whole-plane map, identified with the time of the s... |
| 159 | def | `faceLeftOf` | The face on the left of the edge `λ_t` of `M_{-∞,∞}` (the time of the face step creating it; each edge of `M_{-∞,∞}` has a face on each side). Sour... |
| 160 | def | `faceRightOf` | The face on the right of the edge `λ_t` of `M_{-∞,∞}`. Source: `paper.txt:L176-181`, `paper.txt:L661-678`. |
| 161 | def | `FaceAdjPlane` | Adjacency of faces of `M_{-∞,∞}` across an edge `λ_t` not in the set `P` of edge times: the faces on the left and on the right of `λ_t`. Source: `p... |
| 162 | def | `LeftFacesPlane` | The faces of `M_{-∞,∞}` strictly on the left of the bi-infinite path with edge times `P`: those reachable by dual adjacency (`FaceAdjPlane` in eith... |
| 163 | def | `RightFacesPlane` | The faces of `M_{-∞,∞}` strictly on the right of the bi-infinite path with edge times `P` (`paper.txt:L957-969`). |
| 164 | def | `faceSideHalf` | The face on the right (`right = true`) or left (`right = false`) of the edge with id `e` in the half-plane map `M_{0,∞}` built from `ζ`, identified... |
| 165 | def | `FaceAdjHalf` | Adjacency of the (non-external) faces of `M_{0,∞}` across an edge `e` not in the set `P` of edge ids (the faces on its left and right). Source: `pa... |
| 166 | def | `LeftFacesHalf` | The faces of the half-plane map `M_{0,∞}` strictly on the left of the infinite path from the boundary with edge ids `P`: reachable by dual adjacenc... |
| 167 | def | `RightFacesHalf` | The faces of `M_{0,∞}` strictly on the right of the infinite path with edge ids `P` (as `LeftFacesHalf`, starting from the faces on the right of th... |
| 168 | def | `SideEdgesHalf` | The edges (ids) of the closed left side (`left = true`) or closed right side (`left = false`) of the infinite path `P` in `M_{0,∞}`: the edges of `... |
| 169 | structure | `RFMapOn` | A finite rooted flagged rotation system on an arbitrary finite dart type `D`: the combinatorial data of a rooted directed planar map possibly with ... |
| 170 | abbrev | `RFMap` | The finite rooted flagged rotation systems on the dart set `Fin N`. Source: `paper.txt:L927`. |
| 171 | def | `RFMapOn.Reach` | The darts of the rotation orbits (vertices) within graph distance `r` of the root vertex: the vertex of the root dart for `r = 0`, and all vertices... |
| 172 | def | `RFMapOn.Keep` | The darts kept in the radius-`r` stub ball: all darts at vertices within distance `r` of the root, and the far ends (stubs) of their edges. Source:... |
| 173 | def | `RFMapOn.ball` | The radius-`r` stub ball of a rooted flagged map (AUTO-6, `paper.txt:L927`, [BG25, Def. 3.8]): the darts `A.Keep r`, with the same `edgeInv`, flags... |
| 174 | structure | `RFIso` | An isomorphism of rooted flagged rotation systems: a bijection of darts commuting with `edgeInv` and `rot`, preserving both flags and the root. Sou... |
| 175 | def | `RFIso.refl` | The identity isomorphism of a rooted flagged rotation system. Source: `paper.txt:L927`. |
| 176 | def | `RFIso.symm` | The inverse of an isomorphism of rooted flagged rotation systems. Source: `paper.txt:L927`. |
| 177 | def | `RFIso.trans` | The composition of isomorphisms of rooted flagged rotation systems. Source: `paper.txt:L927`. |
| 178 | def | `RFMapOn.map` | The transport of a rooted flagged rotation system along a bijection of the dart sets. Source: `paper.txt:L927`. |
| 179 | def | `RFMapOn.mapIso` | The isomorphism `A ≅ A.map e`. Source: `paper.txt:L927`. |
| 180 | def | `rfSetoid` | The isomorphism relation of rooted flagged rotation systems on all finite dart sets `Fin N`, as a setoid (`iseqv` is proved from `RFIso.refl`, `RFI... |
| 181 | def | `BallClass` | The isomorphism classes of finite rooted flagged rotation systems ("ball classes"): the values of the balls of the local topology. Source: `paper.t... |
| 182 | instance | `instCountableBallClass` | There are countably many ball classes (finitely many rooted flagged rotation systems on each `Fin N`). Source: `paper.txt:L927`. |
| 183 | def | `RFMapOn.cls` | The ball class of a rooted flagged rotation system on any finite dart type (transport to `Fin /D/`). Source: `paper.txt:L927`. |
| 184 | def | `ballCls` | The class of the radius-`r` stub ball of a rooted flagged rotation system. Source: `paper.txt:L927` ([BG25, Def. 3.8]; AUTO-6). |
| 185 | def | `RestrictRel` | `x` and `y` are the radius-`r` and radius-`(r+1)` ball classes of one finite rooted flagged rotation system: the compatibility of two consecutive b... |
| 186 | def | `LocalMap` | The space of rooted locally finite maps of the Benjamini-Schramm topology (AUTO-6, `paper.txt:L927`, [BG25, Def. 3.8]): the sequences `(c r)_{r ≥ 0... |
| 187 | def | `LocalMap.ball` | The radius-`r` ball class of a point of `LocalMap`. Source: `paper.txt:L927`. |
| 188 | instance | `instTopologicalSpaceLocalMap` | The Benjamini-Schramm topology on `LocalMap`: generated by the cylinders `{x / x.ball r = c}` (DLQG1 `localClassTopology`; the cylinders form a bas... |
| 189 | instance | `instMeasurableSpaceLocalMap` | The Borel σ-algebra of `LocalMap`. Source: `paper.txt:L927`. |
| 190 | instance | `instBorelSpaceLocalMap` | `LocalMap` is a Borel space. Source: `paper.txt:L927`. |
| 191 | def | `LocalMap.ofRooted` | The ball sequence of a finite rooted flagged rotation system: the rooted map seen as a point of `LocalMap` (a finite map is its own balls from some... |
| 192 | instance | `instMeasurableSpaceOptionLocalMap` | The discrete-on-`none` σ-algebra on `Option LocalMap`: a set is measurable iff its preimage under `some` is Borel (so `none` is an isolated point).... |
| 193 | def | `RFMapOn.mirror` | The mirror image of a rooted flagged rotation system: the rotation is inverted (counter-clockwise becomes clockwise), the edge involution, the flag... |
| 194 | def | `RFIso.mirror` | An isomorphism of rooted flagged rotation systems is an isomorphism of their mirror images. Source: `paper.txt:L1066-1075`. |
| 195 | def | `BallClass.mirror` | The mirror image of a ball class (well defined on isomorphism classes). Source: `paper.txt:L1066-1075`. |
| 196 | def | `LocalMap.mirror` | The mirror image of a rooted locally finite map, ball by ball (Lemma 2.14, AUTO-4, `paper.txt:L1066-1075`): `rot` is replaced by `rot⁻¹`, so that `... |
| 197 | instance | `instMeasurableSpaceBallClass` | The discrete σ-algebra on the countable set of ball classes. Source: `paper.txt:L927`. |
| 198 | def | `rfRootedAt` | The finite directed map with missing edges `M` as a rooted flagged rotation system, rooted at the dart `d` (the tail dart of the root edge in all u... |
| 199 | def | `Weights.massRep` | The normalizing constant of the labelled representatives, `∑_{M ∈ Rep n ℓ r} ∏ ω^{f(M)}` in `ℝ≥0∞`. |
| 200 | def | `KState.rotIter?` | The `m`-fold iterate `rot^m d` of the rotation of the map of the state (`rot = leftNb`), as a partial function on darts (`none` if some intermediat... |
| 201 | structure | `KSub` | The finite rooted flagged map `A` is the restriction of the map of the state `s` to the edges with ids in `D`, with the edges with ids in `Xm` addi... |
| 202 | structure | `KSubDM` | The finite directed map with missing edges `M` is the restriction of the map of the state `s` to the edges with ids in `D` (as `KSub`), with `Xm` f... |
| 203 | def | `IsBallAtSub` | The radius-`r` ball class of the restriction of the map of the state `s` to the edges with ids in `D` (`Xm` flagged missing, rooted at the dart `r0... |
| 204 | def | `localOfRel` | The point of `LocalMap` whose radius-`r` ball is related to the `r`-th class by `R r`, if there is exactly one such point; `none` otherwise (no cho... |
| 205 | def | `ballOfSub` | The infinite rooted map obtained from the restriction of the half-plane map `M_{0,∞}` built from `ζ` to the edges with ids in `D`, with the edges `... |
| 206 | def | `ballOfHalf` | The infinite rooted half-plane map `(M_{0,∞}, λ_0)` built from the step sequence `ζ` (Definition 2.9, Definition 1.4, AUTO-3; `paper.txt:L847-876`,... |
| 207 | def | `ballOfPlane` | The infinite rooted whole-plane map `(M_{-∞,∞}, λ_n)` built from the two-sided step sequence `ξ` (Definition 2.9, `paper.txt:L868-876`, `paper.txt:... |
| 208 | def | `MapWM.mk` | The class in `MapWM` of the planar acyclic directed map with missing edges `M` on `Fin N`. Source: `paper.txt:L547-556`. |
| 209 | def | `MapWM.ofRel` | The class of finite maps with missing edges singled out by a relation on representatives: `some c` if exactly one class `c ∈ MapWM` has a planar ac... |
| 210 | def | `MAll.ofRel` | The finite bipolar class singled out by a relation on representatives: `some x` if exactly one class `x ∈ MAll` has a representative `M` (a bipolar... |
| 211 | def | `leftBdyVtx` | The `i`-th vertex (`i ≥ 0`) of the left boundary of the quadrant map built from `ζ` (Definition 3.1, S3-P5): `λ̂_0^-` for `i = 0`, and the terminal... |
| 212 | def | `CutVertex` | A cut vertex of the quadrant map built from `ζ` (Definition 3.2, `paper.txt:L1548-1552`, S3-P5): a vertex on both the left boundary (`leftBdyVtx`) ... |
| 213 | def | `firstCutIdx` | The positions `(i, j)` of the first cut vertex `c ≠ λ̂_0^-` of the quadrant map built from `ζ`, in the order that respects the orientations of the ... |
| 214 | def | `leftBdyEdges` | The edges of the first `i` edges of the left boundary of the quadrant map built from `ζ` (the entries `ulEntry ζ 0, …, ulEntry ζ (i-1)`). Source: `... |
| 215 | def | `rightBdyEdges` | The edges of the first `j` edges of the right boundary `{λ̂_0} ∪ β̂^R` of the quadrant map built from `ζ` (the entries `lrEntry ζ 0, …, lrEntry ζ (... |
| 216 | def | `firstBead` | The first bead `D` of the quadrant map built from `ζ` (`paper.txt:L1923-1931`, Definition 3.13): the finite submap between the source `λ̂_0^-` and ... |
| 217 | def | `descTime` | The first strict descending ladder time after `t` of the first coordinate `L` of the walk with increments `ζ`: the least `j > t` with `L(j) < L(t)`... |
| 218 | def | `ladderT` | The strict descending ladder times `T_k`, `k ≥ 0`, of the first coordinate `L` of `ζ` ((3.1), `paper.txt:L1401-1407`): `T_0 = 0`, `T_{k+1} = min {j... |
| 219 | def | `ladderH` | The strict descending ladder heights `H_k = -L(T_k)`, `k ≥ 0`, of `L` ((3.1), `paper.txt:L1401-1407`); `none` when `T_k` is infinite. |
| 220 | def | `Weights.U` | The renewal function `U(x) = ∑_{k ≥ 0} P_0[H_k ≤ x]`, `x ∈ ℝ≥0`, of the strict descending ladder heights of `L/[0,∞)` under `P_0` = the law `lawN` ... |
| 221 | def | `IsQuadrantLaw` | `μ` is the law of the first `n` steps of the walk `Ẑ = (L̂, R̂)` conditioned to keep its first coordinate non-negative, started from `(x, y)`, for ... |
| 222 | def | `quadA` | The event `A_n = {R̂(n) ≤ R̂(j) - 1 for all 0 ≤ j ≤ n - 1}` of (3.5) (`paper.txt:L1666-1669`): `R̂` reaches a new strict minimum at time `n` (for `... |
| 223 | def | `quadB` | The event `B_n = {L̂(j) ≥ L̂(n) for all j ≥ n}` of (3.5) (`paper.txt:L1666-1669`), for the walk with increments `ζ`. |
| 224 | def | `tauK` | `τ_k = inf {n ≥ 0 : λ_n^- = x_k}`, `k ∈ ℤ` ((4.2), `paper.txt:L2236-2240`), for the half-plane map `M_{0,∞}` built from `ζ`: the least `n` such tha... |
| 225 | def | `IsInfGeodesic` | `p` is an infinite directed path in the half-plane map `M_{0,∞}` built from `ζ`, starting from the vertex `x`, which is an XDP geodesic from `x` to... |
| 226 | def | `IsQMostGeodesic` | `p` is the leftmost (`left = true`) or rightmost (`left = false`) XDP geodesic in `M_{0,∞}` from `x` to `∞` (Definition 3.5, `paper.txt:L1586-1593`... |
| 227 | def | `qGeodFrom` | The q-most XDP geodesic in `M_{0,∞}` from the vertex `x` to `∞` as a function of `x` (Definition 3.5): `some p` when there is exactly one q-most ge... |
| 228 | def | `qGeod` | `P^q_{x_k}`, `k ∈ ℤ`: the q-most XDP geodesic in `M_{0,∞}` from the boundary vertex `x_k` to `∞` (Lemma 4.4, `paper.txt:L2342-2349`); `left = true`... |
| 229 | def | `coalescence?` | The smallest coalescence numbers `(θ_k^-, θ_k)` of two infinite paths `p` (from `x_{k-1}`) and `q` (from `x_k`): the componentwise smallest pair of... |
| 230 | def | `thetaX` | The pair `(θ_k^-, θ_k)` of (4.4) for the q-most XDP geodesics from `x_{k-1}` and `x_k` (`paper.txt:L2458-2466`). |
| 231 | def | `sliceMap` | The finite slice between the infinite paths `p` and `q` of `M_{0,∞}` up to their coalescence `θ = (θ^-, θ)`, as a class in `MapWM` (Definitions 4.6... |
| 232 | def | `sliceG` | The q-most XDP geodesic slice `G^q_k`, `k ∈ ℤ` (Definition 4.6, `paper.txt:L2484-2490`, S4-Q1): the faces of `M_{0,∞}` lying between `P^q_{x_{k-1}}... |
| 233 | def | `qGeodY` | The q-most XDP geodesic from the vertex `y_k` (`k ≥ 0`) of `β_0^V` to `∞`, `Pyqk` of Lemma 4.10 (`paper.txt:L2624-2632`): `none` if `y_k` or the ge... |
| 234 | def | `sliceH` | The q-most XDP geodesic slice `H^q_k`, `k ≥ 1` (Definition 4.11, `paper.txt:L2676-2680`): the faces of `M_{0,∞}` lying between `P^q_{y_{k-1}}[1, θ_... |
| 235 | def | `qSideMap` | The submap `M̊^{L,q}_{x_k,∞}` (`side = true`) or `M̊^{R,q}_{x_k,∞}` (`side = false`) of `M_{0,∞}` lying to the left (resp. right) of the q-most XDP... |
| 236 | def | `betaEdgesHalf` | The edges of `β_n`, the leftmost directed path in `M_{n,∞}` from `λ_n^-` to `∞`, for `ζ = shiftSeq ξ n` ((4.1), `paper.txt:L2105-2118`: `β_n` is al... |
| 237 | def | `hatMap` | The quadrant submap `(M̂_{n,∞}, λ_n)` of `M_{n,∞}` (`paper.txt:L2148-2170`) for `ζ = shiftSeq ξ n`: the vertices and (non-missing) edges of `M_{n,∞... |
| 238 | def | `hatMap'` | The complementary map `M̂'_{n,∞}` of `M_{n,∞}` (`paper.txt:L2148-2170`, S4-Q1) for `ζ = shiftSeq ξ n`: the vertices and edges of `M_{n,∞}` lying we... |
| 239 | def | `XDPKind.fin?` | The value `XDP(a, b)` of Definition 1.2 when it is a finite number: `some n` if `XDP(a, b) = n ∈ ℕ`, and `none` if there is no directed path from `... |
| 240 | def | `Admissible` | The sequence `w` of Definition 1.5 (1): distinct vertices `w_j`, `j ≥ 1`, such that for each `k ∈ K` the vertex `u_k` can be joined to `w_j` by a d... |
| 241 | def | `IsBusemann` | `U : K → ℤ` is a Busemann function of `{u_k}_{k ∈ K}` for `XDP` (Definition 1.5 (2), (1.11)-(1.12), `paper.txt:L356-371`; AUTO-5): `U(0) = 0` and, ... |
| 242 | def | `BusemannExists` | The Busemann function of the quiver along `{u_k}_{k ∈ K}` exists (Definition 1.5, `paper.txt:L356-371`, without the "almost surely"): an admissible... |
| 243 | def | `BusemannAlong` | The Busemann function `U : K → ℤ` of the half-plane map `M_{0,∞}` built from `ζ` along the vertices `{v k}_{k ∈ K}` (Definition 1.5, `paper.txt:L35... |
| 244 | def | `BusemannExistsAlong` | The Busemann function of `M_{0,∞}` built from `ζ` along the vertices `{v k}_{k ∈ K}` exists in the sense of Definition 1.5 (`BusemannExists`; `pape... |
| 245 | def | `Weights.IsPlaneLaw` | `μ` is the law of the rooted whole-plane map `(M_{-∞,∞}, λ_0)` built from the bi-infinite walk (Definition 2.9, `paper.txt:L868-876`; AUTO-9): the ... |
| 246 | def | `RFMapOn.toCombinatorialMap` | The underlying combinatorial map (edge involution and rotation) of a rooted flagged rotation system; planarity of `A` means genus zero of this comb... |
| 247 | def | `LocalMap.IsLocallyPlanar` | A point of `LocalMap` is locally planar: every radius-`r` stub ball is (the class of) a connected rotation system of Euler characteristic `2`. This... |
| 248 | def | `LocalMap.IsInfinite` | A point of `LocalMap` is an infinite map: the radius-`r` balls have unboundedly many darts. Source: `paper.txt:L927`. |
| 249 | def | `Weights.lawMnRooted` | The law, on `LocalMap`, of the random `Ω`-weighted bipolar-oriented planar map `M_n` with boundary lengths `ℓ`, `r` (Definition 1.3, (1.2)) rooted ... |
| 250 | def | `IsLeftPartOfRightmost` | `x ∈ MAll` is (the class of) `M^L` for the RIGHTMOST XDP geodesic `P` of the representative `M`: as `IsLeftPart` with `IsRightmostGeodesic` in plac... |
| 251 | def | `IsRightPartOfRightmost` | `x ∈ MAll` is (the class of) `M^R` for the RIGHTMOST XDP geodesic `P` of the representative `M`: as `IsRightPart` with `IsRightmostGeodesic` in pla... |
| 252 | def | `leftPartOfRightmost?` | `M^L` for the rightmost XDP geodesic as a function of the class `c`: `some x` when `x` is uniquely determined, `none` otherwise (no default value; ... |
| 253 | def | `rightPartOfRightmost?` | `M^R` for the rightmost XDP geodesic as a function of the class `c` (as `rightPart?`). Source: `paper.txt:L1272-1285`. |
| 254 | def | `planeEdgeTime` | The time `a + i` of the edge with id `e` of the stage maps started at `a`: the edge `λ_{a+i}` having this id, among the first `k + 1` stages; `none... |
| 255 | def | `ulTimes` | The upper-left boundary `∂^L M_{a,a+k}` (of the finite map built from `Z/[a,a+k]`) as a set of times of edges `λ_t` (all its edges are non-missing ... |
| 256 | def | `urTimes` | The upper-right boundary `∂^R M_{a,a+k}` (missing edges) as a set of times of edges: a missing edge of the stage map is identified, within the map ... |
| 257 | def | `lrTimes` | The lower-right boundary `∂^R M_{n,j}` (of the finite map built from `Z/[n,j]`) as a set of times of edges `λ_t`. Source: `paper.txt:L970-985`. |
| 258 | def | `pathTimes` | The edge times of the bi-infinite simple path `β_n^L ∪ {λ_n} ∪ β_n^R` of `M_{-∞,∞}` (`paper.txt:L957-969`). |
| 259 | def | `Weights.sigmaL` | The standard deviation `σ_L` of `L` for `(L, R) ∼ ν` (`paper.txt:L1805-1811`). |
| 260 | def | `Weights.sigmaR` | The standard deviation `σ_R` of `R` for `(L, R) ∼ ν` (`paper.txt:L1805-1811`). |
| 261 | def | `Weights.rho` | The correlation `ρ = Cov(L, R) / (σ_L σ_R)` of `L` and `R` for `(L, R) ∼ ν` ((1.9), `paper.txt:L1805-1811`). |
| 262 | instance | `instMeasurableSpaceUniformOnFunCompact` | The Borel σ-algebra on the space of paths with the topology of uniform convergence on compact subsets of `[0, ∞)` (Lemma 3.11, `paper.txt:L1805-181... |
| 263 | instance | `instBorelSpaceUniformOnFunCompact` | The space of paths with the topology of uniform convergence on compacts is a Borel space for this σ-algebra. Source: `paper.txt:L1805-1811`. |
| 264 | def | `diffusiveWalk` | The re-scaled walk `t ↦ n^{-1/2} (L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)` of Lemma 3.11 (`paper.txt:L1805-1811`), as a step path `ℝ≥0 → ℝ × ℝ`, for the walk w... |
| 265 | def | `conditionedLimitPath` | The path `t ↦ (A_t, ρ A_t + √(1 - ρ²) B_t)` of Lemma 3.11 (`paper.txt:L1805-1811`): `A` is the 3d Bessel process `√(W¹² + W²² + W³²)` built from th... |
