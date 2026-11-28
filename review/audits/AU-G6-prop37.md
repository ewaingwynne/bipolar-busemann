# AU-G6: audit of sealed `BipolarBusemann.prop_3_7` (Proposition 3.7)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Baseline `2ac4754` (tag `surface-v3`). Seal commit `ff2cc12`
(latest commit touching `Frozen/Anchors/prop_3_7.lean`). Source read: `source/busemann.pdf` (text of p. 26-27, Def 3.1, Def 3.5,
Lemma 3.6, Prop 3.7), `paper.txt:L1450-1470, L1586-1625, L2140-2175`, and [BG25] Prop 4.7 (`bg25-v2.txt:L1896-1899`).

## 1. Pin

| Item | Result |
|---|---|
| Manifest id / state | `thm.prop_3_7.v3`, SEALED, supersedes v2; approval R6 (author). |
| ABI (`leanprobe abi`) | `1816b624...7c4`, equal to the manifest. |
| Prefix / suffix sha256 (`leanprobe regions`) | `849e50eb...0b` and `daaf1afc...3c`, equal to the manifest. |
| Definition closure | 101 files, every sha256 equals the manifest (0 mismatches). |
| Change since baseline | `git diff 2ac4754 ff2cc12 -- BipolarBusemann/Frozen`: only the proof bodies of `prop_3_7`, `lemma_3_6`, `lemma_3_11` (`by sorry` replaced by `by exact ...Internal...`). The manifest diff is `state: DRAFT_SORRY -> SEALED` only. No definition changed, so AU-G4's bindings of `IsInfGeodesic` v2 and `IsQMostGeodesic` v3 (`lemma_3_6`) hold byte-for-byte. |
| Proof body | `by exact BipolarBusemann.Internal.prop_3_7 W μ hμ xdp left`. |

## 2. Source reconstruction

Prop 3.7 (PDF p. 26-27): for the quadrant map (M̂, λ̂_0) of Def 3.1 (walk Ẑ under P̂_(0,0), no missing edges a.s.), let P̂ be the
unique leftmost XDP geodesic from λ̂_0^- to ∞ (Lemma 3.6). The submaps M̂^L and M̂^R (vertices, edges, faces weakly left/right of P̂,
including P̂'s vertices and edges) are independent. The same holds verbatim with "leftmost" replaced by "rightmost".
[BG25] Prop 4.7: the same for the leftmost geodesic of the UIQBOT, the sides taken weakly left/right. Quantifiers: for the one law, both
kinds of XDP, both q. Conclusion: independence of two random rooted infinite maps (definedness is implicit in the statement).

## 3. Elaborated definitions (`pp.explicit`)

- `qSideMap left X side ζ k = Option.bind (qGeod left X ζ k) (fun p => ballOfSub ζ (SideEdgesHalf ζ (Set.range p) side) ∅ (p 0))`.
  The side map uses the closed side: the edges of `P` plus all edges (present or missing) bounding a face on that side; the faces on a
  side are those reachable by dual adjacency from the side faces of the `P` edges, never crossing `P` or entering the external face.
  This gives every vertex weakly on that side and the vertices and edges of `P`. It is rooted at the tail dart of `p 0` (`2 * p 0`),
  the first edge of `P̂`, whose tail is the source `λ̂_0^-` (vertex id 0). No missing edges are flagged: `Xm = ∅`, matching Def 3.1
  (a.s. no missing edges). Both sides are rooted at the same dart; the paper does not fix a root, so this is a convention choice
  (documented), and independence is invariant under it.
- `qGeod left X ζ 0 = (xk ζ 0).bind (qGeodFrom ...)`. `xk ζ 0 = xWest ζ 0`: the first west-boundary vertex with an outgoing edge, which
  is `westVtx ζ 0 = endId ζ 0 false = λ_0^-` (the root edge has an outgoing edge). So `x_0 = λ̂_0^-`.
- `qGeodFrom` is `some` of the `choose` of `∃! p, IsQMostGeodesic ...`, else `none`: no default path; `choose` is independent through `∃!`,
  and by Lemma 3.6 (sealed) the `∃!` holds a.s.
- `IsQMostGeodesic` v3 / `IsInfGeodesic` v2: bound to AU-G4 (bytes unchanged). `tools/quiver_scan.py`: 222 occurrences, 0 suspicious
  (the quiver is `instQuiverHalfPlane ζ`, no order category at `ℕ`).
- σ-algebra on `Option LocalMap`: `MeasurableSet S := MeasurableSet (some ⁻¹' S)`: `none` is isolated, `some` is the Borel σ-algebra of `LocalMap`.
  Not trivial or `⊤`. A.s. both sides are `some`, so `IndepFun` here is independence of Borel-measurable random rooted maps, as in the paper.
- `IsQuadrantLaw W 0 μ`: cylinder masses `μ{ζ|_n = w} = 1[x+L_w(j) ≥ 0 ∀ j ≤ n] ∏ ν(w_i) · U(x+L_w(n))/U(x)` with `x = 0`. This is
  (3.4) with the starting height 0, and `y = 0` does not enter the law of the steps (AU-W1). The `w = []` case forces `μ univ = 1`, so
  `μ` is a probability measure (and `exists_unique_quadrantLaw` gives uniqueness).

## 4. Five-bin binder table

| Binder | Expansion | Bin | Citation |
|---|---|---|---|
| `W : Weights` | structure fields `ω`, `η`, `η_pos`, `nonDiag`, `sum_left`, `sum_right`, `moment` | STANDING | (1.3), (1.4), (1.5) `paper.txt:L210-225`, audited in AU-W1/AU-M1 |
| `μ : Measure (ℕ → Step)` | the carrier of the step sequence of the walk | TYPING | Def 3.1 |
| `hμ : IsQuadrantLaw W 0 μ` | the cylinder formula above | SOURCE | Def 3.1 and (3.3)-(3.4) (law P̂_(0,0)) |
| `xdp : XDPKind` | `ldp` or `sdp` | SOURCE | "XDP geodesic", Def 3.5 |
| `left : Bool` | `true` for leftmost, `false` for rightmost | SOURCE | Prop 3.7: "the same holds verbatim for rightmost" |
| instance binders | none (the measurable-space instances are fixed instances) | TYPING | none |

Counts: SOURCE 3, STANDING 1, TYPING 1, RULED 0, EXCESS 0. No `IsProbabilityMeasure` or other hypothesis was added. The conclusion's first
conjunct is not a premise.

Conclusion scope. `(∀ᵐ ζ ∂μ, both sides isSome) ∧ IndepFun (side true) (side false) μ`, with `xdp` and `left` universally quantified outside,
so both q and both XDP kinds are covered. The `isSome` conjunct is a faithful rendering of "the sides are defined": the paper's sentence
needs `M̂^L` and `M̂^R` to be random rooted maps. It is a conjunct of the conclusion, stronger than the paper, not a premise (accepted in
AU-M1-anchors F-B, binding unchanged). The statement is symmetric in the two sides, so a left/right naming slip in `SideEdgesHalf` could not
change its truth; the geodesic orientation (`left`) was audited in AU-G4.

## 5. Inhabitation

- `exists_unique_quadrantLaw : ∀ W x, ∃! μ, IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ` is sealed, and its axioms are the standard three. So
  the hypothesis `hμ` has a solution for every `W`; `Weights` is inhabited by the examples audited in AU-W1.
- Non-vacuity of the conclusion. The first conjunct says the sides are a.s. `some`, so both maps are genuine random points of `LocalMap`. The
  provider proves it (`ae_qSideMap_isSome`) from `lemma_3_6` and the bead-good event, so it is not an artefact of a degenerate σ-algebra.

## 6. Seal and axioms

- `lake build BipolarBusemann.Frozen.Anchors.prop_3_7`: completed (19482 jobs; only linter notes).
- Transient probe `example : <independently reconstructed type> := BipolarBusemann.prop_3_7 W μ hμ xdp left` compiles. Deleted afterwards.
- `leanprobe axioms`: `[propext, Classical.choice, Quot.sound]`; nonstandard `[]`.
- `leanprobe externals`: `externals []`, `status PROVED`, closure size 69501.
- `tools/quiver_scan.py`: `QUIVER SCAN OK`, suspicious 0.

## 7. Provider sanity

- `Internal.Anchors.prop_3_7` is a one-line wrapper of `Quadrant.prop_3_7_main` (`Prop37Lambda2.lean`), which applies
  `prop_3_7_of_identification` to the proved facts `ae_qSideMap_isSome` and `ae_hid` (built from `lamLim`/`gRead` of the finite sides,
  `ae_beadGood`, `lemma_3_6`, `qGeod_eq_some_of_exists_unique`, `ballOfSub_spec`) and to `indepFun_sideSeq W hμ left xdp`.
  So the conditional helper's hypotheses (a), (b) are discharged for the real objects, not assumed (the docstring wording
  "open geometric input" is stale; the term closure proves it).
- `product_formula_of_determined` (`Prop37Prod.lean`) has hypotheses `hA`, `hB` about the events; they are the "determined by the finite
  sides" facts, and the provider supplies them from the real `qPast`/`Ek` objects (closure compiles with no extra axiom). `BeadPiece`
  (`Prop37Exh.lean`) is a structure of finite data, and `BeadPiece.exists` constructs it for every good path and cut stage `m` (the
  non-vacuity lemma).
- `grep` of `sorry|native_decide|implemented_by|maxHeartbeats|axiom|unsafe` over the 57 `Prop37*.lean` files, `ReverseMart*.lean` and the
  provider: no hits. The Prop37 files total 9349 lines.
- Imports. Import closure of the provider: 629 project modules, 13 DLQG1 modules, all listed in `Infrastructure/DLQG1Imports.lean`.
  The Prop37 and ReverseMart files import exactly one DLQG1 module directly: `DirectedDistances.Probability.IIDHewittSavage`
  (`Prop37Tail.lean`). The other 12 are reached through the frozen definitions. No DRAFT_SORRY anchor or its provider is in the closure
  (checked against all 17 drafts' paths and implementation modules).

## Findings

None blocking. Minor, not affecting the verdict:
1. The `Prop37Main.lean` module docstring still describes facts (a), (b) as "open geometric input" and as hypotheses; they are now discharged
   in `Prop37Lambda2.lean`. A cosmetic fix for the orchestrator (provider file, not frozen).
2. Rooting of both sides at the dart `2 * p 0` is a convention (the paper fixes no root). It is documented in the anchor docstring.
3. The Lean `M^L` is built from `ζ` of the one-sided walk, so it is the quadrant map directly (no missing edges a.s.), as Def 3.1 requires.

DECLARATION_FIDELITY: PASS
BINDER_TABLE: SOURCE 3, STANDING 1, TYPING 1, RULED 0, EXCESS 0
INHABITATION: PASS (hypothesis via sealed `exists_unique_quadrantLaw`; sides a.s. `some`)
SEAL: PASS (proof-body-only change from `2ac4754`; prefix/suffix/ABI/closure hashes equal the manifest)
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; externals empty; quiver scan OK)
STATUS: PROVED
