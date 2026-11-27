# AU-B: statement audit of `BipolarBusemann.lemma_3_14` (Lemma 3.14, law of the first bead)

Auditor: fresh Sonnet. Manifest entry `thm.lemma_3_14.v1`, state SEALED, seal commit d88b3d2, baseline 8d25a12.

```
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 2 (hμ, hM), STANDING 1 (W), TYPING 5 (μ, n, ℓ, r, M), RULED 0, EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
```

## 1. Pin
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_3_14 BipolarBusemann.lemma_3_14` gives abi_sha256
  96f152d042a669846f512f62f03a157de0ba78c5820fe44a4a8f2ba0b069832b, which equals the manifest `abi_sha256`.
- Manifest: kind theorem, export `BipolarBusemann.lemma_3_14`, implementation `BipolarBusemann.Internal.lemma_3_14`,
  range paper.txt:L1932-1938, split NOT_SPLIT, state SEALED.
- `git log -- BipolarBusemann/Frozen/Anchors/lemma_3_14.lean` shows only 8d25a12 (freeze) and d88b3d2 (seal). The R5 re-freeze did not touch the anchor.

## 2. Source reconstruction (checked on the PDF images, pp. 5, 32, 33)
- (1.8) on PDF p.5: ν(−x,y) = c·ω_{y+1,x+1} for x,y ≥ 0, and ν(1,−1) = c. Face type (a,b) means the left boundary has a edges and the right has b (Section 1.2).
- Lemma 3.14 (3.11) and (3.14) on PDF p.33: P̂[D=d] = ν(1,−1)^{#E(d)−#F(d)} · ∏_{F∈F(d)} ν(1−r_F, ℓ_F−1).
  F(d) is the set of non-external faces, so #F(d) = Σ_{a,b} f_{a,b}(d). The proof gives 1 east step per non-face edge, with T = #E(d) and the last step being the east step.
- Typo T1 of S3 (the second line of (3.12) should read L̂(j) ≥ L̂(0)) concerns the proof only. It does not affect the statement. The final formula (3.14) is not affected.

Lean statement: `μ {ζ | firstBead ζ = some ⟦M⟧} = ν{east}^(n − Σᶠ faceCount) · ∏ᶠ ν{face (b−1) (a−1)}^faceCount(a,b)`.

### Adversarial checks
1. **Exponent of ν(east).** `n − ∑ᶠ p, faceCount M p.1 p.2` is #E − #F: n counts edges of `Rep n ℓ r` (2n darts), and faceCount counts non-external faces only (`¬ IsOuter`).
   - The nat subtraction does not truncate. For a bead, #F = E − V + 1 ≤ E − 1 since V ≥ 2.
   - Single edge: n = 1, no faces, giving ν(east)^1, which matches T = 1.
   - The closing east step is included in the exponent as in the paper (#E−#F counts all non-face steps in [0,T]).
   - The `finsum` over `ℕ+×ℕ+` has finite support (finite map), so it is not collapsed to 0.
2. **Orientation of face indices.** `Step.face x y` is the step (−x,y), and `nuMass (face x y) = c·ω_{y+1,x+1}` (`Weights_nuMass.lean`), as in (1.8).
   - Paper: ν(1−r_F, ℓ_F−1) means x = r−1 and y = ℓ−1, so the mass is c·ω_{ℓ,r}.
   - Lean: p = (a,b), `face (b−1) (a−1)` gives x = b−1 and y = a−1, so the mass is c·ω_{a,b}. Here faceCount's (a,b) must be (left length, right length).
   - `faceType` = (# non-tail darts, # tail darts) on the faceSucc cycle. Faces are on the left of darts (`faceIdOfDart`). Forward darts with the face on their left form the right boundary, and the backward darts form the left boundary.
   - So (a,b) = (left, right), as in paper Section 1.2. The two orientations agree and there is no reversal. A swap would give ω_{b,a}, and only the Lean form matches the paper.
3. **`firstBead` and the paper's D.** `firstCutIdx` takes the least i ≥ 1 such that left-boundary vertex i is a cut vertex, i.e. also on the east/right boundary, and the least j for the same vertex. This is "first subsequent cut vertex of the left and right boundaries" in the paper's order.
   - `SideEdgesHalf ζ (leftBdyEdges i ∪ rightBdyEdges j) true` = the edges of P, plus the edges of the faces reachable by dual adjacency from the left of P-edges without crossing P. The left faces of the left-segment edges are external (`none`), so the enclosed faces come from the right segment (left of λ_0 ∪ β^R). This is the finite submap between the source and the cut vertex.
   - `KSubDM … ∅ (2*e0)`: the restriction of the stage map `stageN ζ k` for all large k, with the external face the one containing dart 2·e0 (the first left-boundary edge, forward dart, face on its left). This matches the convention in the task ("external face contains left boundary segment on its left").
   - `MAll.ofRel` returns `some` only if exactly one class qualifies (no choice, no default), so `firstBead = some ⟦M⟧` is the class of D in `M_{n,ℓ,r}`.
   - `IsBead` matches Def 3.13 (bipolar, boundary paths meet only at source and sink). A single edge qualifies. `n ≥ 1` comes via `IsBipolar`.
   - The class key (n,ℓ,r,⟦M⟧), with `isoSetoid` the dart-relabeling isomorphism preserving the marked outer dart, is the paper's d.
4. **Quantifiers.** ∀ W, ∀ μ with `IsQuadrantLaw W 0 μ` (x = 0 is the start with L̂(0) = 0; `U(0)=1`), ∀ bead M. This is as in the paper ("every finite bead d").

## 3. Five-bin table
| Binder | Type | Bin | Citation |
|---|---|---|---|
| W | Weights | STANDING | (1.3)-(1.5), standing assumptions on Ω (Weights fields nonDiag, sum_left, sum_right, moment, η) |
| μ | Measure (ℕ → Step) | TYPING | the law P̂_{(0,0)} of the step sequence |
| hμ | IsQuadrantLaw W 0 μ | SOURCE | defines P̂_{(0,0)} via (3.3)-(3.4) (h-transform, cylinder sets); a predicate, not a package of results |
| n | ℕ | TYPING | size index of M_{n,ℓ,r} |
| ℓ | ℕ | TYPING | left boundary length |
| r | ℕ | TYPING | right boundary length |
| M | Rep n ℓ r | TYPING | representative of d (Def 1.3) |
| hM | IsBead M.1 | SOURCE | "for every finite bead d" (Def 3.13) |

Counts: SOURCE 2, STANDING 1, TYPING 5, RULED 0, EXCESS 0. Expanded bundles: `Weights` (fields (1.3)-(1.5) only), `IsQuadrantLaw` (a cylinder identity only), `IsBead` (`IsBipolar` plus the vertex condition). No hidden premise.

## 4. Inhabitation
- `exists_unique_quadrantLaw` (SEALED, `∀ W x, ∃! μ, IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ`) gives such a μ for every W. `IsQuadrantLaw` alone already pins μ down (unique), so no probability hypothesis is missing.
- The single-edge map is a bead. Its right side is ν(east) = c = (1+Σω)^{-1} > 0 (the Σω is finite by the moment condition), so the conclusion is not trivially 0 = 0. I did not construct a single-edge `Rep` term in Lean (not done). Positivity of c is argued from the field `moment`, not compiled.
- Transient probe `lake env lean .lake/probes/AU-B/p.lean`: an `example` at the independently reconstructed exact type, with body `BipolarBusemann.lemma_3_14 W μ hμ n ℓ r M hM`, elaborates with no errors, and `#check exists_unique_quadrantLaw` also succeeds. The probe is deleted.

## 5. Seal
- `git diff 8d25a12 d88b3d2 -- BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`: the only hunk is `by sorry` becoming `by exact BipolarBusemann.Internal.lemma_3_14 W μ hμ n ℓ r M hM`.
- `lake build BipolarBusemann.Frozen.Anchors.lemma_3_14` gives "Build completed successfully (18902 jobs)", with only a longLine style warning.
- `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.lemma_3_14 BipolarBusemann.lemma_3_14` gives `{"axioms": ["propext","Classical.choice","Quot.sound"], "nonstandard": []}`. No sorryAx.

## 6. Provider sanity
- `Internal/Anchors/lemma_3_14.lean` (54 lines) is `Quadrant.lemma_3_14_of_links Quadrant.beadStageLink Quadrant.beadNoEarlierCut ...`. `BeadStageLink` and `BeadNoEarlierCut` are `Prop` defs used as parameters of `lemma_3_14_of_links`, and they are discharged by the proved theorems `beadStageLink` (`BeadStageLink.lean:33`) and `beadNoEarlierCut` (`BeadLinkCut.lean:180`). `BeadCriterion` is derived by `beadCriterion_of_links`, not assumed. No smuggled hypothesis: the provider theorem has the same binders as the anchor.
- `grep sorry|axiom|native_decide|opaque|maxHeartbeats` over the provider and `Bead*.lean` (3000 lines in total, 21 files, all ≤ 429 lines) gives no hits.
- A transitive import closure of the provider (342 modules) contains exactly one frozen anchor, `exists_unique_quadrantLaw`, which is SEALED. No DRAFT_SORRY anchor or provider is imported.
- No DLQG1 import and no Apache or copied headers appear in the Bead files or the provider, so there is no `PROVENANCE.md` gap.

## Findings
- None blocking. Two minor remarks.
  1. The long-line style warning at `Frozen/Anchors/lemma_3_14.lean:52` is cosmetic, and the frozen file cannot be edited.
  2. The exponent uses nat subtraction. It is safe because #F ≤ n−1 for any bipolar map, as shown above.
- The semantic closure definitions (`firstBead`, `firstCutIdx`, `SideEdgesHalf`, `LeftFacesHalf`, `KSubDM`, `MAll.ofRel`) were re-read in full. Their bytes agree with the frozen versions and the M1 audit. The residual risk that `firstBead` is a different set of the same law is excluded by the proof itself, which derives the law from the cone-walk (Lemma 3.8) structure.
