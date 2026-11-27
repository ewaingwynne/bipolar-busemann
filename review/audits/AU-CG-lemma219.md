# AU-CG: audit of sealed anchors `lemma_2_19_leftmost` (.v1) and `lemma_2_19_rightmost` (.v2)

Auditor: fresh Sonnet. Date 2026-11-27. Seal commit `1412040`. Baselines: `8d25a12` (leftmost), `0f3ea9f` (rightmost v2).
Source: `source/paper.txt` L1155-1215 (Def 2.16, 2.17, (2.14)), L1255-1368 (Lemma 2.19 and proof); `review/source-audit/S2.md` P9-P12; ERRATA AUTO-12, AUTO-14, R5/AUTO-23.

## 1. Pin

- Manifest entries `thm.lemma_2_19_leftmost.v1` and `thm.lemma_2_19_rightmost.v2` (supersedes .v1; R5, AUTO-23): both `SEALED`, `NOT_SPLIT`.
- Ranges: `paper.txt:L1272-1285` (left), `L1272-1279` (right).
- Exports `BipolarBusemann.lemma_2_19_{leftmost,rightmost}`, implementations `BipolarBusemann.Internal.lemma_2_19_{leftmost,rightmost}`.
- Command: `python3 -I tools/leanprobe.py abi <Frozen module> <export>`.
  - leftmost abi_sha256 `8c40b61b...7832`: equals the manifest value.
  - rightmost abi_sha256 `a3e2ba57...65c8`: equals the manifest value.
- Frozen definition closure: `git diff 8d25a12 1412040 --stat -- BipolarBusemann/Frozen` shows no change under `Frozen/Geodesic`, `Frozen/Maps` or `Frozen/Walk`. The changes are only in `Anchors/*` (proof bodies, and the .v2 locator), `Infinite/*` and `Quadrant/*`. So every definition in both closures is byte-identical to the M1 baseline, and I bind to AU-M1-defs for those. I re-read `leftPart?`, `IsRestriction`, `IsLeftPart`, `lawMLR` and the rest in full (below).

## 2. Mathematics reconstructed from the source (before reading the proof)

Premises: XDP in {LDP, SDP}; ℓ, r ∈ Z≥1; `M_{ℓ,r}` carries positive total weight (footnote 11, replaced by `C_{ℓ,r} > 0` per AUTO-12/S2-P10); Ω satisfies the standing assumptions (1.3)-(1.5).

Conclusion: for M ~ (2.14) and P its leftmost (resp. rightmost) XDP geodesic from source to sink, `M^L` and `M^R` (the closed submaps weakly left and right of P, including P) are conditionally independent given |P| = h. In the paper's proof this holds for every h with P[|P| = h] > 0.

Printed conclusion is the independence only. The extra first conjunct (a.s. `isSome`) is AUTO-14, a strengthening that is true and needed for the `Option`-valued encoding.

## 3. Declaration fidelity: adversarial checks

### 3.1 `M^L`, `M^R` are the submaps left and right of P, with the right root and outer face

- `faceOf M d = ⟦d⟩` under `faceSucc`, the face on the left of d.
  - `leftLen` counts tail darts on the outer face (outer on their left); `rightLen` counts non-tail darts on the outer face.
  - `faceType` is (#non-tail, #tail) on the face cycle, i.e. (left boundary length, right boundary length) of the face.
  - These are mutually consistent with `faceOf` = left face. A global reflection would be a consistent mirror, so no error is possible from that source.
- `LeftFaces M P` = non-outer faces reachable by `FaceAdj` (dual adjacency across edges with neither dart in P, never through the outer face) from `faceOf d`, d ∈ P. This is the faces left of P.
  - For a simple source-sink path in a disc, each connected component of the left region touches P, so no left face is missed by excluding the outer face.
  - `RightFaces` is seeded by `faceOf (edgeInv d)`, which is the face right of P.
- `SideDarts M P left` = darts of P in both orientations and both orientations of every dart bounding a face of the chosen side. This is the closed side including P.
- `IsLeftmostGeodesic`: P is an XDP geodesic and every XDP geodesic Q has all darts in `SideDarts M P false` (closed right side). This is the paper's "weakly to the right of P", and S2-P9 explains the three-path region reduces to this for source/sink. `IsRightmostGeodesic` uses `SideDarts M P true`. Correct mirror.
- `IsRestriction M M' ι` requires:
  - `ι` commutes with `edgeInv`;
  - the rotation of M' is the first return of the rotation of M to `range ι` (the true restricted map, submap embedding);
  - `missing` and `tail` are pulled back.
- `IsLeftPart X M x`: ∃ leftmost P, ∃ M' with `IsRestriction M M' ι`, range ι = `SideDarts P true`, every reversed P-dart `edgeInv d` lies in the outer face of M', and the class of x contains an isomorphic M''.
  - The outer face of the left piece is the face containing the reversed P darts, i.e. the face on the right of P (the complement of the left region). That is the correct root face. Its boundary is M's left boundary (ℓ tail darts, since the outer-dart set of M' also contains M's left boundary) together with the reversed P darts (h non-tail darts). So M^L ∈ `M_{ℓ,h}`, as in the paper's proof.
  - `IsOuter` is the orbit of the marked dart, so the outer face of M' is determined by "contains edgeInv d" (P is nonempty because source ≠ sink for ℓ, r ≥ 1). `DIso` compares outer faces, not marked darts.
  - Root: source and sink are unique and on the outer face (`IsBipolar`), and `Mnlr` is rigid (S1-P3). So the outer face determines the root.
- `IsRightPart`: range = `SideDarts P false`, and P darts themselves lie in the outer face (the face on the left of P). So M^R ∈ `M_{h,r}`. Correct.
- `IsLeftPartOfRightmost` and `IsRightPartOfRightmost` have the same bodies with `IsRightmostGeodesic`. They use the same side convention (M^L is the left of P and M^R the right of P), which is the paper's "same holds verbatim if P is the rightmost XDP geodesic" (L1278-1279). The paper's reflection argument does not change which side is called M^L.
- `leftPart?`, `rightPart?`, `geodLen?`: `if ∃! x then some choose else none`.
  - The `none` branch is not a fallback value. The first conjunct (proved) shows it is a.s. never taken, indeed everywhere (`parts_spec`).
  - Well-definedness (∃!) is therefore proved for every class, not assumed.
  - `geodLen?` is the unique length of an XDP geodesic (`IsXDPGeodesic` = directed dart path source-to-sink with `XDPKind.dist s t = length`).

### 3.2 The conditioning is the paper's claim

`cond μ S T` with `S = geodLen?⁻¹{some h}`: `cond μ S (A' ∩ B') = cond μ S A' * cond μ S B'`, i.e. P[M^L ∈ A, M^R ∈ B | |P| = h] = product, for all h : ℕ and all A, B. For P[|P| = h] = 0, `cond` is the zero measure and both sides are 0, so there is no extra content; for P[|P| = h] > 0 this is exactly the paper's claim. `MLR ℓ r` carries the ⊤ σ-algebra (`instMeasurableSpaceMLR`), so all sets are measurable and `cond_apply` is unconditional.

### 3.3 Law: `Weights.lawMLR`, `massMLR`

`lawMLR = C⁻¹ • Σ_m c^{s(m)} ∏ ω^{f(m)} δ_m`, with `C = massMLR = Σ_m c^{s(m)} weight(m)` in ℝ≥0∞.
- This matches (2.14), with c = (1 + Σω)⁻¹ (`Weights.c`).
- It is a probability measure iff 0 < C < ∞. Finiteness is Lemma 2.18 (sealed). If C = 0 or ⊤ the law is the zero measure and the statement is trivially true, so there is no soundness issue.

### 3.4 Premise `C_{ℓ,r} > 0` (AUTO-12)

`hC : 0 < W.massMLR ℓ r` is the literal footnote-11 premise. The provider does not use it, nor `hℓ`, `hr` (the theorem holds for all ℓ, r; a weaker-than-needed hypothesis set, not a smuggle). The paper's footnote-10 hypothesis ("M_{ℓ,r} not empty") is the rejected reading. S2-P10 shows it is always true and insufficient. Faithful.

## 4. Five-bin table (identical for both anchors)

| # | Binder | Type / role | Bin | Citation |
|---|---|---|---|---|
| 1 | `W` | `Weights` | STANDING | (1.1), (1.3)-(1.5) fixed for the whole paper (paper.txt:L185-229) |
| 1a | `W.ω` | ℕ+→ℕ+→ℝ≥0 | STANDING | (1.1) (ω ≥ 0 encoded by ℝ≥0) |
| 1b | `W.η`, `η_pos` | η > 0 | STANDING | (1.5) |
| 1c | `W.nonDiag` | ∃ a ≠ b, ω_{a,b} ≠ 0 | STANDING | (1.3) |
| 1d | `W.sum_left`, `sum_right` | two sums = 1 | STANDING | (1.4) |
| 1e | `W.moment` | (a^{2+η} + b^{2+η}) ω summable | STANDING | (1.5) |
| 2 | `xdp` | `XDPKind` (ldp / sdp) | TYPING | "Fix XDP ∈ {LDP, SDP}" (Lemma 2.19) |
| 3 | `ℓ`, `r` | ℕ | TYPING | ℓ, r ∈ Z≥1 |
| 4 | `hℓ : 1 ≤ ℓ`, `hr : 1 ≤ r` | | SOURCE | Lemma 2.19 "any ℓ, r ∈ Z≥1" |
| 5 | `hC : 0 < massMLR ℓ r` | | RULED | AUTO-12 (footnote 11); S2-P10 |
| 6 | `h : ℕ`, `A B : Set (Option MAll)` | bound in the conclusion | TYPING | conclusion quantifiers (h any length; events of M^L, M^R) |
| 7 | instance binders | none (`MeasurableSpace (MLR ℓ r)` is the project instance, ⊤) | n/a | |

Counts: SOURCE 2, STANDING 7 (fields of `Weights`: ω, η, η_pos, nonDiag, sum_left, sum_right, moment), TYPING 4 (xdp, ℓ, r, the h/A/B events), RULED 1, EXCESS 0.
Result: **no EXCESS**. The `Weights` fields are exactly (1.3)-(1.5); no gate, result or estimate is packaged in.

Conclusion comparison to the paper:
- first conjunct: AUTO-14 strengthening;
- second conjunct: the paper's claim for all h (the paper reduces to P[|P| = h] > 0).
- No window or constant dependence is involved.

## 5. Transient checks

Probe `.lake/probes/AU-CG/P1.lean` (deleted afterwards), run with `lake env lean`.

- Exact-type reconstructions (the conclusion rewritten independently with set-builder notation instead of `fun … ⁻¹'`) were closed by the frozen export `lemma_2_19_leftmost W xdp ℓ r hℓ hr hC` and `lemma_2_19_rightmost …`. Both compile.
- Inhabitation:
  - `weight W.ω ⟦oneEdgeRep⟧ = 1` for every W (the one-edge map has no inner face; `faceCount = 0`).
  - `0 < W.massMLR 1 1` for every W, from `c_pos` and `ENNReal.le_tsum` at the one-edge class; axioms `[propext, Classical.choice, Quot.sound]`.
  - `#check lemma_2_19_leftmost exampleWeights .sdp 1 1 le_rfl le_rfl (mass_pos _)` and `lemma_2_19_rightmost exampleWeights .ldp 1 1 …` both elaborate to the full conclusion at the concrete weights `exampleWeights` (ω₂,₃ = ω₃,₂ = 1/3, η = 1, which satisfy (1.3)-(1.5)). So all hypotheses are satisfiable.
- Non-vacuity of the conclusion at the real objects: `CutGlue.leftPart_glueOneEdge`, `rightPart_glueOneEdge`: `leftPart? X ⟦glue⟧ = some oneEdgeClass`; `geodLen_glueOneEdge`: `geodLen? X ⟦glue⟧ = some 1`. So `leftPart?`, `rightPart?`, `geodLen?` really take `some` values on a concrete class.
  - These examples are trivial (the one-edge map has `SideDarts = univ`). They do not discriminate left from right. The orientation argument of section 3.1 is therefore by reading the definitions, which are unchanged since M1.
  - Finiteness `C < ∞` needs sealed Lemma 2.18 and is not re-derived in the probe.

## 6. Seal

`git diff 8d25a12 1412040 -- Frozen/Anchors/lemma_2_19_leftmost.lean`: one line (`by sorry` → `by exact BipolarBusemann.Internal.lemma_2_19_leftmost W xdp ℓ r hℓ hr hC`).
`git diff 0f3ea9f 1412040 -- Frozen/Anchors/lemma_2_19_rightmost.lean`: one line, likewise.
The v2 docstring locator (`L1283-1285` → `L1272-1279`) changed only between `8d25a12` and `0f3ea9f`, so the v2 bytes are those of the re-freeze. Prefix and suffix hashes match the manifest.

`lake build BipolarBusemann.Frozen.Anchors.lemma_2_19_leftmost BipolarBusemann.Frozen.Anchors.lemma_2_19_rightmost`: "Build completed successfully" (cached; only a long-line style lint warning).

`python3 -I tools/leanprobe.py axioms`:
- leftmost: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`
- rightmost: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`

## 7. Provider sanity

- Providers `Internal/Anchors/lemma_2_19_{leftmost,rightmost}.lean` (54 and 57 lines) are short assemblies.
  - Their statements are the same as the frozen ones and call `CutGlue.lemma219_leftmost` / `lemma219_rightmost` with no extra premises.
  - The leftmost one is `key_lemma` (W(S_h)·W(S_h ∩ A' ∩ B') = W(S_h ∩ A')·W(S_h ∩ B')) plus `cond_apply` and the degenerate-mass lemma `inv_mul_factor`.
  - The rightmost one is the leftmost one for `W.dual` and `mirrorMLR`, with `lawMLR_dual`, `…_mirrorClass` and `cond_preimage_equiv`.
- The `CutGlue` chain: 91 files, 15,774 lines (208 Internal modules, 36,609 lines, transitively).
  - `grep` for `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `opaque`, `maxHeartbeats` over `CutGlue`, `Mirror` and the two providers: none.
  - Prop-valued structures: `CutSetup`, `SeamCfg`, `AbsGlue`, `IsMLCls`, `IsMRCls`, `IsMLRep`, `IsMRRep`.
    - These are internal data bundles.
    - The final theorem has fixed assumption-free type and contains no such premise: any package would have to be discharged inside the proof, and the axiom closure is clean. Non-vacuity examples exist (`SeamExample`, `PartsExample`, `PiecesExample`, `ExampleOneEdge`/`TwoEdge`, `InverseExample`).
  - A smuggled hypothesis is therefore excluded by the theorem type plus axiom closure.
- Import closure computed by script over `import` lines from the two providers: 328 modules; the only frozen anchor reached is `Frozen.Anchors.prop_2_11_exists` (state `SEALED`, via `Mirror/Weighted`); no `DRAFT_SORRY` anchor and no draft provider module is reached. DLQG1 modules imported by CutGlue/Mirror/Maps are all in `DLQG1Imports.lean`.
- No CutGlue file exceeds 1500 lines.
- PROVENANCE: `SeamAcyclic.lean` (`seam_reach_lifts`, ported from DLQG1 `PlanarPathGlueBasePackage`) and `SeparationCover.lean` are attributed both in the module docstring and in `PROVENANCE.md`.

## 8. Findings (none blocking)

- F1 (nit). `PROVENANCE.md` line 10 still says "no code copied from it so far (one structural adaptation above)", while the row for `SeamAcyclic.lean` says "copied verbatim". Internally inconsistent wording; attribution itself is present. Orchestrator-owned file, not edited.
- F2 (nit). The provider docstrings still say "Quarantined while that anchor is DRAFT_SORRY".
- F3 (observation). `hℓ`, `hr` and `hC` are unused by the proof. They are source-faithful premises (SOURCE / RULED), so no failure; the statement is a (harmless) weakening of what is true. S2-P10 confirms that `hC` is the correct reading of the paper's hypothesis.
- F4 (observation). The concrete examples do not discriminate left from right: orientation fidelity rests on the audited M1 definitions (unchanged bytes) and the consistency argument in 3.1. A two-parallel-edge discriminating example (M^L = one edge, M^R = both edges) is not in the repository. It would be a cheap non-vacuity addition but is not required by the skill.

## 9. Verdicts

### `BipolarBusemann.lemma_2_19_leftmost` (thm.lemma_2_19_leftmost.v1)
```
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 2, STANDING 7, TYPING 4, RULED 1, EXCESS 0
INHABITATION: PASS (hypotheses satisfied at exampleWeights, l = r = 1; oneEdge class has weight 1; conclusion non-vacuous)
SEAL: PASS (only the proof body changed from 8d25a12; ABI matches manifest)
AXIOMS: PASS [propext, Classical.choice, Quot.sound]
STATUS: PROVED
```

### `BipolarBusemann.lemma_2_19_rightmost` (thm.lemma_2_19_rightmost.v2)
```
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 2, STANDING 7, TYPING 4, RULED 1, EXCESS 0
INHABITATION: PASS (same witnesses; OfRightmost parts have the same side convention, as the paper's "same holds verbatim")
SEAL: PASS (only the proof body changed from the re-freeze 0f3ea9f; ABI matches manifest)
AXIOMS: PASS [propext, Classical.choice, Quot.sound]
STATUS: PROVED
```
