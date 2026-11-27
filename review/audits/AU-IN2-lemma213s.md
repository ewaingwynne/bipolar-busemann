# AU-IN2: audit of `BipolarBusemann.lemma_2_13_submap` (Lemma 2.13, second part)

Auditor: fresh Sonnet. Manifest entry `thm.lemma_2_13_submap.v1`, state SEALED. Source: `paper.txt:L979-985`, checked against `source/busemann.pdf` p.17-18 (page images read: lemma statement, definition of beta_n^L, beta_n^R, proof).

## Pin
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_13_submap BipolarBusemann.lemma_2_13_submap` gives `abi_sha256 = 47eecbeb...76c9d8d`, equal to the manifest value.
- `python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json` gives `FROZEN-ANCHOR GUARD OK` (file hashes, closure hashes, one owner per file).
- `git log -- .../lemma_2_13_submap.lean`: 8d25a12 (freeze), d2b39b5 (seal). Seal commit = d2b39b5.
- Closure definitions (LeftFacesPlane, RightFacesPlane, FaceAdjPlane, faceSidePlane, pathTimes, betaL, betaR, faceLeftOf, faceRightOf, faceIdOfDart, planeLim) are covered by the guard above, so they are byte-identical to the manifest baseline and bind to AU-M1-defs. They were also re-read in full (below). (`stage.lean` changed since 8d25a12 only in a docstring line range, `L847-856` to `L847-861`; the manifest guard passes, so the manifest was updated by the orchestrator accordingly; not meaning-bearing.)

## Reconstruction (from the PDF)
Lemma 2.13, second part: a.s., for all n in Z, M_{n,inf} (resp. M_{-inf,n}) is the submap of M_{-inf,inf} of the vertices, edges and faces weakly to the left (resp. right) of beta_n^L u {lambda_n} u beta_n^R; vertices on the path stay vertices; edges of {lambda_n} u beta_n^R (resp. {lambda_n} u beta_n^L) are edges; edges of beta_n^L (resp. beta_n^R) are missing edges. beta_n^L(k), k>=1, enumerates the leftmost directed path from -inf to lambda_n^- in reverse; beta_n^R(k), k>=1, the rightmost path from lambda_n^+ to inf. Convention (Def 2.9, L955): lambda_n is the n-th edge, so edges of M_{n,inf} are the lambda_t, t >= n (non-missing), those of M_{-inf,n} the lambda_t, t <= n. Quantifier order: a.s. outside, for all n inside (the proof fixes n, and the a.s. event is the n-uniform oscillation event, S2-P3(i)).

## Definition read-through
- `pathTimes ξ n = {n} u {betaL times} u {betaR times}`: the edge times of beta^L u {lambda_n} u beta^R. OK.
- `betaL ξ n k = leftInPathPlane ξ (k-1) (n,false)`: k-th edge of the leftmost incoming path at lambda_n^- (reverse direction), 1-based. `betaR ξ n k = rightPathPlane ξ (k-1) (n,true)`: 1-based, from lambda_n^+. Matches PDF indexing.
- `faceSidePlane ξ t right`: double limit (a -> -inf, k -> inf) of `faceIdOfDart` at dart `2*lamId + (right?1:0)` of stage (a,k); faces are identified with the time of the face step whose new active edge lambda_j is the first edge of its left boundary (`rl.2.head?`, mapped through `edgeTime`). Dart 2e is the forward dart, so `faceIdOfDart` (the face on the left of the dart) gives the left face of the edge for `right=false`, the right face for `right=true`. `none` for the external face / no recorded face; in the plane (Exh) it never occurs (proved in FaceEx), so no off-source fallback is relied on.
- `FaceAdjPlane ξ P j j'`: exists edge t not in P with left face j and right face j'. `LeftFacesPlane ξ P`: faces reachable by the symmetric closure of FaceAdj from a face on the left of an edge of P; `RightFacesPlane` the same from right faces of P-edges. These are the faces strictly on the left/right of the path, as dual-connected components not crossing the path. The external face does not occur (plane). OK.
- Face j has lambda_j on its left boundary, so lambda_j has face j on its RIGHT (jR(t) <= t < jL(t), TD). Hence the boundary case: face j with j <= n is on the right of the path, j > n on the left. Strict `n < j` for left is correct: face step n creates lambda_n itself as the first left-boundary edge of face n, which lies to the right of lambda_n.

## Five-bin table
Binder list of the anchor: `(W : Weights)` only; the other quantifiers (xi, n, k, t, j) are bound inside the conclusion.

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (structure; expanded fields omega, eta, eta_pos, nonDiag, sum_left, sum_right, moment) | STANDING | standing assumptions (1.3), (1.4), (1.5), `paper.txt:L185-229`; audited at M1 (AU-M1-defs) |

Counts: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0. No instance binders, no hypotheses, no Prop alias.

## Per-conjunct source map
- (F1) `LeftFacesPlane (pathTimes) = {j | n<j and xi j != east}`: "faces of M_{-inf,inf} that lie weakly to the left of the path" in the "faces of M_{n,inf}" sense: faces of M_{n,inf} are the face steps j > n (Def 2.9, KMSW from step n+1 on); east steps create no face (Step: `east` = (1,-1)). Paper sentence: Lemma 2.13 second part, "faces ... that lie (weakly) to the left". Time encoding is the (R-a type) identification of faces with face steps in the frozen surface. Same strength as the paper (equality, both inclusions); the statement is the paper's identification of M_{n,inf}'s face set with the left region.
- (F2) mirror: faces with j <= n and non-east for M_{-inf,n}; boundary j=n checked above.
- (F3) edges of M_{n,inf} = {lambda_t : t>=n} equals {lambda_n} u beta^R u {edges not in beta^L bordering a left face}: "edges ... weakly left", with "edges on {lambda_n} u beta_n^R are edges" and "edges on beta_n^L are missing edges". The exclusion of beta^L is needed because a beta^L edge borders a left face; the path edges of beta^R and lambda_n are added explicitly because they border right faces too. Edges not on the path and bordering a left face lie in the left region; this is the paper's "submap of edges lying left". No extra content.
- (F4) mirror, with beta^L u {lambda_n} included, beta^R excluded, right faces.
- (F5) betaL times < n and (F6) betaR times > n: not stated as a displayed sentence. They are consequences of the statement (edges of beta^L are missing in M_{n,inf} so are not lambda_t, t>=n; beta^R edges are non-missing edges of M_{n,inf} different from lambda_n by simplicity of the path, and the proof's use of (2.11): "none of the sets in the first and fourth sequence contains lambda_n"). They are the content that makes the F3/F4 time-set descriptions consistent, so they are not stronger than the source.
- Vertices: the anchor does not state a vertex clause. The paper's vertex clause is determined by the edge clause (vertices of a submap with no isolated vertices are endpoints of its edges, plus path vertices; the docstring says so). This is a slight weakening in form (paper: "vertices, edges, faces"), recorded as a finding (Minor), accepted under R4 (author approved the surface including the readings of Lemma 2.13).
- "Almost surely for all n": `ae` outside, `forall n` inside; same as the paper; countable intersection over n is harmless.
- None-faces (design 7(ii)): the F3/F4 right side requires `faceLeftOf t = some j` or `faceRightOf t = some j` with j a left face; if a face were `none` the clause would be false, i.e. the statement is stronger there, not weaker. FaceEx proves existence a.s. so this is harmless, and the theorem is proved.

Not weaker than the source on edges and faces; vertices are the only non-literal piece.

## Inhabitation
- `Exhaust.instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ` (`Internal/LocalLimit/ExhaustMain.lean:46`) for every W. `Weights` is inhabited: `LocalLimit.ConnectorExample.exampleWeights` (omega_{2,3}=omega_{3,2}=1/3, eta=1).
- Transient probe (deleted): `example (W : Weights) : <statement retyped from the audit> := lemma_2_13_submap W` compiles; `#check (lemma_2_13_submap ConnectorExample.exampleWeights)` elaborates the a.s. statement over a probability measure. `example : IsProbabilityMeasure (Weights.lawZ exampleWeights)` compiles.

## Seal
- `git diff 8d25a12 d2b39b5 -- BipolarBusemann/Frozen/Anchors/lemma_2_13_submap.lean`: the only change is `by sorry` to `by exact BipolarBusemann.Internal.lemma_2_13_submap W`. The manifest change is one line (state).
- `lake build BipolarBusemann.Frozen.Anchors.lemma_2_13_submap BipolarBusemann.Frozen.Anchors.lemma_2_15_right`: Build completed successfully (only a long-line linter warning).
- `leanprobe.py axioms ...`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.
- `leanprobe.py externals ...`: status PROVED, externals [], closure_size 60088.

## Provider sanity
- `Internal/Anchors/lemma_2_13_submap.lean` restates the statement verbatim and assembles it from `leftFacesPlane_eq`, `rightFacesPlane_eq`, `edges_right_eq`, `edges_left_eq`, `betaL_lt`, `betaR_gt` on `OscZ ξ` (a.s. from `ae_oscZ`). No hypothesis added.
- grep over TD, TDStage, FaceEx, FaceExTransport, Straddle, StraddleStage, StraddleBeta, SubmapEdges, SubmapFaces, SubmapStep: no `sorry`, `admit`, `native_decide`, `implemented_by`, `opaque`, `set_option`, `axiom`/`unsafe`.
- Only one Prop-valued def, `FaceTime` (TDStage.lean:163): a concrete predicate on a face record, not a hypothesis package; it is used inside proofs with no assumed instance at the anchor.
- No import of any `Frozen.Anchors.*` DRAFT_SORRY module (externals empty, no sorryAx in the closure). No DLQG1/DirectedDistances import in these files, so no PROVENANCE entry needed.

## Verdict
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0
INHABITATION: OK (lawZ is a probability measure for every W; exampleWeights exists)
SEAL: OK (proof-body-only change from 8d25a12)
AXIOMS: propext, Classical.choice, Quot.sound
STATUS: PROVED

## Findings
1. Minor: no explicit vertex clause (paper: "vertices, edges, and faces"). Determined by the edge clause given no isolated vertices; covered by the R4 approval. No action.
2. Note: (F5)/(F6) are derived consequences, not displayed sentences of the paper; harmless.
3. Note: the statement does not itself assert betaL/betaR are defined (`some`) for all k; that is the boundaries anchor (B4 and the R3/L3 unions). Without it F3/F4 would have degenerate readings, but the sibling anchor is sealed and audited.
4. Note: the paper has the T2 typo `lambda_0, beta_0` (L986-987), repaired in S2-T2; the anchor uses lambda_n, beta_n.
