# AU-IN8: audit of `BipolarBusemann.lemma_2_15_left` (Lemma 2.15, leftmost directed paths merge)

Auditor: fresh Sonnet. Manifest entry `thm.lemma_2_15_left.v1`, state SEALED. Source `paper.txt:L1114-1118`, proof L1120-1140 (reflection), definitions of leftmost/rightmost paths L316-333; checked against `source/busemann.pdf` p.20 and the page with the leftmost definition.

## Pin
- `leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_15_left BipolarBusemann.lemma_2_15_left` gives `aaf42645dce86e7480e91afd596a6a9695e086b2ad48e79528efeb85a86fe0ca`, equal to the manifest `abi_sha256`. `check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json`: `FROZEN-ANCHOR GUARD OK` (definition-closure hashes agree).
- Seal commit = 556a063 (latest touching the file); baseline 8d25a12. Changes in `Frozen/` after the baseline outside Anchors (stage.lean docstring-only line-range fix, Quadrant/*, new HalfPlane files) do not touch the closure semantics of `leftPathPlane` (ABI + closure hashes verified by the guard).

## Reconstruction
PDF Lemma 2.15: a.s., for all vertices x, y of M_{-inf,inf}, the rightmost paths P_x^R, P_y^R merge: exist s, t in Z>=0 (depending on x, y) with P_x^R(s+n) = P_y^R(t+n) for all n in Z>=0. "The same merging property also holds when we replace rightmost by leftmost." Proof of the left case: apply the right case to phi(x), phi(y) in the reflected map; phi maps rightmost paths of the reflection exactly to leftmost paths of M.
Lean: `leftPathPlane xi 0 p = leftOutPlane xi p.1 p.2` (time of leftmost outgoing edge at [(j,sigma)]), `leftPathPlane xi (n+1) p = (leftOutPlane ..).bind (fun t => leftPathPlane xi n (t,true))` (head of lambda_t is (t,true)). Mirror image of rightPathPlane (AU-IN7). `KState.leftOut` returns `some (d/2)` iff exactly one outgoing dart satisfies `isLeftOut`, else `none` (no default edge); `planeLim` is the double limit (inner k -> inf, outer a -> -inf), `none` when it does not exist, with no junk value. The anchor proves `isSome` for all n, so the `none` fallback is unused on the a.s. event. Elaborated type with `pp.explicit true` checked: single `ae` over `W.lawZ`, `forall p q` inside, conjunction (isSome p) /\ (isSome q) /\ exists s t : N, forall n : N, eq of `Option Int`; s, t after p, q, uniform in n. No coercion or hidden argument. Indexing 0-based vs the paper's unspecified enumeration is irrelevant because s, t are existential (same as AU-IN7).

## Five-bin table
| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (fields omega, eta, eta_pos, nonDiag, sum_left, sum_right, moment) | STANDING | standing assumptions (1.3)-(1.5), `paper.txt:L185-229`; AU-M1-defs |

Counts: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0. No instance binders, no hypotheses, no Prop alias; p, q, n, s, t, xi are bound in the conclusion.

## Per-conjunct source map
- isSome for p and q: the path from x exists forever (paper presupposes: no sink, Prop 2.11). Faithful; makes Option-valued encoding meaningful.
- merge: verbatim "exist s, t depending on x, y with P_x(s+n)=P_y(t+n) for all n". Equality of times = equality of edges.
- Vertex quantification: every vertex is some [(j,true)] (= lambda_j^+); all representatives covered, harmless.
- A.s. scope: one `ae` event for all p, q simultaneously, matching "the following almost surely holds ... for every vertex ... for all vertices".

## Definition closure
`leftPathPlane`, `leftOutPlane` (= `planeLim KState.leftOut`), `planeLim`, `KState.leftOut`, `Weights.lawZ` re-read in full (leftPathPlane, leftOutPlane, planeLim, KState.leftOut bodies as above); bytes equal the manifest hashes (guard OK) and AU-M1-defs bindings stand.

## Inhabitation
`W.lawZ` is a probability measure: transient probe `example (W : Weights) : IsProbabilityMeasure W.lawZ := inferInstance` compiles. Probe also `example (W) : <independently typed statement> := lemma_2_15_left W` compiles. Probe directory deleted.

## Seal
- `git diff 8d25a12 556a063 -- .../lemma_2_15_left.lean`: only `by sorry` replaced by `by exact BipolarBusemann.Internal.lemma_2_15_left W`.
- `lake build BipolarBusemann.Frozen.Anchors.lemma_2_15_left`: success (19170 jobs, only line-length lint warnings). `leanprobe.py axioms`: propext, Classical.choice, Quot.sound. `leanprobe.py externals`: status PROVED, externals [], closure_size 65112. `tools/quiver_scan.py`: 222 occurrences, suspicious 0, QUIVER SCAN OK.

## Provider sanity
- `Internal/Anchors/lemma_2_15_left.lean` restates the statement verbatim and calls `lemma_2_15_left_core` (`Internal/Boundary/LeftMerge.lean`).
- Core: `hR := lemma_2_15_right W.dual` (sealed). `Weights.dual` is the frozen def in `Frozen/Walk/Weights_dual.lean` (omega* a b = omega b a, eta same, all five fields proved by `Equiv.prodComm` reindexing; no sorry), so legitimate. `coup_law : W.lawZ.map Psi = W.dual.lawZ` (Coupling.lean; uses sealed `lemma_2_14` via `Reflect.lemma_2_14`, and exists_measurable_plane) with `aemeasurable_Psi` transports the a.s. event from W.dual.lawZ to W.lawZ via `ae_of_ae_map` (correct direction: event holds a.e. for the pushforward, hence for Psi xi a.e.). `ae_mirrorSel W` gives a.s. a `MirrorSel xi (Psi xi)`: a time bijection `tm` exchanging left/right out and in selectors (built from `coup_iso` and `ballOfPlane` mirror, VertexExh a.s. for both W and W.dual). Then `rightPathPlane (Psi xi) n (tm j, sigma) = (leftPathPlane xi n (j,sigma)).map tm`, and merge pulls back via `Option.map_injective tm.injective`; isSome pulled back by `simpa`. This is the paper's reflection argument, with the plane-map mirror realised through the walk coupling Psi (junk `east` walk off the plane-map event, a null set). Heads (t,true) are respected since `tm` preserves sigma (AUTO-28: mirror keeps tail).
- Grep over LeftMerge, `Internal/Transport/*`, and the anchor provider: no sorry/admit/native_decide/set_option/axiom/unsafe/implemented_by/opaque. The only anchor imported is the sealed `lemma_2_15_right`; the externals walk is empty and no sorryAx is in the closure, so no DRAFT_SORRY anchor or provider is used. No smuggled hypothesis. AUTO-27 context noted: the left anchor remains an anchor in its own right and is proved here.

## Verdict
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0
INHABITATION: OK
SEAL: OK (proof-body-only change from 8d25a12; manifest ABI and closure hashes match)
AXIOMS: propext, Classical.choice, Quot.sound (externals [])
STATUS: PROVED

## Findings
1. Note: conjuncts (1)-(2) (path exists forever) are presupposed by the paper; faithful form-only strengthening, needed for the Option encoding.
2. Note: 0-based indexing vs the paper's undefined enumeration; equivalent for the merge statement.
3. Note: `Psi` has a junk branch (`east` walk) when the plane map is absent; harmless since only a.e. behaviour is used (`aemeasurable_Psi` and `coup_law` established a.e.).
4. Note: line-length lint warnings in the frozen anchor file (cosmetic, frozen).
