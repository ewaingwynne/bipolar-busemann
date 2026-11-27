# AU-LC: audit of sealed `BipolarBusemann.prop_2_11_limit_properties` (Prop 2.11, third statement)

Auditor: fresh Sonnet. Read-only except this report. Commit audited: 77e4ca5 (seal 68a5fa9, baseline 8d25a12).

## Pin
- Manifest `thm.prop_2_11_limit_properties.v1`, state SEALED, source paper.txt:L927-929, abi_sha256 5955a09b...f962d5.
- `leanprobe.py abi` returned abi_sha256 5955a09b1076bd8a5b7b946a7f851f6986f26d05b7783b69c0eafb59f8f962d5: MATCH.
- `git diff 8d25a12 HEAD --stat -- Frozen/Infinite Frozen/Local Frozen/Walk`: empty, so the definition bytes (Vtx, Glue,
  instQuiverVtx, endId, edgeEnd, ballOfPlane, LocalMap, IsLocallyPlanar, IsInfinite) are unchanged since the AU-M1-defs audit. I
  re-read Vtx, Glue, instQuiverVtx, IsLocallyPlanar and IsInfinite in full anyway.

## Source reconstruction
Paper L927-929: the local limit (M_{-inf,inf}, lambda_0), which is the infinite KMSW construction of Def 2.9 applied to the
bi-infinite walk Z, is "an infinite bipolar-oriented map with no sink and no source". Def 1.1: bipolar = acyclic with at most
one source and one sink. So "no sink and no source" on an acyclic map gives: acyclic, and every vertex has an incoming and an
outgoing edge. Frozen conclusion, a.s. in xi ~ lawZ: (1) ballOfPlane xi 0 = some x with x locally planar and infinite;
(2) every vertex of Vtx xi has an incoming and an outgoing edge; (3) every closed quiver path has length 0.

## DECLARATION_FIDELITY: PASS

### Adversarial checks
- Vtx xi = Quot (Glue xi) on Z x Bool (edge endpoints of all lambda_j, j in Z). Glue p q holds iff there is a <= min(p.1, q.1)
  with endId equal in the stage started at a. Vertex ids are persistent (Lemma 2.7(3)), so this is "same vertex of m_{a,inf}
  for some a", i.e. the increasing union of Def 2.9. The Quot takes the generated equivalence, and `glue_mono` (used in
  `eqv_glue`) makes it start-independent.
- Over-gluing would create cycles and break (3); under-gluing would break (2) (a vertex would see only one incident edge). A
  gluing that made both conjuncts easier at once does not exist, and (2) and (3) are proved on the frozen Glue itself. Vertices
  with no incident lambda_j do not exist in the carrier: every vertex is an endpoint of some lambda_j, so (2) is not vacuous.
- Quiver: Hom v w = {j // [(j,false)] = v and [(j,true)] = w}, so edges are exactly the lambda_j, with multiplicity (loops
  and multi-edges are allowed). Conjunct (3) is about all paths in this quiver. It is not weakened by restriction to a
  sub-quiver, since the quiver is the full edge set.
- Proof of (3) (`PropsGlue.vtx_no_cycle`): lifts a closed path to a single stage start a (path_lift, eqv_glue), then applies
  `acycAll` to the finite stage map. It needs no a.s. hypothesis: acyclicity of the finite bipolar stages is deterministic
  (consistent with the paper). It does not use an extra premise.
- "Locally planar": every radius-r ball class is that of a connected rotation system of Euler characteristic 2 (RFMap
  with IsPlanar). "Infinite": balls have unboundedly many darts. LocalMap points are locally finite flagged rotation systems
  by construction (docstring and type), so local finiteness is built into the carrier of conjunct (1). The paper's "infinite
  bipolar-oriented map" has no further explicit property. Both readings are faithful.
- Residual (not a failure, record only): conjunct (1) is about the ball sequence of `ballOfPlane`, and conjuncts (2)-(3) are
  about the quiver on Vtx xi. The link "same map" is only that both are built from the same xi; there is no frozen
  statement identifying the two. This is the project's chosen carrier split (AU-M1-defs, AUTO-9 / R4), the paper has no
  formal object tying them either, and it does not make any conjunct easier. Local finiteness of the quiver (finite degree)
  is not asserted for Vtx xi (the paper does not claim it in this sentence); the ball-side LocalMap does carry it.
- Vacuity: the quantifier is "a.e. xi under W.lawZ". `lawZ` is a probability measure, shown by an instance (ExhaustMain
  `instIsProbabilityMeasureLawZ`, re-checked by `inferInstance` in a probe), so the a.e. set is nonempty. The proof also
  produces the explicit full-measure set `VertexExh xi` (from `ae_vertexExh`), on which the ball exists.

## Five-bin table
Binder inventory of `theorem prop_2_11_limit_properties (W : Weights)`:

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `W : Weights` (explicit; Weights bundles omega with assumptions (1.3)-(1.5), the standing assumption, recursively expanded; no other fields) | STANDING | paper.txt:L918-919 (Prop 2.11 hypothesis (1.3)-(1.5)); AU-M1-defs |
| 2 | xi : Z -> Step (bound by the a.e. quantifier, not a hypothesis) | TYPING | Def 2.9, Z bi-infinite with increments in I |
| 3 | v, w, p (bound inside the conclusion) | TYPING | conclusion variables |

Counts: SOURCE 0, STANDING 1, TYPING 2 (bound variables), RULED 0 (R4 only fixes carriers), EXCESS 0.
No instance binders, no implicit binders, no bundles or Prop aliases other than `Weights`. The "for some l, r and sequence
n_k" quantifiers of Prop 2.11 belong to the other two statements (the walk construction does not depend on them, paper
L933-936). Result: no EXCESS.

## Exact-type probe and seal
- Probe (`.lake/probes/AU-LC/t.lean`, deleted): `example (W : Weights) : <independently written type> :=
  BipolarBusemann.prop_2_11_limit_properties W` elaborates with no errors; `example : IsProbabilityMeasure W.lawZ :=
  inferInstance` elaborates.
- `git diff 8d25a12 68a5fa9 -- Frozen/Anchors/prop_2_11_limit_properties.lean`: only `by sorry` replaced by
  `by exact BipolarBusemann.Internal.prop_2_11_limit_properties W`. SEALED proof-body only.
- `python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.prop_2_11_limit_properties BipolarBusemann.prop_2_11_limit_properties`:
  `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`. The `#print axioms` in the probe agrees.
- No full build was run (disk 15 GB free); the existing .olean files were used.

## Provider sanity
- `Internal/Anchors/prop_2_11_limit_properties.lean` (59 lines): `filter_upwards [Exhaust.ae_vertexExh W] with xi hV` and then
  three provider theorems: `PropsMain.limit_exists_planar_infinite hV`, `PropsInOut.vtx_in_out xi hV v`,
  `PropsGlue.vtx_no_cycle xi v p`. The only hypothesis is `VertexExh xi` (every edge endpoint is eventually off the outer
  cycle), and it is itself proved a.s. (`ae_vertexExh` from `vertexExh_of_oscZ` via the oscillation event 2.10, which is not
  assumed). This is the source's own proof step (Q1 in S2: the paper does not prove it, the project does), not a smuggled premise.
- grep for `sorry|axiom` in Props*.lean and Exhaust*.lean: none. No import of any Frozen/Anchors or Internal/Anchors module
  from the Props*, Exhaust*, Ball*, or Infinite providers (grep empty). Axioms standard.

## Verdict lines
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0, STANDING 1, TYPING 2, RULED 0, EXCESS 0
INHABITATION: PASS (lawZ is a probability measure; a.s. set includes VertexExh xi; probe elaborates)
SEAL: PASS (proof-body-only change from 8d25a12 to 68a5fa9; ABI hash matches)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

Findings: none blocking. Note only: the ball (conjunct 1) and the quiver (conjuncts 2-3) are tied through the shared xi,
not by a theorem; local finiteness of the Vtx quiver is not asserted.
