# Brief G78: Lemma 3.14, the law of the first bead (packets G7 and G8), provider of `lemma_3_14`

## Goal

Prove the frozen anchor `lemma_3_14` (`BipolarBusemann/Frozen/Anchors/lemma_3_14.lean`) in its registered provider:
- module `BipolarBusemann.Internal.Anchors.lemma_3_14`;
- export `BipolarBusemann.Internal.lemma_3_14`, with exactly the anchor's statement.

The statement says: under `μ` with `IsQuadrantLaw W 0 μ`, for every bead `M : Rep n ℓ r`,
`μ{firstBead ζ = some ⟦M⟧} = ν(east)^(n − #faces) · ∏ ν(face (b−1)(a−1))^{f_{a,b}}`.

Read `review/plans/section34-design.md` §4.3 (steps S314.1–S314.5) and packets G7 and G8 in §8.1. The design scheduled
this as the first §3 anchor (Q-D5). G2's regeneration is not needed for this anchor; check §4.3 and confirm.

## Proved material (committed; read the signatures)

- **G01** (`Internal/Quadrant/Structure*`):
  - G0 structure: `ae_tendsto_L`, `ae_R_unbounded`, `ae_no_missing_edges`, `ae_leftBdy`, `ae_rightBdy`.
  - `lemma_3_8_iff` (both halves), `lemma_3_8_second` (stage `m` at a cut time: `UR = LL = []`, all edges present,
    source 0, sink `λ̂_n^-`), `bead_vertex_iff`, `cut_property`.
- **P33** (`Internal/Quadrant/*`): `lemma_3_8_forward`, `QInv`, `UL_stable`, `ae_L_nonneg`.
- **Sealed chain:**
  - `exists_unique_quadrantLaw` (W1: `isQuadrantLaw_Phat`, `Phat_forever_ge_frozen`, which is Lemma 3.10 with general
    `s`);
  - `thm_2_5` and `cor_2_6` (`Thm25*`, `Cor26*`: `coneEquiv`, `prod_nuMass`, `faceCount_kmap`, `weightRep_eq_of_kiso`);
  - `prop_3_3`.
- **Generic** (`Infrastructure/Walk/CondWalk/*`): `Phat_cyl`, `Phat_inter_Fnn` (Markov at a deterministic-length cylinder
  event).
- **Frozen**: `Frozen/Quadrant/*`, `Frozen/Infinite/{firstBead,firstCutIdx,leftBdyEdges,rightBdyEdges,SideEdgesHalf,KSubDM,...}`,
  `Frozen/Geodesic/IsBead`, `Frozen/Maps/*`. `firstBead` was not changed by R5; `SideEdgesHalf` is still the boundary-start
  version.

## Deliverables (names indicative; rule 12)

1. **G7 (S314.1–S314.3).**
   - `T := min{n ≥ 1 : λ̂_n^- is a cut vertex different from earlier ones}` is a.s. finite (`prop_3_3` or
     `ae_infinite_AB`).
   - `firstBead ζ = some ⟦KMSW(ζ|[0, T−1])⟧`, i.e. the frozen `firstBead` (via `firstCutIdx`, `KSubDM`, `MAll.ofRel`) is the
     class of the stage map `stageN ζ (T−1)` (`lemma_3_8_second`).
   - Bead criterion:
     `{firstBead = d} = {KMSW(ζ|[0,T−1]) = d} ∩ {ζ_T = east} ∩ {L̂(j) ≥ L̂(T) for all j ≥ T}`. The minimality of `T` is
     equivalent to `A_n ∩ B_n` failing for all `n < T` (`lemma_3_8_iff`).
   - `T = #E(d)` on the event (Lemma 2.7(1)).
   - Oracle: `tools/ref/quadrant.py bead` reports 76093/76093.
2. **G8 (S314.4–S314.5).**
   - Probability identity: `P̂[D = d] = P̂[E ∩ step] · P̂_{Ẑ(T)}[L̂ ≥ L̂(T) forever]`. Here `E ∩ step` is a deterministic-length
     cylinder: the unique walk of `d` (Thm 2.5 injectivity) followed by an east step.
   - The two factors: `P̂[L̂ ≥ L̂(T) forever] = 1/U(L̂(T))`, by Lemma 3.10 with `s = 0`; and
     `P̂[E ∩ step] = ν(walk) · U(L(T))/U(0)`, by (3.4).
   - The `U` factors cancel, and `U(0) = 1`.
   - `ν(walk) = ν(east)^(#E − #F) · ∏ ν(face …)^{f}`: S1 dictionary, `prod_nuMass`, `faceCount_kmap`. Check the exponent
     bookkeeping against the frozen statement (`n − ∑ᶠ faceCount`, with the closing east step included). The design
     notes typo T1 of S3 for (3.12); follow the PDF.
   - Oracle: `quadrant.py renewal`, to 1e-14.
3. **Provider proof** of `lemma_3_14`. For a bead class that is not a first bead of any ζ, the left side must also come out
   right: check that every bead `d` arises, or that both sides are 0.

## Testing, placement and validation

- Test first with `tools/ref/quadrant.py bead` and `renewal`.
- Placement:
  - new modules `BipolarBusemann/Internal/Quadrant/Bead*.lean`;
  - the provider stub `Internal/Anchors/lemma_3_14.lean` is the ONLY existing file you may edit; replace its body;
  - files ≤ 1500 lines, with module headers.
- Sealed anchors and provider chains are allowed imports. Never import a DRAFT_SORRY anchor or another provider.
- Validation:
  - `lake build` per module and of the provider;
  - a probe copy of the frozen anchor with body `Internal.lemma_3_14 W μ hμ n ℓ r M hM` elaborates;
  - `#print axioms`;
  - grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/Quadrant/Bead*.lean`, `Internal/Anchors/lemma_3_14.lean`, and `.lake/probes/g78/`. Another worker
writes `Internal/Transport/*`.

## Stop condition and report

Stop when the provider is proved, or after 4 hours. Land G7 first.

Report: files, signatures, approach, commands and outputs, axioms, and whether G2 was needed.
