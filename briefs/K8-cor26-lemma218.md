# Brief K8 — Corollary 2.6 and Lemma 2.18 from the sealed Thm 2.5

## Goal

Prove the frozen anchors `cor_2_6` and `lemma_2_18` (`BipolarBusemann/Frozen/Anchors/{cor_2_6,lemma_2_18}.lean`) in
their registered providers:

| Module | Export |
|---|---|
| `BipolarBusemann.Internal.Anchors.cor_2_6` | `BipolarBusemann.Internal.cor_2_6` |
| `BipolarBusemann.Internal.Anchors.lemma_2_18` | `BipolarBusemann.Internal.lemma_2_18` |

Each export must have exactly the anchor's statement. Read `review/plans/thm25-design.md` §8 for the route and
`source/paper.txt` L715–L735 (Cor 2.6, (2.4)–(2.6)) and L1205–L1245 (Lemma 2.18, (2.15)–(2.18)). The source audit is
`review/source-audit/S1.md` (S1-T1: in (2.5), `c^{#(-1,1)}` should be `c^{#(1,-1)}`) and `S2.md`.

## You may import

- the SEALED anchor `BipolarBusemann.Frozen.Anchors.thm_2_5`, or better its provider chain `Internal/KMSW/Thm25*`
  (`thm25_main`, `exists_kreps_cone`, `kreps_unique`, `inj_cone`, `exists_cone_of_class`, `markRep`), which is not
  quarantined;
- K0–K5c (`Internal/KMSW/*`) and K2 (`Internal/Maps/FaceShape*`, `rep_faceType`);
- W1 (`Internal/Walk/*`: `stepEquiv`, `lintegral_nu`, `Lstep`/`Rstep`);
- LL-A2 (`Infrastructure/Walk/FixedPath.lean`, the cylinder lemmas `infinitePi_fixedCyl`, …);
- LL-A4 (`Internal/LocalLimit/AssemblyTransfer.lean`: `twoToOne`, `measurePreserving_twoToOne`,
  `coneEvent_eq_preimage`, `lawZ_coneEvent`).

## Deliverables (names indicative; rule 12)

1. **I10, the face census.** For a cone walk `w : ConeWalk n ℓ r` and the class `c` it represents, every non-east step
   `face x y` of `w` creates exactly one inner face, and its type in the frozen `faceType` convention is the one matching
   `ν(face x y) = c · ω_{y+1, x+1}`. Check the frozen `Weights.nuMass`, `faceType`, `faceCount` and `weight` against
   each other and use whatever orientation makes the product formula true.
   - Prove `faceCount c a b = #{j | w_j = face (b−1) (a−1)}`, or the correctly oriented variant.
   - Use K1K3's face list (`kmap_numInnerFaces`, `s.faces`) and the per-step face types recorded by the state
     (`faceTypes`), transported through `KIso`/`DIso`.
2. **Product formula.** `∏_j ν{w_j} = W.c^{n−1} · weight W.ω c`, with `#east + #face = n − 1`.
3. **Finiteness and cylinder decomposition.**
   - `ConeWalk n ℓ r` is finite: the partial sums lie in a box.
   - `coneEvent n ℓ r` is the disjoint union, over cone walks `w`, of the cylinders `{walkPrefix ξ (n−1) = w}`.
   - Hence `W.lawZ (coneEvent n ℓ r) = Σ_w ∏ ν{w_j} = c^{n−1} · massMn n ℓ r`, by Thm 2.5 (bijectivity) and 2.
   - Also `{ξ ∈ E | KReps (runSteps (walkPrefix ξ (n−1))) c}` is exactly the cylinder of the unique walk of `c`.
4. **`cor_2_6` provider.** All three conjuncts: the conditional law equals `lawMn {c}`, `0 < massMn`, and
   `massMn = P[E] / c^{n−1}`. Check the frozen `lawMn` and `massMn` definitions and `ProbabilityTheory.cond`.
5. **`lemma_2_18` provider.**
   - Decompose `eventR r = ⊔_{n,ℓ} (cone walk of E(n,ℓ,r) on the first n−1 steps) ∩ {step n = east}`, using the frozen
     `eventR` and `tauR` definitions; design §8 explains why the stopping rule matches the cone condition.
   - Apply 3 termwise. The `s(c) = n` power of `c` comes from the extra east step.
   - Prove `0 < P[E(r)] < 1`. The upper bound needs one event of positive probability outside `E(r)`, for example a
     first step that leaves the cone.
   - Prove the null statement for the complement.

## Testing and placement

Check the orientation and the product identity first: `tools/ref/kmsw.py check_cor26` is the oracle (read-only; run it if
it is fast). Put new modules in `BipolarBusemann/Internal/KMSW/Cor26*.lean` and `Internal/KMSW/Lemma218*.lean`. Edit only
the two provider stubs, replacing their bodies. Files are limited to 1500 lines and need module headers. Never import a
DRAFT_SORRY anchor or another provider; the sealed `thm_2_5` anchor module is allowed.

## Validation

- `lake build` per module and of both providers.
- Probe copies of both frozen anchors, with their bodies replaced by the provider applications, must elaborate.
- `#print axioms` for both providers.
- Grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

Only:
- new files `Internal/KMSW/{Cor26,Lemma218}*.lean`;
- the stubs `Internal/Anchors/{cor_2_6,lemma_2_18}.lean`;
- `.lake/probes/k8/`.

Another worker writes `Internal/LocalLimit/Window*.lean` and `Infrastructure/Probability/{BlockHoeffding,Scheffe}*`.

## Stop condition and report

Stop when 1–5 are proved, or after 4 hours. If you stop early, land `cor_2_6` first. Report files, signatures, approach,
commands and outputs, axioms, and the face-type orientation you found.
