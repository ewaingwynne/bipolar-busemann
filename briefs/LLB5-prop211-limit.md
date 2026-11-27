# Brief LL-B5 — assemble Prop 2.11, second statement: the provider of `prop_2_11_limit`

## Goal

Prove the frozen anchor `prop_2_11_limit` (`BipolarBusemann/Frozen/Anchors/prop_2_11_limit.lean`) in its registered
provider: module `BipolarBusemann.Internal.Anchors.prop_2_11_limit`, export `BipolarBusemann.Internal.prop_2_11_limit`, with
exactly the anchor's statement. Read `review/plans/local-limit-design.md` §2.1 and §2.5 (assembly), and packet LL-B5 in the
table.

## Ingredients (all committed; read their signatures)

- **LL-B4** `Internal/LocalLimit/Window*.lean`:
  - LOC-2 in tail, average, uniform, centred and TV forms;
  - the cone specialisation `loc2_cone_*`, whose hypotheses are exactly the admissibility bound in the anchor.
- **LL-B23** `Internal/LocalLimit/Ball*.lean`:
  - `GEv`, `BFun`, `BPat`;
  - `dc_finite` (DC iii, the finite cone map at an inner position) and `ballOfPlane_ball_eq` (DC ii);
  - `isBallAtSub_univ_iff`, `kRF`.
- **LL-B3b** `Internal/LocalLimit/Exhaust*.lean`:
  - `tendsto_lawZ_GEv`, `ae_ballOfPlane_ne_none`;
  - `exists_isPlaneLaw_of_compat` (conditional on `hcompat`);
  - `planeCyl_iff_cylF`.
- **Thm 2.5 / Cor 2.6 chain** `Internal/KMSW/{Thm25*,Cor26*}`:
  - `coneEquiv`, `lawZ_cyl_cone`, `cor26_main`, `lawZ_coneEvent_eq`;
  - `present_is_lam` (`Internal/Infinite/LamId.lean`: the present edges of a stage are the `λ_j`).
- **DLQG1** (allowed): `DirectedDistances.Probability.BSLocalCriterionSubspace` and `BSLocalCylinderMeasurable`, which
  contain `tendsto_iff_localCylinder` and `measurable_to_localClass_iff`.
- **Frozen**:
  - `Frozen/Local/*`: `LocalMap`, its topology, Borel structure, `ball`, `ballCls`, `ofRooted`, `rfRootedAt`,
    `RestrictRel`, `RFMapOn_ball`;
  - `Weights.IsPlaneLaw`, `Weights.lawMnRooted`.

## Deliverables (names indicative; rule 12)

1. **`hcompat` and the plane law.** Prove the compatibility of balls under restriction:
   `x.ball (r+1) = y.ball (r+1) → x.ball r = y.ball r`, i.e. `ball r` is a function of `ball (r+1)`, via the frozen
   `RestrictRel` / `RFMapOn` ball definitions. Then derive the unconditional
   `∃ μ : ProbabilityMeasure LocalMap, W.IsPlaneLaw μ` from `exists_isPlaneLaw_of_compat`. Also prove that it is unique:
   two measures satisfying `IsPlaneLaw` agree, because cylinders generate the σ-algebra and form a π-system.
2. **Finite law as a walk law.** For `n ≥ 1`, `ℓ, r ≥ 1` and `P[E(n,ℓ,r)] > 0`, the frozen `lawMnRooted n ℓ r` is a
   probability measure. For every ball class `c`,
   `lawMnRooted n ℓ r {x | x.ball r' = c} = (1/n) Σ_{j<n} P[ball of stage ζ 0 (n−1) at λ_j = c | E(n,ℓ,r)]`.
   This comes from Thm 2.5 and Cor 2.6: classes correspond to cone walks with weight ∝ probability, and the edges of the
   map are `λ_0..λ_{n−1}` (`present_is_lam`). The fibre average over labelled representatives in `lawMnRooted` cancels
   because `ofRooted` is iso-invariant.
3. **Cylinder convergence.** Fix `r'`, `c`, `ε`, and `K` with `P(GEv K r' ᶜ) < ε` (`tendsto_lawZ_GEv`). Then:
   - For inner positions `j ∈ [K, n−1−K]`, `dc_finite` reduces the finite cylinder probability to the window law.
   - `loc2_cone_uniform` / TV gives convergence to `ν^{2K}(G ∩ B⁻¹ c)`.
   - Under `μ`, `ballOfPlane_ball_eq` gives the same quantity up to `ε`.
   - The boundary positions contribute `O(K/n)`.

   Hence `lawMnRooted (n k) ℓ r {ball r' = c} → μ {ball r' = c}`, and by `tendsto_iff_localCylinder`,
   `Tendsto ν atTop (𝓝 μ)`.
4. **Provider proof.** Combine 1–3. The quantifier order is `∃ μ` first, then `∀ ℓ r n`, which is exactly the
   independence of the limit from `(ℓ, r, n_k)`.

## Testing and placement

- Test the index conventions with probes.
- Place new modules in `BipolarBusemann/Internal/LocalLimit/Limit*.lean`.
- The provider stub `Internal/Anchors/prop_2_11_limit.lean` is the ONLY existing file you may edit; replace its body.
- Keep files to 1500 lines or fewer, each with a module header.
- The sealed anchors `prop_2_11_exists`, `thm_2_5` and `cor_2_6` and their provider chains are allowed imports. Never
  import a DRAFT_SORRY anchor or another provider.

## Validation

- `lake build` per module and of the provider.
- A probe copy of the frozen anchor with body `Internal.prop_2_11_limit W` elaborates.
- `#print axioms` shows only standard axioms.
- Grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/LocalLimit/Limit*.lean`, `Internal/Anchors/prop_2_11_limit.lean` and `.lake/probes/llb5/`.
Another worker writes `Internal/CutGlue/*`.

## Stop condition and report

Stop when 1–4 are proved, or after 4 hours. Partial landings are useful in the order 1, 2, 3.

Report: files, signatures, approach, commands and their outputs, axioms.
