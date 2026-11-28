# AU-P41: audit of the sealed anchor `BipolarBusemann.prop_4_1` (Proposition 4.1)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Brief: `briefs/AU-P41-prop41.md`.

## Pin
- Anchor `thm.prop_4_1.v1`, path `BipolarBusemann/Frozen/Anchors/prop_4_1.lean`, export `BipolarBusemann.prop_4_1`, state SEALED,
  source `paper.txt:L2172-2176` (statement), approval M1-M2 (R4), AUTO-13, AUTO-14, AU-M1-anchors F-C.
- ABI (`leanprobe.py abi`): `6a4e9296...1faea623`, equal to the manifest `abi_sha256`.
- Seal commit `89670d1`; baseline `8d25a12`/`2ac4754` (`surface-v3`).

## DECLARATION_FIDELITY: PASS

Source (paper L2148-2176, Figure 6): `M̂_{n,∞}` (resp. `M̂'_{n,∞}`) is the submap of `M_{n,∞}` to the right (resp. left) of
`β_n^L ∪ β_n`, including the edges of `β_n`, rooted at `λ_n` (resp., by AUTO-13/S4-Q1, at the tail dart of `β_n(1)` with the edges
of `β_n` flagged missing; the paper keeps them present). Prop 4.1: `(M̂_{n,∞}, λ_n)` and `M̂'_{n,∞}` are independent, and
`(M̂_{n,∞}, λ_n)` has the law of the quadrant map `(M̂, λ̂_0)` (Def 3.1: infinite KMSW from `Ẑ ~ P̂_{(0,0)}`).

Elaboration checks (transient probe, deleted): `#synth MeasurableSpace (Option LocalMap)` gives
`instMeasurableSpaceOptionLocalMap`, and `MeasurableSpace LocalMap` is `instMeasurableSpaceLocalMap := borel LocalMap`
(`Frozen/Local/instMeasurableSpaceLocalMap.lean`); an `example` at the independently written exact type closes with
`BipolarBusemann.prop_4_1 W n`.

- **(a) Independence.** `IndepFun` over `W.lawZ` of `ξ ↦ hatMap (shiftSeq ξ n)` and `ξ ↦ hatMap' (shiftSeq ξ n)`, both
  `Option LocalMap`-valued. The σ-algebra on `Option LocalMap` is "`S` measurable iff `some ⁻¹' S` is Borel" (`none` isolated).
  That is the Borel σ-algebra of the local topology on the `some` part. It is not trivial, since `some ⁻¹'` of any Borel set is
  admissible. Both maps are proved `Measurable` (`measurable_hatMap`, `measurable_hatMap'`, used in `Indep41Main`). With conjuncts
  (b), (c) the `none` atom has measure 0, so independence is not carried by `none`. The `n`-dependence is by `shiftSeq`
  stationarity (`measurePreserving_shiftSeq`). Matches the paper's independence of `(M̂_{n,∞}, λ_n)` and `M̂'_{n,∞}` (the root of
  `M̂_{n,∞}` is built into `hatMap`, which is rooted at `lamId ζ 0`, i.e. `λ_n`). The `λ_n` rooting is part of the carrier
  `LocalMap`, as the paper's pair notation requires.
- **Roots and flags.** `hatMap ζ = ballOfSub ζ {e | IsActiveEdge ζ e ∧ e ∈ SideEdgesHalf ζ (betaEdgesHalf ζ) false} ∅ (lamId ζ 0)`:
  right side including `β_n`, no missing flags (the paper: `M̂_{n,∞}` has no missing edges), root `λ_n`. `hatMap' ζ` is
  `(leftOutHalf ζ (endId ζ 0 false)).bind fun e0 => ballOfSub ζ (SideEdgesHalf ζ (betaEdgesHalf ζ) true) (betaEdgesHalf ζ) e0`:
  left side, `β_n` edges flagged missing, rooted at the tail of `β_n(1)`. This is AUTO-13 exactly. A measurable bijective
  relabelling (AU-M1-defs) makes independence equivalent to the paper's form.
- **(b)/(c) a.s.-defined conjuncts.** `(hatMap' ..).isSome` a.s. and `∃ x, hatMap .. = some x` a.s. They are AUTO-14
  strengthenings. They block trivial independence/law equations for `none`-valued maps. They are not hypotheses; they are
  proved (`prop41_b`, `prop41_c`).
- **(d) Law.** For every `μ` with `IsQuadrantLaw W 0 μ`, every `r`, every `c : BallClass`: `lawZ{hatMap(shiftSeq ξ n) is some x with
  x.ball r = c} = μ{ballOfHalf ζ = some x with x.ball r = c}`. `IsQuadrantLaw W 0 μ` fixes `μ` on the cylinders of `ℕ → Step`,
  a π-system generating the product σ-algebra, i.e. it is the h-transform law `P̂_{(0,0)}`; `ballOfHalf` is Def 2.9/3.1's
  infinite KMSW map rooted at `λ_0` (for quadrant-law `ζ` it has no missing edges). Sufficiency of the cylinder events: the
  cylinders `{x.ball r = c}` generate the Borel σ-algebra of `LocalMap`
  (`LimitCompat.borel_eq_generateFrom_cylinders`, from DLQG1's `borel_localClassTopology_eq_generateFrom`), and since `ball r`
  is determined by `ball (r+1)` (`RestrictRel`), they form a π-system up to the empty set. So equality of these probabilities
  for all `r, c` gives equality of the two laws on `LocalMap` (two finite measures agreeing on a generating π-system with
  the same total mass). Total mass: summing over `c` for fixed `r`, the left side is `1` by (c), so the right side
  `μ{ballOfHalf is some} = 1` as well. So "same law" holds on the `some` part with no mass left on `none` for `μ`. The
  statement does not literally assert measurability of the pushforward; it is the faithful cylinder rendering.

## Five-bin table

| Binder | Expanded content | Bin | Citation |
|---|---|---|---|
| `W : Weights` | structure fields `η_pos`, `nonDiag`, `sum_left`, `sum_right`, `moment` (and derived `nu`, `U`, `lawZ`) | STANDING | Standing assumptions (1.3)-(1.5), AUTO-7 |
| `n : ℤ` | "for each `n ∈ ℤ`" | SOURCE | paper L2172 |
| `μ : Measure (ℕ → Step)` | the law `P̂_{(0,0)}` (universally quantified, conclusion side of an implication) | SOURCE | Def 3.1; Prop 4.1 "quadrant map `(M̂, λ̂_0)`" |
| `IsQuadrantLaw W 0 μ` (hypothesis, unfolded) | cylinder formula for the h-transform law (3.3)-(3.4) | SOURCE | Def 3.1 / eq. (3.3)-(3.4); `IsQuadrantLaw` audited in AU-W1 |
| `r : ℕ`, `c : BallClass` | ball radius and class (events of the local topology) | TYPING | `paper.txt:L927`, [BG25 Def 3.8] |

Counts: SOURCE 3, STANDING 1, TYPING 1, RULED 0 (AUTO-13/14 are carried in definitions and conjuncts, not binders), EXCESS 0.
No instance binders. No project Prop alias or bundle: `IsQuadrantLaw` is a literal predicate (a cylinder formula), not a
bundle of results.

## Inhabitation
- `IsQuadrantLaw W 0 μ` has the solution given by the sealed `exists_unique_quadrantLaw : ∀ W x, ∃! μ, IsProbabilityMeasure μ ∧
  IsQuadrantLaw W x μ` (checked by `#check` in the probe). So conjunct (d) is not vacuously true by an empty hypothesis.
- Conjunct (a) is non-trivial. By (b), (c) both maps are a.s. `some`. By (d) the law of `hatMap` is the law of `ballOfHalf` under
  the quadrant law `μ`. `μ` charges every finite step word `w` with nonnegative partial first coordinates with positive mass,
  `∏ ν(w_i) · U(..)/U(0)`, `U > 0`; the radius-1 ball of `ballOfHalf` varies with the first steps, so the root ball classes take at
  least two values with positive probability and the law is not Dirac. For `hatMap'`, its law is by the proved
  coupling/functional form (`geo_functional`) a measurable function of the past of the mirrored walk; the roots/ball classes
  vary with the walk. This non-Dirac argument is by hand from (d) and the quadrant law, not a Lean-proved statement.
  Also the σ-algebra on the codomain is not trivial: `some ⁻¹'` admits all Borel sets of `LocalMap`.
- Not checked in Lean: non-degeneracy of `hatMap'`; it follows by the same argument (the missing-flag structure and root
  neighbourhood depend on the walk). Not a finding.

## SEAL
- The only change from baseline `2ac4754`/`8d25a12` to `89670d1` in `Frozen/Anchors/prop_4_1.lean` is the proof body
  `by sorry` -> `by exact BipolarBusemann.Internal.prop_4_1 W n` (git diff checked). The manifest change is the state line.
  `git log -- Frozen/Anchors/prop_4_1.lean` shows exactly the freeze and the seal commits.
- Provider `Internal/Anchors/prop_4_1.lean` has the identical type, and is the conjunction
  `⟨Section4.prop41_indep, prop41_b, prop41_c, prop41_d⟩`, an assembly, not a re-statement under weaker hypotheses.
- `lake build`: `Build completed successfully (20561 jobs)` (only long-line style warnings in unrelated files).
- `python3 -I tools/quiver_scan.py`: `quiver scan: 222 carrier/instance occurrences; suspicious: 0`, `QUIVER SCAN OK`.

## AXIOMS
`python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.prop_4_1 BipolarBusemann.prop_4_1`:
`["propext", "Classical.choice", "Quot.sound"]`, `nonstandard: []`. No `sorryAx`, no project axiom.

Provider chain (read, not just printed): `prop41_indep` uses `indepFun_iic_ici` (independence of the past and future of an i.i.d.
sequence, from `iIndepFun` via `infinitePi`), `indep_of_geo` (functional form `G₁(Ψξ|≤0)`, `G₂(Ψξ|≥1)` plus the coupling
law `lawZ.map Ψ = dual.lawZ`), strong Markov at `τ₁` (`law_pair_tau1`), and shifting to `n` by `measurePreserving_shiftSeq`
(`indepFun_of_map_pair_eq`). The conditional helpers are discharged, with the final assembly lines read:
- `geo_functional` := `geo_functional_of_stage W stD stX stρ (ae_hreg W)`;
- `ae_hreg` := `ae_hreg_of_sound W (fun .. => ballCls_ksub_eq_stageN ..) (ae_stage_region_sound W)`, the S1 engine and the soundness half supplied;
- `bh_hatMap` := `bh_hatMap_of_link` with `hlink_ae W` supplied; `bh_hatMap'` (`HatPrimeFinal`) proved from `hatPrime_ae`, `bh_beta_ae`, `section412`, `ae_ul_long`;
- `ballOfHalf_exists_of_beadGood`, `hatMap'_exists_of_unbounded`, `betaV_one_of_rightOut` and the other `_of_` lemmas are used with their hypotheses
  derived (axioms clean and the final theorem has no extra binders, which would be impossible with an undischarged assumption).
Import closure: of 904 reachable project modules, the only frozen anchors are SEALED (`exists_unique_quadrantLaw`,
`lemma_2_13_boundaries/submap`, `lemma_2_19_leftmost/rightmost`, `prop_2_11_exists/limit/limit_properties`, `prop_4_1`); none is
DRAFT_SORRY (script over `frozen-anchor-manifest.json` states).

## STATUS: PROVED

## Findings (non-blocking)
1. The (d) conjunct is a cylinder-probability statement on `some` events; the equality of laws on `LocalMap` needs the
   π-system and total-mass argument above (sound via `borel_eq_generateFrom_cylinders` and (c)). Not a defect.
2. The non-Dirac argument in the Inhabitation section is by hand, not Lean-proved.
3. `hatMap'` differs from the paper's `M̂'` by the AUTO-13 flagging of `β_n` (measurable bijective relabelling) and root; recorded.
4. Process: `Prop18Y*` and `prop_1_8_exists_*` files were ignored as instructed. Transient probe `.lake/probes/AU-P41/` deleted.
