# AU-LR: audit of sealed `BipolarBusemann.lemma_2_14` (thm.lemma_2_14.v1)

Auditor: fresh Sonnet. Read-only apart from this report; probe dir `.lake/probes/AU-LR/` deleted.

## Pin
- Manifest `thm.lemma_2_14.v1`: state SEALED, path `Frozen/Anchors/lemma_2_14.lean`, export `BipolarBusemann.lemma_2_14`, provider `Internal.Anchors.lemma_2_14` / `Internal.lemma_2_14`.
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.lemma_2_14 BipolarBusemann.lemma_2_14` -> abi_sha256 1754d3d4...fa6, equals manifest. OK.

## Source reconstruction (paper.txt L1045-1100)
- (2.12): omega*_{a,b} = omega_{b,a}. `Weights.dual` : `ω a b := W.ω b a`, eta kept; fields (1.3)-(1.5) re-proved by `Equiv.prodComm` (no assumption). Matches. Also (2.13) is consistent: `nuMass` face x y = c*omega_{y+1,x+1}, so dual mass at face x y = c*omega_{x+1,y+1} = nu(face y x), i.e. nu*(-x,y)=nu(-y,x); c unchanged (`c_dual`, proved).
- Lemma 2.14: phi orientation-reversing homeo of C; phi(M_{-inf,inf}, lambda_0) is an infinite Omega*-weighted map rooted at phi(lambda_0). Per S2-P7 the claim is distributional ("has the law of"), proved in the paper by finite reflection + Prop 2.11 uniqueness; AUTO-4 says every phi induces the same mirror.
- `LocalMap.mirror`: ball-by-ball `BallClass.mirror`, which is `RFMapOn.mirror = { A with rot := A.rot⁻¹ }`: rotation inverted, edge involution, flags (missing), tails and root kept. This is exactly the action of an orientation-reversing homeomorphism on rotation systems with edge orientations and the root edge fixed (edge orientation is preserved by phi, left/right exchanged). Compatibility of the mirrored balls is proved (no assumption). Faithful.
- IsPlaneLaw: cylinders mu{ball r = c} = lawZ{xi | plane map exists with ball r = c}; lawZ = infinitePi of nu; for W.dual this uses W.dual.nu, which is nuDual W.nu as checked above. Cylinders generate the Borel sigma-algebra (`borel_eq_generateFrom_cylinders`), and the pi-system argument gives uniqueness (`isPlaneLaw_unique`) so quantifying over all mu, mu' adds/drops nothing: IsPlaneLaw determines the measure uniquely on LocalMap (total mass equality `planeLaw_univ_eq` is proved, not assumed; the statement does not hide a probability hypothesis). Law-level equality `mu.map mirror = mu'` is the S2-P7 reading. Root: lambda_0 is the image root, mirror keeps root. OK.

## Five-bin table
| Binder | Type | Bin | Cite |
|---|---|---|---|
| W | Weights | STANDING (fields = (1.3)-(1.5), AUTO-7) | paper L185-229 |
| mu | Measure LocalMap | TYPING (the law of M_{-inf,inf}) | AUTO-9 |
| mu' | Measure LocalMap | TYPING (law of the Omega* map) | AUTO-9 |
| hmu : W.IsPlaneLaw mu | | SOURCE (mu is the law of the Omega-weighted map; defining property) | AUTO-9, Def 2.9 |
| hmu' : W.dual.IsPlaneLaw mu' | | SOURCE (mu' is the law of the Omega*-weighted map) | (2.12), AUTO-9 |

Counts: SOURCE 2, STANDING 1, TYPING 2, RULED 0 (AUTO-4/AUTO-9 are carrier conventions, bound above), EXCESS 0. No hidden bundle: IsPlaneLaw is a literal cylinder identity, Weights a structure with the three standing fields.

## Inhabitation
`Reflect.exists_planeLaws_mirror` (sealed `prop_2_11_limit` for W and W.dual, plus the sealed first-statement pair `prop_2_11_exists_pair`) produces probability measures mu0, mu1 with W.IsPlaneLaw mu0 and W.dual.IsPlaneLaw mu1, so the hypotheses are satisfiable for every W; Weights is inhabited (AUTO-7 non-vacuity lemma, triangulation weights). Not vacuous.

## Seal
- `git diff 8d25a12 77af79d -- BipolarBusemann/Frozen`: nine anchor files, one line each, `by sorry` -> `by exact BipolarBusemann.Internal.lemma_2_14 W μ μ' hμ hμ'` (for this file); the manifest changes are only state DRAFT_SORRY -> SEALED. Statement bytes unchanged (abi hash matches).
- Transient probe (`lake env lean`): `example : ∀ W μ μ', W.IsPlaneLaw μ → W.dual.IsPlaneLaw μ' → μ.map LocalMap.mirror = μ' := BipolarBusemann.lemma_2_14` compiled; no full build run.
- `python3 -I tools/leanprobe.py axioms ... BipolarBusemann.lemma_2_14` -> [propext, Classical.choice, Quot.sound], nonstandard [].

## Provider sanity
`Internal/LocalLimit/Reflect.lean` (126 lines) and `Internal/Mirror/{Class,Finite,Local,Rooted,Weighted}.lean`: grep for sorry/axiom/admit/native_decide empty. Frozen anchors imported by Mirror/Reflect: only `prop_2_11_exists` and `prop_2_11_limit`, both SEALED in the manifest; no DRAFT anchor or provider imported. `prop_2_11_limit` used legitimately (limit measures for W and W.dual, continuity of mirror gives mirror-image convergence of the finite laws; uniqueness of weak limits via cylinders). `Mirror.lawMnRooted_dual` is a proved theorem (`Mirror/Rooted`), `massMn_dual`/`massMLR_dual` proved. The same sequence n_k and cone bound are transferred via `lawZ_coneEvent_dual`/`coneEvent_lower_bound_dual` (Cor 2.6 step), as in the paper's proof, with (l,r) swapped to (r,l).

## Findings
None blocking. Note (FYI): the formal statement is the law-level S2-P7 repair, not the literal "gives a map" wording; this is the author-ruled reading.

DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 2, STANDING 1, TYPING 2, RULED 0, EXCESS 0
INHABITATION: PASS
SEAL: PASS (proof-body-only diff, ABI hash matches)
AXIOMS: propext, Classical.choice, Quot.sound
STATUS: PROVED
