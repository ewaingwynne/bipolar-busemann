# Status ledger

Phase: COMPLETE (2026-12-04): all 35 theorem anchors sealed and audited PROVED; tag verified-full-build. M0 closed 2026-11-26; M1+M2 closed 2026-11-26 (surface frozen, R4).

DRAFT_ANCHORS: 0
SEALED_THEOREMS: 35 (exists_unique_quadrantLaw, b0f4ef4, AU-W1 PROVED; prop_2_11_exists, 6d78a27, AU-LA PROVED; thm_2_5, 737854f, AU-K PROVED; cor_2_6 + lemma_2_18, a88016a, AU-K8 PROVED; prop_3_3, 17c8dea, AU-Q PROVED; prop_2_11_limit, 6bc8a8b, AU-LB PROVED; prop_2_11_limit_properties, 68a5fa9, AU-LC PROVED; lemma_2_14, 77af79d, AU-LR PROVED; lemma_2_19_leftmost + rightmost, 1412040, AU-CG PROVED; lemma_3_14, d88b3d2, AU-B PROVED; lemma_2_13_boundaries, 4074145, AU-IN PROVED; lemma_2_13_submap, d2b39b5, AU-IN2 PROVED; lemma_2_15_right, 7bdc875, AU-IN7 PROVED; lemma_3_6, 8f41ab4, AU-G4 PROVED; lemma_3_11, 2b20155, AU-IP PROVED; prop_3_7, ff2cc12, AU-G6 PROVED; lemma_2_15_left, 556a063, AU-IN8 PROVED; thm_1_6, 196a8ad, AU-T16 PROVED; thm_1_7_iii + thm_1_7_iv, 1acb7ac, AU-T17 PROVED; prop_4_1, 89670d1, AU-P41 PROVED; prop_1_8_exists_y, 07f0618; prop_1_8_iii + prop_1_8_iv, 6b34b4e; AU-P18a PROVED (all three); prop_1_8_exists_z + prop_1_8_law_z, d295207, AU-P18b PROVED; lemma_4_7, edc3cad; thm_1_7_i + thm_1_7_ii, 49fa98f; prop_1_8_i + prop_1_8_ii, a74c00d; AU-L47 PROVED (all five); prop_1_8_v + lemma_4_12, 62d6ce5, AU-LAST PROVED)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0

## Done
- 2026-11-26: source pinned (PDF, transcript; secondary BG25 v2, KMSW19 v2, GHS20); private repo
  created; PLAN.md; M0 API surveys `review/M0-survey-maps.md`, `review/M0-survey-walks.md` (Sonnet,
  read-only).
- 2026-11-26: author accepted Q1–Q3 defaults (ERRATA R0–R3).
- 2026-11-26 **M0 closed**: Lake module project (v4.36.0-rc2, Mathlib 9d581dff), `.lake/packages`
  hard-linked from ~/directed-distance-ust; DLQG1 Lake git dep @5c4602b; allowed DLQG1 import set
  `Infrastructure/DLQG1Imports.lean` builds (6643 jobs, 6 s, `.lake/build` 5.5 MB); vendored
  `Infrastructure/Walk/{IIDShift,StrongMarkov}` (PROVENANCE.md); tools copied from directed-distance-ust
  and renamed; CLAUDE.md + `briefs/_hard_rules.md`.

## M1 (running)
- 2026-11-26: S1 source audit §§1–2.1 + KMSW19 §2 DONE (`review/source-audit/S1.md`): T1 P12 Q5 F0; reference model
  `tools/ref/kmsw.py` selftest passes (Baxter counts n ≤ 8, Lemmas 2.7/2.8, Cor 2.6, mirror, reversal = time reversal).
- 2026-11-26: spike B DONE (`review/plans/fluctuation-design.md`, `tools/ref/walksim.py`): Lemma 3.12 by a DIRECT route
  (exact h-transform identities, elementary persistence bound P[T>n] ≤ C/√n, L̂ submartingale / R̂ supermartingale,
  Doob, truncated 4th-moment + Paley–Zygmund) — no Lemma 3.11, no LLT, no Donsker. Exact ladder law h(j)=P[a≤−j]/ν₁,
  c_U = 2ν₁/σ_L². Prop 4.1 law statement by a combinatorial identity (no [Ber93]). Lemma 3.11 route (b) for M10.
  28 packets ≈ 17k lines (critical path ≈ 10k). Orchestrator checked Parts I–IV by hand (F1, F4, F5, K3, Steps 1–4,
  B-comb/B-law): correct. Independent refute-first check of Parts I–IV folded into S3; Part V audited before M10.
- 2026-11-26: spike A DONE (`review/plans/carriers.md`): Step inductive; DLQG1 `DirectedMapWithMissing (Fin N)` +
  own iso/face types/classes `Mnlr`, `MLR`; list-based `KState` (matches kmsw.py); walk-built infinite maps with persistent
  ids (HalfPlane quiver, whole-plane `Quot Glue`, Option-valued eventual limits); Jordan-free `LeftFaces`/`RightFaces`;
  `LocalMap` = compatible ball-class sequences with DLQG1 `localClassTopology`; Busemann predicate deterministic.
  Open Q1–Q8 (§11): Q1, Q3, Q4, Q5, Q7, Q8 AUTO candidates after a fresh carrier audit; Q2 FYI in the M2 packet; Q6 → spike C.
  Note for spike C/Prop 4.1: Lemma 2.14 as a law identity on LocalMap must be transported to submaps (M_0^L, M_0^R).
- 2026-11-26: S2 DONE (`review/source-audit/S2.md`): T4 P13 Q3 F0; E-cand-2, E-cand-3 confirmed; Lemma 2.19 checked on all
  13,373 maps ≤ 8 edges; premise of Def 2.17/Lemma 2.19 = positive total weight (S2-P10); Appendix A elementary re-routes
  (S2-P13). New `tools/ref/geodesic.py`.
- 2026-11-26: S3 DONE (`review/source-audit/S3.md`): T2 P11 Q4 F0; every BG25 §4 step holds for general faces; extras
  needed beyond the change list: S3-P9 (Lemma 3.10 general s in Lemma 4.9), S3-P7 (|ρ|<1 in Lemma 3.11), S3-P3/P4 (R̂
  domination coupling, L̂ → ∞). Spike-B Parts I–IV: 15 ACCEPT, 4 ACCEPT-WITH-FIX, 0 REJECT. Lemma 3.11 consumed only by
  the literal Lemma 3.12 route → off the critical path (M10). New `tools/ref/quadrant.py`.
- 2026-11-26: S4 DONE (`review/source-audit/S4.md`): T3 P10 Q4 F0; E-cand-1, E-cand-4 confirmed; BG25 Lemma 5.12 not
  verbatim (paper's (4.7) changes necessary); reflection transport needs IS-1..IS-5 (graph nodes); B-law replaces [Ber93].
  **Source audit complete (S1–S4): 0 false statements; T10 P46 Q16.**
- 2026-11-26: carrier audit AU-carriers DONE (`review/audits/AU-carriers.md`): D1, D9, Q1, Q3, Q4, Q7 ACCEPT; D8 REJECT
  (B1: LocalMap `none` propagation forces junk); blockers B2 (xWest via Nat.nth junk), B3 (leftmost-outgoing rule fails at
  boundary vertices, whole-plane double limit undesigned), B4 (faceType wrong with missing edges), B5 (M^L class existence,
  universal class type), B6 (KState defaults need invariant). Module-system probes elaborate; KState reproduces kmsw.py on
  the Fig. 3 walk (V−E+F = 2). → carriers.md Rev 2 DONE (B1 LocalMap via RestrictRel + Option extraction rooted at the tail dart; B2 xWest via
  Nat.count; B3 corrected leftmost rule incl. outer corner, checked vs Python on Fig. 3 + random walks, whole-plane double
  limit evLimBot; B4 KState.faceTypes for stage maps, faceType only on Mnlr; B5 MAll, MapWM, leftPart? by ∃!-choice;
  B6 KState.wf decidable invariant). New Q9 (Thm 1.6 asserts all x_k exist: faithful), Q10 (prefer laws on Option LocalMap
  over lawOfPartial), Q11.
- 2026-11-26: AU-carriers-2 DONE (`review/audits/AU-carriers-2.md`): B2, B4 ACCEPT; B1, B3, B5, B6 ACCEPT-WITH-FIX (F1–F9:
  ball lemma + total ofRooted, localOfRel_unique, guard leftOutHalf a ≤ j, rightPart?, wf_step, no lawOfPartial in
  anchors → cylinder-characterized laws). Carriers accepted modulo F1–F9. AUTO-1..AUTO-12 recorded (ERRATA).
- 2026-11-26: F0a DONE: candidate `.lake/probes/surface/Carriers.lean` (untracked; snapshot `Carriers.part1.lean` sha256
  52daabbe…5e5d), 97 declarations (steps, weights, ν, walk laws, finite maps + DIso + classes Mnlr/MLR/MAll/MapWM, weights
  and laws lawMn/lawMLR, KMSW KState machine + KIso/KReps, cone walks/events, τ_r/E(r), finite paths/geodesics/sides,
  leftPart?/rightPart?, IsBead); no sorry; axioms standard; oracle = kmsw.py on all 1,111,111 walks ≤ 6 steps (0 mismatches).
  Open for the statement audit: side/geodesic layer type-checked only; wf_step unproved.
- 2026-11-26: F0b DONE: `Carriers.lean` 1912 lines, 243 declarations (+146: stages, HalfPlane/Vtx quivers, evLim/evLimBot,
  x_k via Nat.count, leftmost/rightmost out/in rules, β paths, y_k, z_k, plane/half-plane sides, RFMap/BallClass/RestrictRel/
  LocalMap + mirror + ofRooted (total), extraction ballOfHalf/ballOfPlane, quadrant cut vertices + first bead, ladder T/H, U,
  IsQuadrantLaw (3.4), A_n/B_n, τ_k, q-most geodesics, θ, slices G/H, M̊, M̂, M̂′, Busemann predicate). Part 1 byte-identical.
  Window checks: lr rules, x_k, τ_k (Lemma 4.3), cut vertices (Lemma 3.8), first bead, (3.4) sums to 1 (triangulations).
  For the audit: lawMnRootedBall sums over labelled reps (prefer class-level); evLim-level forms untested; snapshot
  `Carriers.part12.lean`.
- 2026-11-26: F0c DONE: candidate `.lake/probes/surface/Surface.lean` (2450 lines; sha256 c9205672…f625 after deleting the
  unused `lawMnRootedBall`) = 242 definitions + Part-3 support definitions + 35 theorem anchors (thm_1_6, thm_1_7_i..iv,
  prop_1_8 ×8, thm_2_5, cor_2_6, prop_2_11 ×3, lemma_2_13 ×2, lemma_2_14, lemma_2_15 ×2, lemma_2_18, lemma_2_19 ×2,
  exists_unique_quadrantLaw, prop_3_3, lemma_3_6, prop_3_7, lemma_3_11, lemma_3_14, prop_4_1, lemma_4_7, lemma_4_12);
  elaborates with exactly 35 sorry warnings and nothing else. Writer's binder table `.lake/probes/surface/ANCHORS.md`
  (RC-1..RC-20, open questions 1–5).
- 2026-11-26: anchor audit AU-M1-anchors DONE (`review/audits/AU-M1-anchors.md`): 25 ACCEPT, 10 ACCEPT-WITH-FIX (a.s.
  isSome conjuncts for lemma_2_19 ×2, prop_3_7, prop_4_1, lemma_4_7, lemma_4_12; lemma_2_13_boundaries: UR edges get times +
  positional identification of ∂^L with β_n^L as explicit conjuncts), 0 REJECT; open questions 1–5 answered. Orchestrator
  adds a measurable-version existence clause to thm_1_6 / prop_1_8_exists_y/z (BGW26a precedent) so Thm 1.7/Prop 1.8 are
  not vacuous. Fix pass F0d after AU-M1-defs. 
- 2026-11-26: pre-approval definitions audit AU-M1-defs (brief `briefs/AU-M1-defs.md`) — running.
- 2026-11-26: spike A′ DONE (`review/plans/thm25-design.md`, `tools/ref/kmsw_inverse.py` selftest passes): surjectivity by
  strong induction over one-sided marked maps Q1 with a 3-case local `peel`; planarity via Euler lower bound + DLQG1
  `eulerChar_le_two_of_isConnected`; face-shape lemma FS; packets K0–K8 ≈ 9k lines. Oracle: inverse∘forward = id on all
  cone walks n ≤ 8, inverse of the brute-force enumeration n ≤ 5, intrinsic Q-class counts N ≤ 7, negative controls.
  DLQG1 `PlanarMap.CombinatorialMapEulerBound` (3 modules, 1483 lines) added to the allowed import set.
- 2026-11-26: spike C DONE (`review/plans/local-limit-design.md`, `tools/ref/locallimit.py` selftest passes): transport route
  (ii) — local walk recovery Φ : LocalMap ⇀ (ℤ → Step) (root step and neighbours read off a finite ball; rules R1–R3 tested
  on 6,960 edges), coupling Ψ := Φ ∘ mirror ∘ M_Ω, law-preserving by Lemma 2.14; Lemma A.1 phase 3 by truncation +
  pigeonhole + Hoeffding + exact-sumset connector lemma (no LLT, no Rosenthal); comparison event G_K (root ball off the outer
  cycle of the window map); 22 packets ≈ 36k lines (A 4.7k, B 7.2k, C 2.1k, T 18.3k, D 3.4k). "No sink and no source" is part
  of Prop 2.11's printed conclusion → frozen with it. Top risk: LL-T5 planar geometry of infinite maps (paper L2780–2810).
- 2026-11-26: off-frontier infrastructure FL1 (generic fluctuation theory part 1: Wald, reversal, persistence bound,
  recurrence; brief `briefs/FL1-fluct-part1.md`; reason: consumed by Lemmas 3.9–3.12, Prop 3.3, Lemma 3.14, Prop 4.1-law;
  independent of frozen declarations) DONE: `Infrastructure/Walk/Fluct/{Basic,Example,Wald,Reversal,Persistence,Recurrence}`
  (1511 lines): `SkipFreeStepLaw` + non-vacuity, Wald I/II at bounded coordinate stopping times, reversal + first-max
  decomposition, `persistProb_le` (P[T>n] ≤ σ/(√2 ν₁² √(n+1))), `ae_negTime_ne_top`, recurrence `measure_exists_walkSum_ge_one`
  (CLT + DLQG1 Hewitt–Savage). Orchestrator verified build, grep, axioms (standard).
- 2026-11-26: off-frontier infrastructure FL2 DONE: `Fluct/{Ladder,LadderLaw,RenewalCore,Renewal,Harmonic}` (2047 lines):
  ladder process i.i.d. (`iIndepFun_ladderStep`), Green function 1/ν₁, `ladderLaw_eq` P[H₁=j] = p(Iic(−j))/ν₁, E H₁ = σ²/(2ν₁),
  `renewalU` = Σ_k P[H_k ≤ x] with (a)–(e) incl. `tendsto_renewalU_div_atTop` (Lemma 3.9) and harmonicity
  `sum_stepLaw_mul_renewalU`. Verified (build, grep, axioms).
- 2026-11-26: off-frontier infrastructure HT1 DONE: `Walk/CondWalk/{Kernel,Trajectory,Unique,Density,Lemma310,Regeneration,
  Facts,Drift,Example}` (1647 lines), generic in a countable step type: `Phat` via `Kernel.trajMeasure`, prefix densities
  (3.4) `Phat_cyl`, `existsUnique_wordDens`, Lemma 3.10 `Phat_forever_ge`, regeneration `Phat_inter_Fnn` (S3-P9), K1, K2,
  K3 signs + drift bounds, K3′ domination `qHat_rstep_ge_le`, K5 occupation identities. Deferred: K4 (variance lower bound),
  submartingale beyond cylinders. Verified (build, grep, axioms).
- 2026-11-26: TB4 DONE: `Infrastructure/Probability/MartingaleLowerBound{,Example}` (1085 lines): `martingale_lower_deviation`
  (bounded conditional variance + (2+η)-moments + linear QV ⇒ P(Σξ ≤ −c√n) ≥ p), variant with unconditional moments;
  non-vacuity with i.i.d. signs. Verified.
- 2026-11-26: definitions audit AU-M1-defs DONE (`review/audits/AU-M1-defs.md`): 265 definitions, 259 ACCEPT, 6 ACCEPT-WITH-FIX
  (faceType/faceCount/weightRep restricted to maps without missing edges; ulTimes/urTimes signatures; hatMap′ convention →
  AUTO-13), 0 REJECT; before-sealing invariants I1–I13 (I8: partial extractors a.s. some). Fix pass F0d DONE (candidate sha256
  ca0e162d…8a8f, 2480 lines, 265 definitions + 35 anchors, exactly 35 sorry warnings; oracle depth 4 and infinite-layer
  checks re-run, 0 mismatches). Statement packet `review/approvals/M1-M2.md` approved (R4).
- 2026-11-26: TB DONE: `Walk/CondWalk/Lemma312/*` (11 modules, 2048 lines): generic Lemma 3.12
  `tsum_Phat_zero_A_inter_B` (Σ P̂₀(A_n ∩ B_n) = ⊤) and Prop 3.3 walk side `ae_infinite_cutTimes` (a.s. infinitely many
  n ≥ 1 with A_n ∩ B_n), via coordinate-filtration Markov property, L̂ submartingale + Doob, K4, TB4, regeneration +
  `ae_infinite_of_geometric_count`; non-vacuity for the triangulation law. Verified.
- 2026-11-26: **author approved the statement surface (R4)**. **M2 freeze DONE**: 300 one-declaration files in
  `BipolarBusemann/Frozen/{Walk,Maps,KMSW,Geodesic,Infinite,Local,Quadrant,Diffusive,Busemann,Anchors}` + 35 empty provider
  stubs `Internal/Anchors/`; manifest 300 entries (265 definitions SEALED-by-definition, 35 theorems DRAFT_SORRY); orchestrator
  byte check 300/300 identical to the approved probe; tools adapted (freeze_from_probe per-declaration opens + textual deps +
  --overwrite; check_frozen_anchors accepts `?`/`!` in names; manifest_add REVISION; tools/packet/make_manifest_spec.py);
  `tools/check.sh` ALL CHECKS PASSED (ABI OK 300). Tag `surface-v1`.
- 2026-11-26: M3 started: spec `graph/EXTRACTION_SPEC.md` (FROZEN), inventory 392 items, anchor table 91 graph anchors
  (35 roots + 56 definition anchors), 5 slices A–E.
- 2026-11-26: K0 DONE: `Internal/KMSW/*` (12 modules, 1911 lines): `wf_not_inductive` (wf alone is not step-invariant) → stronger
  `KState.Inv` preserved by every step, `wf_runSteps`, `wf_stage` (I1 for reachable states), no-default lemmas; Lemma 2.7(1)
  `lemma_2_7_lengths` (list and stage form), (2) `lemma_2_7_mono`, (4) `lemma_2_7_sources/sinks`; Lemma 2.8 `lemma_2_8` (per run).
  Verified (build, grep, no anchor imports, axioms).
- 2026-11-26: K1K3 DONE: `Internal/KMSW/{Cycles,Walk,GeoEast,GeoFace,GeoAcyc,GeoConn,GeoConnFace,KMap,KMapPlanar,KMapStep}`
  (1929 lines): `KState.Good` on all runs, `kmap`/`kiso`, `exists_kiso_runSteps`, `kmap_isPlanar` (χ = 2), `kmap_isAcyclic`,
  `kmap_isOuter_iff`, `kmap_missing_iff` (missing = UR ∪ LL), `kmap_numInnerFaces`, local step data lemmas (I11 done).
  Not done: `kmap (s.step t) ≅ glue (kmap s) t` (K4 object). Verified.
- 2026-11-26: M3 slices A–D extracted (`graph/packets/slice-{A,B,C,D}.md`: 79 + 147 + 153 + 81 nodes); slice E running.
- 2026-11-26: K2 DONE (67a7b80): `Internal/Maps/{CycleChanges,FaceShape,FaceShapeRep,FaceShapeCor}` (1147 lines): FS (i)–(iii)
  generic over the dart type (`FSHyp`, `face_shape`, `vertex_shape`, `pole_no_switch`, `outer_shape(_gen)`, `face_type_shape`),
  `rep_outer_shape`/`rep_faceType` (start of the surjectivity induction), corollaries (1)–(3) for `FSHyp` maps. Not stated for
  `kmap s h` (needs the Q layer, K4a). AUTO-15 (BipolarBoundaryData import). Verified (build, grep, axioms).
- 2026-11-26: M3 merged (87bfad3): DEPGRAPH.md 551 nodes / 1761 edges, DEPGRAPH_COVERAGE.md 595 items; structural gates pass
  (`--check --require-complete-coverage --require-initial-lean-status --require-all-reachable`); AUTO-16. Slice reviews A–E next
  (A running).
- 2026-11-26: K4a launched (`briefs/K4a-qmap-layer.md`): QMap (completed map + marking), QIso, IsQ = oracle Q, kmapQ, I9.
- 2026-11-26: M3 slice A REVIEWED (5687890; 22 fixes; metadata erratum M-1 held for the author). Slice B review running.
- 2026-11-26: K4a DONE (c0c3336): `Internal/KMSW/Q*` (11 modules, 1683 lines): `QMap` (completed map + miss + 4 lists),
  `QIso`, `IsQ` (= oracle `q_markings`; UL/LR may share edges, as in the oracle), `kmapQ`, `isQ_kmapQ_runSteps` (I9),
  `isQ_kmapQ_init`, `isFinal_kmapQ_cone`, `fsHyp_of_isQ`, `acycAll` (completed map acyclic). Verified (build, gate, grep).
  K4b launched (`briefs/K4b-glue.md`: QIso transport, glue (1a/1b/2a), kmapQ_step, glue_isQ, isBipolar_of_isFinal).
- 2026-11-26: M3 slice B REVIEWED (cfc4e0d; 40 fixes; AUTO-17 Lemma A.1 re-route placement; M-2). Slice C review running;
  records deferred to the global review in `graph/GLOBAL_REVIEW_NOTES.md`.
- 2026-11-26: M3 slice C REVIEWED (1b42257; 46 fixes; Lemma 3.12 direct route gains the persistence-bound step). Slice D running.
- 2026-11-26: M3 slice D REVIEWED (6a733a7; 30 fixes; new SOURCE_GAP `thm:1.6#common-sequence`: Def 1.5(1) common sequence not
  supplied by BG25 verbatim — a Lean obligation of Thm 1.6). Slice E running.
- 2026-11-26: M3 slice E REVIEWED (f53fa21; 21 fixes; B-comb route gains the ladder-law step). All five slices reviewed; global
  root-closure review running (11 deferred records, AUTO-17 changes).
- 2026-11-26: K4b DONE (b191229): `Internal/KMSW/Glue*` (15 modules, 2730 lines): `QIso.isQ` (target `IsStd`), `glue` (1a/1b/2a,
  one formPerm splice), `glue_congr`, `kmapQ_step`, `isQ_glue_of_stage`, `present_glue`, `isBipolar_of_isFinal` (+ leftLen/rightLen).
  Open: abstract `glue_isQ` (not needed), `admissible_of_cone_prefix` (K6). Verified. K5a launched (`briefs/K5a-peel.md`: peel,
  peel_iso, peel_glue, peel_kmapQ_step); K5b (peel_isQ, glue_peel) after it.
- 2026-11-26: K5a DONE (2eb8dab): `Internal/KMSW/Peel*` (7 modules, 1306 lines): total `peel`, `peel_iso`, `peel_glue_of_isQ`,
  `peel_kmapQ_step` (oracle agreement on 15002 cone-prefix states). Verified. K5b launched (`briefs/K5b-peel-isq.md`).
- 2026-11-26: **M3 DONE — DEPGRAPH published (tag depgraph-v1).** 557 nodes, 1851 edges, 35 roots (all 557 in the root
  closure), 91 frozen anchors, 24 external + 1 assumption leaves, 16 alternative routes, 103 SOURCE_GAP nodes, 597 coverage
  items (167 excluded). Reviews: 5 slice reviews, global root-closure review (33/35 roots PASS before fixes), two
  verifiers (AUTO-17–AUTO-19). Final gate `--require-reviewed --require-complete-coverage --require-initial-lean-status
  --require-all-reachable --check` passes. Author items held in `review/approvals/next-packet-pending.md`.
- 2026-11-26: W1 launched (`briefs/W1-walk-instantiation.md`: generic walk theory for frozen Step/Weights; provider of
  `exists_unique_quadrantLaw`, the first anchor to seal). K5b running.
- 2026-11-27: W1 DONE (1fe06f3): `Internal/Walk/*` (5 modules): SkipFreeStepLaw/RStepData/moment for every `W`, `W.U = renewalU`,
  `isQuadrantLaw_Phat`, Lemma 3.10 `Phat_forever_ge_frozen`, Lemma 3.12 `tsum_Phat_quadA_inter_quadB`. **SEALED**
  `thm.exists_unique_quadrantLaw.v1` (b0f4ef4; check.sh ALL CHECKS PASSED, EXTERNALS OK). Audit AU-W1: STATUS PROVED (EXCESS 0).
  DRAFT_ANCHORS: 34.
- 2026-11-27: AU-W1 STATUS PROVED (3b98e46). LL-A1 launched (`briefs/LLA1-connector.md`: period, residue ρ, multi-generator Schur,
  exact-length connector Lemma C — front C, M7). K5b running.
- 2026-11-27: K5b PARTIAL (7e285d7): `Internal/KMSW/PeelQ*` (10 modules, 1528 lines): `plan_ok` (all cases), `peel_adm`,
  `KState.base_case`, missingize case complete (IsQ1, present - 1, glue_peel). Open: pendant/face `peel_isQ1` + `glue_peel`,
  `surj_Q1` → K5c launched (`briefs/K5c-peel-pendant-face.md`). If K5c's face case fails, it is the Fable candidate.
- 2026-11-27: LL-A1 DONE (bba904c): `Infrastructure/Arith/*` + `Internal/LocalLimit/Connector*` (7 modules, 1223 lines):
  `stepPeriod_pos`, `stepResidue : G →+ ZMod p`, multi-generator Schur, exact-length connector (Lemma C), M6 corollary
  `stepConnector_back`; non-vacuity `exampleWeights` (period 5). Verified. LL-A2 launched (`briefs/LLA2-explicit-paths.md`).
- 2026-11-27: LL-A2 DONE (d3adadb): `Internal/LocalLimit/Paths*` + `Infrastructure/Walk/FixedPath` (5 modules, 1222 lines):
  constants (A.6), (A.4) `list4_prob` (≥ q₀ⁿ), closed loop `stepPeriod_dvd_d`, phases 1,2,4,5 of (A.5) with z (A.8),
  `phases_gap_prob`, `ball_zpt_subset`. Verified. LL-A3 launched (`briefs/LLA3-middle-phase.md`, M1–M6).
- 2026-11-27: LL-A3 DONE (0730796): `Internal/LocalLimit/Middle*` + `Infrastructure/Probability/{Truncation,HoeffdingMax,Pigeonhole}`
  (9 modules, 1821 lines): M1–M6, `middle_phase_exp` (≥ e^{−C''√n}/(40K₁²n)). LL-A4 launched (`briefs/LLA4-assembly-prop211.md`:
  (A.5) assembly + provider of `prop_2_11_exists`, a walk-only anchor).
- 2026-11-27: K5c DONE (968fd43): `Internal/KMSW/PeelR*` (23 modules, 3405 lines): pendant + face peeling, `peel_result`,
  **`surj_Q1`** (every Q1 marked map comes from an admissible run). Full gate passes. K67 launched (`briefs/K67-thm25-assembly.md`:
  markRep, KIso↔QIso, injectivity, backward existence, provider of `thm_2_5`).
- 2026-11-27: LL-A4 DONE (ca2a6cd): `Internal/LocalLimit/Assembly*`: Lemma A.1 (A.5) for all k (`lemmaA1_A5`), lawZ→lawN
  transfer. **SEALED** `thm.prop_2_11_exists.v1` (6d78a27; check.sh ALL CHECKS PASSED, EXTERNALS OK 2). Audit AU-LA: STATUS PROVED (EXCESS 0).
- 2026-11-27: LL-B4 launched (`briefs/LLB4-window-concentration.md`: LOC-2 window concentration under the cone conditioning, TV).
  K67 running.
- 2026-11-27: K67 DONE (dbf44c7): `Internal/KMSW/Thm25*` (5 modules): markRep + qiso_of_final (G2), KIso↔QIso, injectivity by
  peeling, backward existence via surj_Q1. **SEALED** `thm.thm_2_5.v1` (737854f; check.sh ALL CHECKS PASSED, EXTERNALS OK 3).
  **Thm 2.5 PROVED** (chain K0–K67, ≈ 17k lines). Audit AU-K: STATUS PROVED (EXCESS 0).
- 2026-11-27: K8 launched (`briefs/K8-cor26-lemma218.md`: face census I10, product formula, providers of `cor_2_6` and `lemma_2_18`).
- 2026-11-27: LL-B4 DONE (b017b59): `Internal/LocalLimit/Window*` + `Infrastructure/Probability/{BlockHoeffding,Scheffe}` (4 modules,
  1084 lines): LOC-2 (tail/avg/uniform/centred) + TV, cone form with the sealed `prop_2_11_exists` as input. LL-B1 launched
  (`briefs/LLB1-stage-embedding.md`: glue_mono, stage embedding, M1, M2 — Fable candidate if Sonnet fails).
- 2026-11-27: K8 DONE (1fc7c6d): `Internal/KMSW/{Cor26,Lemma218}*` (10 modules): face census, product formula, cylinder
  decomposition, τ_r decomposition + recurrence of −R. **SEALED** `cor_2_6`, `lemma_2_18` (a88016a; check.sh ALL CHECKS PASSED,
  EXTERNALS OK 5). Audit AU-K8: both STATUS PROVED (EXCESS 0).
- 2026-11-27: LL-C12 launched (`briefs/LLC12-mirror.md`: mirror of bipolar maps/classes, weights, cone probabilities,
  `LocalMap.mirror` homeomorphism — inputs of Lemma 2.14). LL-B1 running.
- 2026-11-27: LL-C12 DONE (79ac0f3): `Internal/Mirror/*` (5 modules, 749 lines): mirrorClassEquiv, weights/massMn/lawMn/lawMLR
  duals, `lawZ_coneEvent_dual`, `prop_2_11_exists_pair`, `LocalMap.mirrorHomeo`, `lawMnRooted_dual`. Full gate passes.
  P33 launched (`briefs/P33-lemma38-prop33.md`: Lemma 3.8 + provider of `prop_3_3`).
  Lesson: `check.sh`'s `lake build` globs untracked in-progress worker files; a transient build failure there is not a
  regression (rerun, or check the failing module's path).
- 2026-11-27: LL-B1 DONE (e921a47): `Internal/Infinite/*` (15 modules, 2083 lines): `glue_mono`, stage embedding `Emb.run`,
  local transport at interior vertices, (M1) `selTime_mono`, (M2) `selTime_embed`, `left/rightOutPlane_eq_of_interior`
  (Sonnet, no Fable needed; ~1.3M numeric comparisons, 0 violations). LL-B23 launched (`briefs/LLB23-ball-comparison.md`).
- 2026-11-27: P33 DONE (e8d3ce3): `Internal/Quadrant/*` (6 modules, 744 lines): `lemma_3_8_forward`, `ae_L_nonneg`,
  `ae_infinite_AB`. **SEALED** `thm.prop_3_3.v1` (17c8dea; check.sh ALL CHECKS PASSED, EXTERNALS OK 6). Audit AU-Q: STATUS PROVED (EXCESS 0); its informational F1 (no theorem "ids = rotation vertices") is in fact covered by K4a `Good.vt_eq_iff` (QBridge) for every good finite state.
  Open (for Lemma 3.14 / Prop 3.7): backward half and second statement of Lemma 3.8.
- 2026-11-27: Spike E launched (`briefs/SE-maps-side-design.md` → `review/plans/maps-side-design.md`: Lemmas 2.13, 2.15, 2.19).
  LL-B23 running.
- 2026-11-27: LL-B23 DONE 1–3 (c0f8e2c): `Internal/LocalLimit/Ball*` (5 modules, 1030 lines): window event, ball from interior,
  Lemma DC (i)–(iii); exhaustion reduced to `VertexExh` (conditional helpers). LL-B3b launched (`briefs/LLB3b-oscillation-exhaustion.md`:
  two-sided (2.10) + a.s. VertexExh).
- 2026-11-27: Spike E DONE (b5aee41): `review/plans/maps-side-design.md`: Lemmas 2.13/2.15/2.19 in 21 packets (CG0–CG12 cut/glue
  15.4k, IN1–IN8 infinite 9.9k); no frozen statement unprovable; oracle checks pass (maps ≤ 8 edges). AUTO-20 (PlanarFaceCycleSpace),
  AUTO-21 (port DLQG1 cut/glue with attribution). CG01 launched (`briefs/CG01-iso-geodesic.md`).
- 2026-11-27: LL-B3b DONE (a19b68c): `Internal/LocalLimit/Exhaust*` + `Infrastructure/Walk/Fluct/Oscillation` (7 modules, 1503 lines):
  `ae_oscZ` (2.10), `vertexExh_of_times` (extra strict past minimum H1, numerically necessary), `ae_vertexExh`, `tendsto_lawZ_GEv`,
  `ae_ballOfPlane_ne_none`; plane-law existence conditional on ball compatibility (→ LL-B5). LL-B5 launched
  (`briefs/LLB5-prop211-limit.md`: provider of `prop_2_11_limit`). Next: LL-Q1 (`prop_2_11_limit_properties`).
- 2026-11-27: CG01 DONE (f2d8e3d): `Internal/CutGlue/*` (10 modules, 1659 lines): DIso invariance of all frozen side/part/geodesic
  definitions + class-level characterization of the `?` functions; geodesic existence/length/prefix; one- and two-edge examples.
  CG23 launched (`briefs/CG23-separation-lconn.md`: planar separation + L-conn; top risk, Fable candidate if Sonnet fails).
- 2026-11-27: LL-B5 DONE (c4cddc0): `Internal/LocalLimit/Limit*` (7 modules, 1140 lines): ball compatibility, plane law exists and
  is unique, `lawMnRooted_eq_cond`, cylinder estimate, convergence. **SEALED** `thm.prop_2_11_limit.v1` (6bc8a8b; check.sh ALL
  CHECKS PASSED, EXTERNALS OK 7). Audit AU-LB: STATUS PROVED (EXCESS 0).
- 2026-11-27: LL-Q1 launched (`briefs/LLQ1-limit-properties.md`: no sink/no source via VertexExh + Q-map poles; acyclic via one finite stage).
- 2026-11-27: CG23 DONE (a8ac4b4): `Internal/CutGlue/{Separation*,LConn*,SideSets}` (10 modules, 1692 lines): side colouring (face cycle
  space + discrete Stokes), Lset/Rset cover/disjoint, frozen LeftFaces/RightFaces/SideDarts = colouring sets. Design risk 1 resolved by
  Sonnet. PROVENANCE row (structural adaptation). CG45 launched (`briefs/CG45-restriction-pieces.md`).
- 2026-11-27: LL-Q1 DONE (ea69b14): `Internal/LocalLimit/Props*` (4 modules, 862 lines): `ball_isPlanar` (stub balls of planar maps),
  `vtx_in_out`, `vtx_no_cycle`. **SEALED** `thm.prop_2_11_limit_properties.v1` (68a5fa9; `CHECK_TRACKED=1 tools/check.sh` ALL CHECKS
  PASSED, EXTERNALS OK 8). Audit AU-LC: STATUS PROVED (EXCESS 0). **Prop 2.11 complete (all three statements sealed).** New gate mode
  `CHECK_TRACKED=1` builds only tracked modules (workers' untracked files skipped).
- 2026-11-27: LL-C3 DONE (be35a69): `Internal/LocalLimit/Reflect` (cylinder uniqueness; no T2 instance needed). **SEALED**
  `thm.lemma_2_14.v1` (77af79d; CHECK_TRACKED gate ALL CHECKS PASSED, EXTERNALS OK 9). Audit AU-LR: STATUS PROVED (EXCESS 0).
- 2026-11-27: Spike D launched (`briefs/SD-section34-design.md` → `review/plans/section34-design.md`: §3 geodesics + §4, 16 anchors).
  CG45 running.
- 2026-11-27: CG45 DONE (3e4857b): `Internal/CutGlue/{Restrict,Pieces}*` (15 modules, 2632 lines): first-return restrictions,
  restriction_diso, bipolar cut pieces with lengths (ℓ,|P|), (|P|,r) via χ₁+χ₂ = 2+c₁+c₂. CG67 launched (`briefs/CG67-leftmost-glue.md`).
- 2026-11-27: CG6 DONE (3ee2323): `Internal/CutGlue/{Leftmost,Parts}*` (10 modules, 1644 lines): `existsUnique_leftmostGeodesic`,
  `IsMLRep`/`IsMRRep`, `cutLeft_isML`/`cutRight_isMR`, `parts_spec` (part functions are `some`). CG7 not started → CG7 launched alone
  (`briefs/CG7-glue.md`).
- 2026-11-27: Spike D DONE (0d4fdc5): `review/plans/section34-design.md` (25 packets ≈ 38k lines); finding F1 (frozen
  `IsQMostGeodesic` degenerate at interior starts → `lemma_3_6`, `lemma_4_12` H-part not provable as frozen); AUTO-22 (Ẑ coupling).
  Packet M5 asked; **author ruling R5**: R-a (restore Def 3.5 barrier) + fix M-1/M-2 locators in the same re-freeze.
- 2026-11-27: G01 DONE + CG7 DONE (210779d): quadrant structure + full Lemma 3.8 (13 modules, 2707 lines); seam glue (21 modules,
  3915 lines; `seam_reach_lifts` ported with attribution, PROVENANCE row). R5a launched (`briefs/R5a-qmost-candidate.md`: candidate
  repaired definition + finite validation → two fresh reviews → re-freeze). CG89 launched (`briefs/CG89-glue-geodesic-inverse.md`).
- 2026-11-27: R5a DONE (1ab2eb7, report `review/plans/r5-candidate.md`): candidate `IsQMostGeodesic'` (barrier via
  rightPathHalf/leftPathHalf) unique = greedy on all finite cases (old fails 3481/4177 interior ties); sliceH defect found and repaired
  (AUTO-23; 1079/1079). Review R5b-1 running; R5b-2 after CG89 frees a slot.
- 2026-11-27: R5b-1 (93c53d0): ACCEPT IsQMostGeodesic' + dependants; REJECT sliceH' (y_k on the external face) with fix F1 (set
  difference) → applied (07a545d; all classes match). R5b-2 (PDF-based) running.
- 2026-11-27: CG89 DONE (eb6a307): CG8 (seam = leftmost geodesic of the glue) + CG9(a) (cut ∘ glue = id); CG9(b) open → CG9b
  launched (`briefs/CG9b-glue-cut.md`, second Sonnet attempt; Fable fallback).
- 2026-11-27: R5b-2 (e24e80d, PDF-based): ACCEPT all (with F1). Both reviews accept → R5c re-freeze launched
  (`briefs/R5c-refreeze.md`: versioned successors .v2 under the same names, new manifest_supersede tool, M-1/M-2 locators,
  byte audit). Afterwards: graph AMEND (frozen fields of lem:3.6, lem:4.7, lem:4.12, prop:3.7, and the two sealed docstring re-hashes).
- 2026-11-27: **R5 re-freeze DONE** (0f3ea9f, tag `surface-v2`): repaired `IsQMostGeodesic` (Def 3.5 barrier) and `sliceH` (Def 4.11);
  19 entries .v1 → .v2 (supersedes), 4 new definitions, 29 closure refreshes; byte audit 4 new / 2 bodies / 7 locator-only /
  291 unchanged; manifest 304 entries; CHECK_TRACKED gate ALL CHECKS PASSED (ABI OK 304, EXTERNALS OK 9). Graph re-anchored
  (ebd45c3, AUTO-24; full graph gate passes). LL-T1 launched (`briefs/LLT1-recovery-rules.md`, start of the §4 critical path).
- 2026-11-27: CG9b DONE (133070b, second Sonnet attempt; no Fable): `glue_cut_diso`, `glue_cut_class`, `parts_injective` (8 modules,
  1072 lines). Cut-and-glue chain CG0–CG9 complete. CG1012 launched (`briefs/CG1012-lemma219.md`: Phi, weights, probability, mirror →
  providers of `lemma_2_19_leftmost` and `lemma_2_19_rightmost`).
- 2026-11-27: CG1012 DONE (9ba3034): Lemma 2.19 both cases. **SEALED** `thm.lemma_2_19_leftmost.v1`, `thm.lemma_2_19_rightmost.v2`
  (1412040; CHECK_TRACKED gate ALL CHECKS PASSED, EXTERNALS OK 11). Audit AU-CG: both STATUS PROVED (EXCESS 0).
- 2026-11-27: G78 launched (`briefs/G78-lemma314.md`: first-bead law, provider of `lemma_3_14`). LL-T1 running.
- 2026-11-27: LL-T1 DONE (7fad3b2): `Internal/Transport/Rule*` (17 modules, ~1640 lines): rules R1–R3 as stage invariants
  (`rules_stage`), stabilisation `Rule.Agree`. LL-T23 launched (`briefs/LLT23-recovery-coupling.md`: Φ, LOC-meas, WR, Ψ).
- 2026-11-27: G78 PARTIAL (6209edd): `Internal/Quadrant/Bead*` (6 modules, ~730 lines): G8 (probability identity, U-cancellation,
  face weights) and the G7 counting/cone-walk parts; `lemma_3_14_of_links` reduces the anchor to two geometric links
  (`BeadStageLink`, `BeadNoEarlierCut`; conditional helpers, not exported). Oracles: bead 541/541, renewal ≤ 2.2e-15.
  G78b launched (`briefs/G78b-bead-links.md`: uniqueness, no-earlier-cut, restriction, cut index, face set → provider).
  Disk note: ~6 GB free on the shared disk (other users); workers stop below 3 GB.
- 2026-11-27: LL-T23 DONE (86ef1ca): `Internal/Transport/{Shift,Phi,Recover*,Coupling*}` (8 modules, 1430 lines): Φ on `LocalMap`
  (chains read inside balls; `shiftRoot` not needed), LOC-meas (`measurable_PhiT`), WR (`ae_phi_ballOfPlane`), COUP (`Psi`,
  `coup_law`, `coup_iso`). Axioms standard. IN12 launched (`briefs/IN12-boundary-stage.md`, Lemma 2.13 stage + consumption
  conjuncts). Next for the LL chain: LL-T4 (iso-invariance II-1..II-4).
- 2026-11-27: G78b PARTIAL (fd340a0): `BeadNoEarlierCut` proved (`beadNoEarlierCut`), `ksubDM_diso` (KSubDM uniqueness up to
  DIso); 3 modules, 460 lines. Oracle: all of restriction / cut index / face set pass on 1333 cut walks; one-step first-return
  restriction holds for every step (1.6M darts). Worker resumed on items 3–6 (restriction, cut index, face set, assembly).
- 2026-11-27: IN12 DONE (bb5fd8a): `Internal/Boundary/*` (6 modules, 544 lines): 11 of 16 conjuncts of `lemma_2_13_boundaries`
  (B1–B3, U1–U2, R1–R2, L1–L2, E1–E2), bundled as `lemma_2_13_boundaries_partial` (statement-match probe passed). Oracle 0
  mismatches. G2 launched (`briefs/G2-regeneration.md`). IN34 brief queued (KR/KL, remaining 5 conjuncts, provider).
- 2026-11-27: G78b PARTIAL 2 (3a70b46): one-step first-return restriction `step_restrict`, `ksubDM_of_kiso`, cut index
  `firstCutIdx_stage` (4 modules, 837 lines). G78c launched (`briefs/G78c-face-set.md`: face persistence, face set,
  `beadStageLink`, provider of `lemma_3_14`).
- 2026-11-27: G2 DONE (5b6d6b0): `Internal/Quadrant/Regen*` (5 modules, 967 lines): cut times `qCutTime`, characterisation,
  regeneration at `T_m`, i.i.d. segments (`quad_iIndepFun`), additivity (`ae_ZwalkN_qCutTime`, `ae_xdp_add_qCutTime`),
  `m_k` (`ae_qMk`). Enumeration 0 mismatches. IN34 launched (`briefs/IN34-beta-identification.md`).
- 2026-11-27: G78c DONE (c42d5f9): face persistence, face set, `beadStageLink`; provider of `lemma_3_14` (8 modules, 973 lines;
  oracle 5366 cut walks, 0 failures). **SEALED** `thm.lemma_3_14.v1` (d88b3d2; CHECK_TRACKED gate ALL CHECKS PASSED, ABI OK 304,
  EXTERNALS OK 12). Fresh audit AU-B launched (`briefs/AU-B-lemma314.md`). IN34 running.
- 2026-11-27: AU-B (lemma_3_14): DECLARATION_FIDELITY PASS, EXCESS 0, INHABITATION PASS, SEAL PASS, AXIOMS PASS, **STATUS PROVED**
  (exponent #E−#F and face-type orientation checked against the PDF; firstBead = D). G3 launched (`briefs/G3-finite-geodesics.md`).
- 2026-11-27: IN34 DONE (22247fe): KR/KL selectors at boundary vertices, conjuncts U3/R3/L3/B4/E3, provider (19 modules, 2107 lines;
  oracle 325k checks, 0 violations). **SEALED** `thm.lemma_2_13_boundaries.v1` (gate ALL CHECKS PASSED, EXTERNALS OK 13). AU-IN launched.
- 2026-11-27: AU-IN (lemma_2_13_boundaries): DECLARATION_FIDELITY PASS, EXCESS 0, INHABITATION PASS, SEAL PASS, AXIOMS PASS,
  **STATUS PROVED**. Flags (not defects): E3 positional strengthening (approved, R4/S-c); B3 ⇔ E2 redundant. IN56 launched.
- 2026-11-27: IN56 DONE (5809945): time dictionary, faces exist, straddle, F1–F6; provider (10 modules, 1362 lines). **SEALED**
  `thm.lemma_2_13_submap.v1` (d2b39b5; gate ALL CHECKS PASSED, EXTERNALS OK 14). IN7 (`lemma_2_15_right`) launched; AU-IN2 queued.
- 2026-11-27: IN7 DONE (bce228e): RO, MG-a (`ur_split`, `rightTimes_finite_diff`), MG-b (`merge_of_tail`); provider (415 lines).
  **SEALED** `thm.lemma_2_15_right.v1` (7bdc875; gate ALL CHECKS PASSED, EXTERNALS OK 15). AU-IN2+AU-IN7 audit launched. B1 brief queued.
- 2026-11-27: AU-IN2 (lemma_2_13_submap) and AU-IN7 (lemma_2_15_right): both DECLARATION_FIDELITY PASS, EXCESS 0, SEAL/AXIOMS PASS,
  **STATUS PROVED**. Minor: no explicit vertex clause in the submap anchor (determined by the edge clause; R4). All 15 sealed theorems
  audited PROVED. B1 (Lemma 4.3) launched.
- 2026-11-27: G3 DONE (d90aeae): finite barrier-leftmost/rightmost geodesics, greedy, `RestrictLink` (non-vacuity
  `restrictLink_refl`, real objects `beadRestrictLink`), bead-chain consistency (16 modules, 3245 lines; oracle 14266/14266).
  G4 launched (`briefs/G4-lemma36.md`: gluing, sides_localise, provider of `lemma_3_6`). Disk 3.9 GB; worker threshold 2 GB.
- 2026-11-27: B1 DONE (ef2e459): Lemma 4.3 (`lemma_4_3_exists/left/right/stopping`; 8 modules, 1245 lines; oracle port 180k checks,
  0 mismatches). IP1 launched (`briefs/IP1-donsker.md`: free Donsker fdd + oscillation, first of six Lemma 3.11 packets, M10).
- 2026-11-27: **Frozen defect F7** (G4 worker; reproduced): `IsInfGeodesic` resolves `X.dist` at `V := ℕ` (order-category quiver;
  `instQuiverHalfPlane` not imported, ascription a no-op) ⇒ unsatisfiable, `lemma_3_6` false as frozen (machine-checked,
  `review/evidence/R6-lemma_3_6_false.lean`). Quiver scan of all frozen constants: only occurrence. Dependants = the R5 twelve; no sealed
  theorem affected. Packet `review/approvals/M6-isinfgeodesic.md` (ruling R6 requested). G4 partial (71191e8: gluing for the corrected
  reading). G4b launched on the corrected internal `IsInfGeodesicHP` (no frozen dependency).
- 2026-11-27: **R6 re-freeze DONE** (2ac4754, tag `surface-v3`): author approved R6. `IsInfGeodesic` now measures the distance in
  `HalfPlane ζ` (import `instQuiverHalfPlane`, `XDPKind.dist (V := HalfPlane ζ)`); 13 entries superseded (`IsInfGeodesic.v2`, 12 dependants
  `.v3`); byte audit 1 file / 2 lines; graph re-anchored (AUTO-25); new gate step `tools/quiver_scan.py`. Gate ALL CHECKS PASSED
  (ABI OK 304, EXTERNALS OK 15, QUIVER SCAN OK). Landed: IP1 (ed5d802, free Donsker fdd + oscillation), G4b (2f1323a, sides_localise).
  Running: G4c (rest of Lemma 3.6 on the corrected reading), IP1c (Donsker in C).
- 2026-11-27: IP1c DONE (b451427): free Donsker in C(ℝ≥0,ℝ²) (`tendstoInDistribution_polyWalk`), tightness, cylinder σ-algebra,
  step-path corollary in the anchor's carrier (13 modules, 1667 lines). IP2 launched (`briefs/IP2-bessel.md`: vendor UST Brownian
  library @ 49cf5c9 — same Mathlib pin — and BES(3)/killed-BM Doob transform at fdd level).
- 2026-11-27: G4c DONE (7ee9cac): Lemma 3.6 (barrier link, path bridge, uniqueness, both cases; 15 modules + provider, 2033 lines).
  **SEALED** `thm.lemma_3_6.v3` (8f41ab4; gate ALL CHECKS PASSED, EXTERNALS OK 16, QUIVER SCAN OK). AU-G4 launched.
- 2026-11-27: AU-G4 (lemma_3_6 + repaired IsInfGeodesic v2 / IsQMostGeodesic v3, elaboration-level): all PASS, EXCESS 0,
  inhabitation by a concrete q-most geodesic, **STATUS PROVED**. Findings non-blocking. All 16 sealed theorems audited PROVED. RM launched.
- 2026-11-27: RM DONE (9d06e13): downward L² convergence of conditional expectations + tail-trivial/product corollaries
  (3 modules, 496 lines; Kolmogorov 0-1 non-vacuity). G5 launched (`briefs/G5-prop37-cond.md`, Prop 3.7 conditional structure).
- 2026-11-27: IP2 DONE (51082f3): vendored UST Brownian library (9 files @ 49cf5c9, PROVENANCE rows), four independent BMs
  (`exists_four_independent_bm`), killed BM / BES(3) / Doob transform / Feller / orthogonal coordinate at fdd level (20 modules).
  IP3 launched (`briefs/IP3-comparison.md`, V3).
- 2026-11-27: G5 PARTIAL (a0e8d15): Prop 3.7 probabilistic core (`qFilt` = F_k, `condExp_past`, `condIndep_sides`, `tendsto_measure_Ek`,
  `product_formula_of_determined`; 10 modules, ~1950 lines). AUTO-26: M^L_s/M^R_s follow BG25 (boundary-vertex definition).
  G5b launched (`briefs/G5b-prop37-geometry.md`: restriction of P̂, finite sides, F_k monotonicity incl. shift-bead lemma).
- 2026-11-27: IP3 DONE (7bf565e): V3 comparison (`tendsto_condWalk_fdd`, `condWalk_fdd_locUnif`; 16 modules). IP45 launched
  (`briefs/IP45-tightness-identification.md`: V4 tightness of P̂, V5 identification; then IP6 = provider of `lemma_3_11`).
- 2026-11-27: G5b PARTIAL (18fa68b): restriction of P̂ to the finite map (`qGeod_restrict_past`), finite sides `sideMapZ` (BG25/AUTO-26;
  s = 0 is the source) with determinacy (`determined_left/right`, `product_formula_sides`), walk part of F_k monotonicity
  (`qPsi1_eq`). 18 modules, ~3000 lines. G5c launched (`briefs/G5c-shift-bead.md`: shift-bead lemma, XDP monotonicity, `qFilt_antitone`).
  After G5c: G6 (Hewitt–Savage tail triviality, RM limit, σ-algebra identification sideMapZ ↔ qSideMap, measurability, provider of prop_3_7).
- 2026-11-27: G5c DONE (fd01688): shift-bead lemma (`shiftRel_stageN`, `dist_endId_shift`), XDP monotonicity, `qFiltN` exactly antitone
  (null-completed; RM applies, `qFiltN_tendsto`). 6 modules, 982 lines. G6 launched (`briefs/G6-prop37.md`, provider of prop_3_7).
- 2026-11-27: IP45 DONE (ef3a4ae): V4 tightness, V5 identification, transfer; `lemma_3_11_core` (anchor + `hm` measurability). IP6
  launched (`briefs/IP6-lemma311.md`: measurable-modification reduction, provider of `lemma_3_11`). G6 (prop_3_7) running.
- 2026-11-27: IP6 DONE (ccd5732): measurable modification; provider of `lemma_3_11` (Lemma 3.11 complete, IP1–IP6). **SEALED**
  `thm.lemma_3_11.v1` (2b20155; gate ALL CHECKS PASSED, EXTERNALS OK 17, QUIVER SCAN OK). AU-IP launched.
- 2026-11-28: AU-IP (lemma_3_11): DECLARATION_FIDELITY PASS, EXCESS 0, INHABITATION PASS (four independent BMs), SEAL/AXIOMS PASS,
  **STATUS PROVED**. All 17 sealed theorems audited PROVED. D-LLT4 (design spike: II-1/II-2 targets, Q-D4 probe) launched.
- 2026-11-28: G6 PARTIAL (1ec470a): tail triviality (Hewitt–Savage on the iid segments), a.e.-measurable side events,
  `indepFun_sideSeq`, `prop_3_7_of_identification` (conditional helper). G6b launched (`briefs/G6b-side-identification.md`:
  G1–G5 identification qSideMap ↔ sideMapZ, provider). D-LLT4 design spike running.
- 2026-11-28: D-LLT4 DONE (e0f9d42, `review/plans/llt4-design.md`): LL-T4 Lean targets and packet split (T4a–T4e2, IN8 path ~4.5k,
  with faces ~6.5k); **Q-D4: Lemma 4.2 does not need Lemma 2.15 left** (AUTO-27) ⇒ the §4 chain B2→B7 (Thm 1.6) is ungated.
  B2-pre launched (`briefs/B2pre-betaL.md`). G6b running.
- 2026-11-28: B2-pre DONE (52b31b0): deterministic β^L helpers (`betaL_symmDiff_finite`, `betaL_segment`, `leftPathPlane_isSome`;
  8 modules, 644 lines). B2 launched (`briefs/B2-lemma42.md`: S41.2 + Lemma 4.2 via AUTO-27 route).
- 2026-11-28: G6b DONE (9df5f6d): side identification (intrinsic root, partial ball reading, measurable lamLim); provider of
  `prop_3_7` (Prop 3.7 complete: G5/G5b/G5c/RM/G6/G6b). **SEALED** `thm.prop_3_7.v3` (ff2cc12; gate ALL CHECKS PASSED, EXTERNALS OK 18).
  AU-G6 launched. B2 (Lemma 4.2) running.
- 2026-11-28: B2 PARTIAL (db63ac4): S41.2 at plane level (`section412`), `ring_exists`, Lemma 4.2 second claim conditional on
  the Jordan fact (`lemma42_second_of_jordan`); 9 modules, ~1300 lines; oracle 0 mismatches. B2b launched (`briefs/B2b-jordan-lemma42.md`).
  AU-G6 (prop_3_7) running. LL-T4a queued.
- 2026-11-28: AU-G6 (prop_3_7): all PASS, EXCESS 0, **STATUS PROVED** (finding 1, a stale provider docstring, fixed). All 18 sealed
  theorems audited PROVED; §3 complete. LL-T4a launched (`briefs/LLT4a-partiso.md`). B2b running.
- 2026-11-28: LL-T4a DONE (5c15852): selectors, PartIso calculus + rigidity, mirror extraction (4 modules). T4c1 launched (generic
  brief `briefs/LLT4-packet.md`; window isomorphisms). B2b running.
- 2026-11-28: LL-T4c1 DONE (7fcfc56, window isomorphisms, labels), LL-T4c2 DONE (15c818c, `exists_tm` time bijection). T4b launched
  (stage selector bridges). Then T4d1 (MirrorPlaneIso) → IN8 (lemma_2_15_left). B2b running.
- 2026-11-28: LL-T4b DONE (0e2d13d, stage selector bridges), LL-T4d1 DONE (0d6e420, `MirrorSel`, `ae_mirrorSel`; AUTO-28 corrects two
  design statements). IN8 launched (`briefs/IN8-lemma215-left.md`, provider of `lemma_2_15_left`). B2b running.
- 2026-11-28: IN8 DONE (0e3b8d0): Lemma 2.15 left by reflection (LL-T4a/b/c1/c2/d1 + coup_law + lemma_2_15_right for W.dual).
  **SEALED** `thm.lemma_2_15_left.v1` (556a063; gate ALL CHECKS PASSED, EXTERNALS OK 19). AU-IN8 launched. §2 complete.
- 2026-11-28: AU-IN8 (lemma_2_15_left) **STATUS PROVED**; all 19 sealed theorems audited PROVED. B3 launched (`briefs/B3-lemma413.md`,
  Lemma 4.13 KMSW side, BR2; Fable candidate after a Sonnet attempt). B2b running.
- 2026-11-28: B2b DONE (d5f1ffc): Jordan fact (`jordan_ae`), Lemma 4.2 claims 1–2 + edge level (`lemma42_ae`), 8 modules, 2084 lines.
  Plane-level only; the bridge to the frozen `hatMap` is folded into B3 (BR2). B3 running; one slot free.
- 2026-11-28: LL-T4d2 DONE (0357dee, MirrorPlaneIso, vertex/quiver bijections). T4e1 running. B3 PARTIAL (4e812d8, walk/stage bookkeeping
  of Lemma 4.13; oracle confirms (4.7) literal); worker resumed on β_0 membership, Properties 1/3 + hatMap bridge, BR2 (Fable is the
  fallback if this Sonnet attempt fails).
- 2026-11-28: B3 PARTIAL 2 (caa514b, corner persistence `Z_corner`). Two Sonnet rounds stalled on the planar core ⇒ **Fable** launched
  for the remainder (B3F, `briefs/B3F-lemma413-fable.md`; the project's only Fable worker; design-designated FC packet). T4e1 running.
- 2026-11-28: LL-T4e1 DONE (a8cda9b, face correspondence + type swap), LL-T4e2 DONE (3d92502, `MirrorFaceMap`, Left/RightFacesPlane images)
  — **LL-T4 complete**. B4 launched (`briefs/B4-law-zhat.md`: B-comb, iid pieces, BR1). Fable B3F (Lemma 4.13) running.
- 2026-11-28: B4 DONE (06096cd): B-comb identity, strong-Markov recursion, **BR1** `zl_br1_isQuadrantLaw` (8 modules, 1335 lines;
  residuals ≤ 1.1e-16). LL-D1 launched (`briefs/LLD1-measurability.md`). Fable B3F (Lemma 4.13 / BR2) running.
- 2026-11-28: usage limit hit (B3F Fable and LL-D1 stopped mid-run); after reset both resumed via SendMessage. B3F had left 5 uncommitted
  sorry-free `Lemma413*` files (~2000 lines), not yet verified or landed.
- 2026-11-28: LL-D1 DONE (ebb8c1e): EC lemma, `measurable_ballOfSub`, `measurable_ballOfHalf` (everywhere), a.e. criterion
  `exists_measurable_ballOfSub` (4 modules, 745 lines). D-PROP41 design spike launched (`briefs/D-PROP41-design.md`). B3F (Fable) running.
- 2026-11-28: **B3F (Fable) DONE** (1978f21): Lemma 4.13 complete — β_0 membership, E(M̂) = S₁ bridge, **BR2** `lemma413_BR2_ae`
  (9 modules, ~3240 lines; oracle lemma413 0 mismatches). B5a launched (`briefs/B5a-prop41-law.md`: Prop 4.1 (b),(c),(d)). D-PROP41 running.
- 2026-11-28: D-PROP41 DONE (f11e13f, `review/plans/prop41-design.md`): 28 packets ≈ 35k lines; only 7 of 16 anchors need the reflection;
  thm_1_6 path ≈ 5.3k (BH1 → B6a → B6b → B7). Generic brief `briefs/P41-packet.md`. BH1 launched. B5a running.
- 2026-11-28: B5a DONE (780d5bc): Prop 4.1 conjuncts (b),(c),(d) for all n (`prop41_b/c/d`), `ae_all_shift`, BR2 for all n; (b) by a
  frozen-vertex argument (no bridge needed). QB1 launched (P41). BH1 running.
- 2026-11-28: QB1 DONE (46129d7: additivity through cut vertices, admissible sequences, qb_isBusemann), QB2 DONE (8ca555c: measurable
  busLim/busLimY/busLimZ, uniqueness). QI launched (generic quiver-embedding invariance). BH1 running.
- 2026-11-28: QI DONE (779ba70, generic quiver embeddings: dist/Admissible/IsBusemann invariance), T3a DONE (5923ea3, II-3 plane sets under
  MirrorPlaneIso). W1 launched (quadrant walk recovery Φ̂). BH1 running.
- 2026-11-28: BH1 DONE (1678b08): half-plane/plane dictionary (`bh_endId`, `HalfToPlane`; vertex map injective on used ids; 8 modules,
  ~1790 lines; oracle 0 failures). B6a launched (containment, law at τ_k; bridges HalfToPlaneAt ↔ QEmb). W1 running.
- 2026-11-28: W1 DONE (3ade38c): quadrant walk recovery (`measurable_PhiHT`, `ae_phiHalf_ballOfHalf`, `ae_phiHalf_hatMap`; forward-only
  condition CondH; 10 modules, 1360 lines). BH2 launched (planeSubBall, bh_hatMap/hatMap'). B6a running.
- 2026-11-28: B6a DONE (55c20f8): law at τ_k, BR2 at τ_k, BG25 Lemma 5.2 containment (`contain_paths`; new planar argument
  `hat_no_past_out`; fixed the design's `le_map_apply` direction), BH1↔QI bridge. BR2+ launched (quiver-level BR2). BH2 running.
- 2026-11-28: BH2 PARTIAL (412d7a3): `planeSubBall` + a.s. existence; `bh_hatMap(')` blocked (root endpoints never interior; needs a
  rotation-level sub-map embedding at outer-cycle darts + side-edge dictionary). BH3 launched for that (reflection chain only; the
  thm_1_6 path does not need it). BR2+ running.
- 2026-11-28: BR2+ DONE (c0b3617): `hatQEmb` (quadrant map of Ẑ ↪ S₁-restricted quiver of M̂, unconditional); plane form + transfers
  to M_{0,∞} take the inline `hlink` (side-edge dictionary), requested from BH3. GEO-D launched (oracle first). BH3 running.
- 2026-11-28: GEO-D PARTIAL (oracle: 795 stable windows, 0 failures): `geo_root`, `geo_quad` proved; `geo_past` conditional on `GeoCmp`
  (in-path comparison). Worker resumed on GeoCmp. BH3 running (hlink first).
- 2026-11-28: BH3 PARTIAL (0922e02): rotation clause `EmbV.rot_firstRet` (incl. outer cycle), `ballCls_ksub_eq_of_embV`, `hatMap` reduced
  to `hlink` (`bh_hatMap_of_link`), β paths half = plane (`bh_beta_ae`). HL launched (`briefs/HL-hlink.md`: hlink by reachability, then
  bh_hatMap). GEO-D (GeoCmp) running.
- 2026-11-28: HL DONE (8edd945): `hlink_ae` (S₁-created edges = plane `hatEdges`, by reachability via a stage invariant; no faces),
  `bh_hatMap` a.s. for all n; BR2+ plane form and transfers now unconditional. B6b launched (common cut vertices, P41).
- 2026-11-28: GEO-D DONE (adb2a0a): `GeoCmp` proved (closure induction, lemmas (S)/(D), `jordan_mirror`); `geo_root`, `geo_quad`,
  `geo_past`, `ae_geo_past` unconditional (Geo set 10 modules, 1275 lines). BH4 launched (`briefs/BH4-hatmap-prime.md`: `bh_hatMap'`).
  B6b running.
- 2026-11-28: B6b DONE (7ae9b50): `common_cuts` (S16.1-S16.2; cut-vertex conclusion as separation `FinSep` in H0, internal form B7/B8a
  consume), `ae_common_descendant` (right-boundary merging via `lemma_2_15_right`), `eventually_visits_of_finite_avoid` (6 modules,
  739 lines). B7 launched (`thm_1_6` assembly + provider, P41). BH4 running.
- 2026-11-28: BH4 PARTIAL (f5f5f52): edge dictionary `lam_mem_side_true_iff` (face-index induction, no complement identity),
  root `hatPrime_root` (no statement change), ball comparison; `bh_hatMap'_of_stub` conditional on the lower-left stub clauses
  (S1 membership/flags, S2 completeness; 5 modules, 797 lines). Worker resumed on S1/S2. B7 running.
- 2026-11-28: **B7 DONE (03f54ae); thm_1_6 SEALED (196a8ad)**: S16.5 admissible sequence `ae_east_admissible` (right boundary,
  `lemma_2_15_right` merge), S16.3 `ae_busemann_const` at a common cut vertex, S16.4 existence/uniqueness, X = `busLim` (measurable);
  gate ALL CHECKS PASSED (20 sealed). AU-T16 audit launched. BH4 (stub clauses) running.
- 2026-11-28: AU-T16 PROVED (thm_1_6: fidelity PASS, 5-bin 1/1/0/0/0, F2 non-vacuous via BusemannExists' ∃ admissible + ∃!; R6 carrier
  instQuiverHalfPlane). Note: `IsBusemann`/`BusemannAlong` alone are weaker than Def 1.5 (known, design §7.5; thm_1_7 consumers
  need S17.0 with one admissible w). **BH4 DONE (39cf4d2)**: `bh_hatMap'` unconditional (11 modules, 1565 lines). T3b launched
  (MirrorClass*: PartIso.restrict, planeSubBall_mirror, ae_mirrorWindows). D2 launched (HatMeas*).
- 2026-11-28: D2 DONE (75fa02b): `measurable_hatMap`, `measurable_hatMap'` everywhere (measurable reachability/face closures; no
  BallSubStab), AEMeasurable at `tau1Z` (3 modules, 353 lines). C3a launched (Compare*: IsQMostGeodesic M_{0,∞} vs quadrant, Lemma
  4.4/4.10 via sealed lemma_3_6). T3b running.
- 2026-11-28: T3b DONE (554cc29): `PartIso.restrict`, `planeSubBall_mirror` (design §3.5 as written), `ae_mirrorWindows`,
  `ae_geo_class_plane` (plane-level class identity at τ₁; 5 modules, 685 lines). GEOm launched (GeoMeas*: hatMapL rooting,
  geo_class, past functional G₁, geo_functional). C3a running.
- 2026-11-28: C3a PARTIAL (41d9d5d): geodesic comparison both directions, faces of M̂ ⊂ faces of M_{0,∞}, ae_qmost_hat_* from sealed
  lemma_3_6; ∃! transfer conditional on G1 (barrier = rightmost-path equality) and G2 (no-leak region lemma). Orchestrator renamed
  C3a's `HatCtx` → `CmpCtx` (clash with CommonCutTransfer; joint import checked). GEOm PARTIAL (39647ea): `hatMapL`, `geo_class`,
  future functional G₂ (`ae_geo_future`), `ballPastSub`/`G1pre` measurable; `geo_functional_of_stage` conditional on `hreg`
  (stage-level past region at m_{a,0}; est. 1.5–2.5k lines). Both workers resumed (full budget). Fable reserved for hreg if the
  Sonnet round stalls.
- 2026-11-28: GEOm round 2: no new Lean. Analysis: `EmbV` cannot serve the same-start stage extension (stepEast/stepFace break
  the UL/UR/faces prefix shape); hreg = S1 (extension relation + first-return + ball engine, ~0.9–1.3k) + S2 (stage region,
  identification incl. futureM containment, ~1.5–2.5k). Sonnet attempt counted as failed → Fable planned for hreg after the
  worker writes `review/plans/geom-hreg-interface.md` (probed statements). C3a running.
- 2026-11-28: C3a round 2: no new Lean. G1 (barrier equality at boundary vertices of M̂: outer-corner clause + out-dart
  contiguity in non-interior stages, >800 lines) and G2 (bead-frame region closure + ζ₀ between_iff, >1000 lines) split off as
  separate packets (C3a-G1, C3a-G2), queued behind the hreg Fable run. III + B10b launched (thm_1_7_iii/iv providers, Thm17*).
  GEOm worker writing the hreg interface.
- 2026-11-28: hreg interface written and probed (68dcf5f, `review/plans/geom-hreg-interface.md`: S1 same-start engine ~1.0–1.3k,
  S2 region ~2.5–3.7k; risks R1–R6). **Fable HREG-S2 launched** (oracle R1/R2 first; `GeoMeasRegion*`, `GeoMeasHreg`).
  HREG-S1 (Sonnet, `briefs/HREG-S1.md`) queued for the next free slot. III + B10b running.
- 2026-11-28: **III + B10b DONE (8705b53); thm_1_7_iii, thm_1_7_iv SEALED (1acb7ac)**: (iii) edge x_{k-1}→x_k + one-edge
  distance step along the admissible eastVtx sequence; (iv) two positive-probability quadrant cylinder events (single-edge bead:
  X(1) = -1; single-face bead with ω_{a,b} ≠ 0: X(1) = b-1-a), route via quadrantLaw_cyl_inter_quadB + BR1 (not lemma_3_14).
  Design note: prop41-design D4 `μ.map f S ≤ μ (f⁻¹' S)` for arbitrary S is false (le_map_apply is the reverse); use measurable
  sets. Gate ALL CHECKS PASSED (22 sealed). AU-T17 launched; HREG-S1 next. Fable HREG-S2 running.
- 2026-11-28: AU-T17 PROVED (both: fidelity PASS, 5-bin 2/1/2/1/0; signs match frozen IsBusemann; `Measure.support` on discrete ℤ,
  non-degenerate given hX; (iv) uses only frozen Weights fields). HREG-S1 launched (Sonnet, GeoMeasSame*). Fable HREG-S2 running.
- 2026-11-28: **HREG-S1 DONE (1fb6a78)**: `SameStart`, `FirstRet` (agreement outside ≤ 2 darts + arrange_firstRet; R5 holds),
  `ballCls_ksub_eq_of_sameStart` (interface statement; `firstRet_trans` needs `Good S`; 4 modules, 760 lines). Fable told S1 landed.
  B12a launched (Prop18Y*: prop_1_8_exists_y/z, law_z providers). Fable HREG-S2 running.
- 2026-11-28: **Fable HREG-S2 DONE (433fa9b)**: oracle R1 84/84 windows, R2 2383 positions 0 failures (tools/ref/oracles/hreg/);
  stage region stD/stX/stρ with selector stSel, soundness + completeness, `ae_hreg`, **`geo_functional` unconditional** (10 modules,
  2535 lines; ~47 min). GEOm complete. T6a launched (Indep41*: indepFun_iic_ici, indep_of_geo, indep_tau1, law_pair_tau1,
  prop41_indep, provider prop_4_1). B12a running.
- 2026-11-28: **T6a DONE (2e7f89e); prop_4_1 SEALED (89670d1)**: indepFun_iic_ici, indep_of_geo, indep_tau1 (geo_functional +
  coup_law), law_pair_tau1 (strong Markov), prop41_indep (all n); provider = ⟨prop41_indep, prop41_b, prop41_c, prop41_d⟩. Gate ALL
  CHECKS PASSED (23 sealed). AU-P41 launched. B12a running.
- 2026-11-28: AU-P41 PROVED (prop_4_1: fidelity PASS, 5-bin 3/1/1/0/0; Option LocalMap σ-algebra Borel with isolated none;
  ball cylinders generate Borel so (d) determines the law; all conditional helpers on the chain discharged). B12a PARTIAL
  (b3abd54): prop_1_8_exists_y provider; exists_z conditional on z_k existence; law_z needs leftBdyVtx ↔ y/z dictionary.
  exists_y sealing (gate running). Boundary-dictionary interface spec launched (`review/plans/bdict-interface.md`: G1, G2, Z, LB).
- 2026-11-28: prop_1_8_exists_y SEALED (gate ALL CHECKS PASSED, 24 sealed). B12b running (Prop18B*). bdict interface running.
- 2026-11-28: 5-hour usage limit paused B12b and the bdict interface writer; both resumed via SendMessage after the reset.
- 2026-11-28: **B12b DONE (9277077); prop_1_8_iii, prop_1_8_iv SEALED** (gate ALL CHECKS PASSED, 26 sealed). bdict interface
  written (6388d28; oracle 0 failures in ~63k selector + 159k region comparisons): Fable BD-G2 (no-leak, BdLeak*) and Sonnet
  BD-CORE (N1, N2, Core, G1, Z, LB; exists_z + law_z providers, BdCore*/BdDict*) launched.
- 2026-11-28: **Fable BD-G2 DONE (5b22914)**: `noLeak_hat_of_barrier` (FI by face-side counting, CL via bead frames), a.s.
  `ae_beadGood_hat_*` (AUTO-29: G2 needs BeadGood ẑ, a.s.). Unconditional once BD-CORE's `barrier_hat_eq` lands. BD-CORE running.
- 2026-11-28: AU-P18a PROVED (prop_1_8_exists_y, iii, iv: fidelity PASS, EXCESS 0, toNat exact on Ici 0, no Nat truncation in (iii)).
- 2026-11-28: chain-4.7 interface spike launched (`review/plans/chain47-interface.md`: B8a, B8b, C3b, B9a, B9b + S17.1 oracle
  `tools/ref/oracles/s171_oracle.py`). BD-CORE running.
- 2026-11-28: **BD-CORE (c63bef4)**: N1 (left/right), N2 + Core (left), G1 for left = false, Z, LB; **prop_1_8_exists_z, law_z
  SEALED** (gate ALL CHECKS PASSED, 28 sealed). Worker resumed: right selector at the roots via EmbV (cross-start), full
  barrier_hat_eq, unconditional noLeak_hat, C3a final (ae_qmost_half_*). Chain-4.7 interface spike running.
- 2026-11-28: chain-4.7 interface DONE (821b916): ~9.5–12.7k lines; S17.1 oracle 5772/5772 (tools/ref/oracles/s171_oracle.py);
  uniform slices_determined; C3a reach-form exports requested from BD-CORE. Generic brief `briefs/C47-packet.md`. AU-P18b running.
  Next: B8a-1 (Coal*, independent of C3a), then B9a when C3a final lands.
- 2026-11-28: AU-P18b PROVED (exists_z: zVtx starts at x_{-1}; law_z: IdentDistrib on ℕ → ℤ, hypotheses jointly satisfiable
  by a compiled probe; no assumed helper). All 28 sealed theorems audited PROVED. B8a-1 launched (Coal*).
- 2026-11-28: **C3a COMPLETE (e9831f2)**: right selector at roots (rightOutHalf_root via RootInv; root of M_{0,∞} by a ζ_n vs
  ζ₀ stage comparison using hmin), `barrier_hat_eq` (both left), unconditional `noLeak_hat`, **Lemma 4.4/4.10 in M_{0,∞}**:
  `ae_existsUnique_reach`, `ae_existsUnique_xk/yk/zk` (7 modules, 1241 lines; BD total ≈ 3.4k). B9a launched (Lemma45*). B8a-1 running.
- 2026-11-28: **B8a DONE (8b0ec72)**: suffix property (qmost_suffix_quad via bead frames), merge, coalescence, thetaX/thetaY isSome
  and spec (x and y; 7 modules, 1042 lines; interface statements verbatim). B8b launched (Lemma48*, SliceRegion*, SliceClass*).
  B9a running.
- 2026-11-28: B9a PARTIAL (124125a): `indep_past_future_tau`, `skeleton_indep` (interface statements), `ae_qGeod_hat`,
  `ballOfSub_eq_of_match_sub`; `lemma45_of_glue` conditional on (S) face seed, (B) future-active stage match, `qSide_functions`
  (gluing), `hsome`. **Fable B9A-REST launched** (4th Fable use; only Fable running). B8b running.
- 2026-11-28: B8b PARTIAL (3674c23): **Lemma 4.8** `ae_lemma48_x/y` (any U with BusemannAlong), `exists_restriction_missing`,
  `isPlanar_restrictCM`, slice class via KSubDM persistence; `ae_sliceG_isSome_of_restrData` conditional on SliceRestrData (slice
  finiteness [Jordan-type], root, missing-outer, connectivity). C3b-factor launched (SliceFactor*, SliceMeas*: Borel factor,
  standard Borel Option LocalMap, slices_determined_of_rigid). Fable B9A-REST running. Queued: slice region (B8b-rest), C3b-rigid.
- 2026-11-28: **Fable B9A-REST (8925e5f)**: (S) side-edge seed [k ≥ 0], (B) ball comparison from arbitrary roots (cut-time stages,
  no future-active ι needed), hsome (`ae_qSide_isSome`), `ae_qSide_right_eq_hat` (interface), `identDistrib_qSide_right`;
  `lemma45_of_determined` (Doob–Dynkin) leaves one hypothesis `hdet` (gluing up to rooted iso). Rigidity-toolkit interface spike
  launched (`review/plans/rigid-interface.md`: hdet, slice rigidity, slice region finiteness). C3b-factor running.
- 2026-11-28: C3b-factor DONE (fc49dde): `exists_measurable_factor_ae` (Lusin separation; + `[Nonempty β]`), Polish/standard Borel
  `LocalMap` and `Option LocalMap`, everywhere-measurable sides/slices/coalescence, König for geodesics, Lusin–Souslin selector;
  `slices_determined_of_rigid_locFin` conditional on a.s. LocFinOut, Good and rigidity (11 modules). LF packet launched
  (LocFin*: a.s. finite out-degree via bvf_frozen). Rigidity interface spike running.
- 2026-11-28: LF DONE (7bb3707): `ae_locFinOut` (frozen vertices), `slices_determined_of_rigid'` (only Good + rigidity left).
  B10a-pre launched (Thm17i*: mapLeftLen/RightLen, slice lengths [S17.1], ae_increment_eq_slice, thm_1_7_i/ii_of_lemma47).
  Rigidity interface spike running.
- 2026-11-28: B10a-pre (27ee159): mapLeftLen/RightLen, sliceIncr, `thm_1_7_i/ii_of_lemma47` (frozen conclusions; hypotheses h47 +
  hout = slice outer face). hout added to the rigidity spike (slice structure: Jordan for q-most geodesics, region finiteness,
  SliceRestrData, hout; plus hdet, rigidity). T6bQ-pre launched (Prop18Q*: qm_quiver, prop_1_8_i/ii_of_thm17 at W.dual).
- 2026-11-28: rigidity/slice-structure interface DONE (de276c5; oracle 57,650 guarded slices 0 failures): stage-level toolkit
  (PartIso.unique, no compactness), hdet via BallDet, shared slice-structure core. **Fable SS launched** (5th Fable use; SliceRegion*,
  SliceOuter*: region finiteness, SliceRestrData, hout → ae_sliceG_isSome, ae_sliceG_lengths). T6bQ-pre running. Queued: toolkit +
  hdet_of_ballDet (Sonnet, RigidTk*), rigidity transport, hdet gluing.
- 2026-11-28: **T6bQ-pre DONE (1f5d847)**: `prop_1_8_i_of_thm17`, `prop_1_8_ii_of_thm17` (frozen conclusions; hypotheses = thm_1_7_i/ii
  at W.dual; coupling ξ ↦ (Ẑ(shiftSeq ξ τ₁), Ψ ξ), qm_bus_ae; QmEta + ae_qmEta). Providers are one-liners once thm_1_7_i/ii seal.
  RigidTk launched (toolkit + hdet_of_ballDet + lemma45_of_ballDet). Fable SS running.
- 2026-11-28: Fable SS PARTIAL (cc30111): J1 (no face on both sides of a geodesic from x_k, all k, via stage Z/2 colourings),
  V1, O1, S0, separation. Oracle: θ.1 = 0 never occurs (0/1196 slices with k ≤ 0, counted before filters). Fable resumed on region
  finiteness, SliceRestrData, hout, assemblies, NC. RigidTk DONE (7a61e36): toolkit, sliceMap_congr_of_restrPartIso, hdet_of_ballDet,
  lemma45_of_ballDet, splice_firstRet_old (sideNext_restrict in eventual-path form). BallDet (G2–G4) launched on Sonnet.
- 2026-11-28: BallDet Sonnet attempt: no BallDet; landed `lemma45_of_ballDet_only` (76a139f: lemma45 from BallDet alone) + oracles
  tools/ref/oracles/balldet/ (corrections: some insertion darts old-only; activated UR stubs are part of the interface). Missing piece
  isolated: stage structure theorem (one inserted block per vertex at an outer corner) → G-ST launched (Sonnet, RigidHdetStruct*).
  Fable SS round 2 (ea71d93): **ae_slice_region_finite** (interface), SliceRestrData (a), (b) all k [θ.1 ≥ 1 for k ≤ 0], (d);
  open (c) + hout (both need SFM ⊇), NC. Fable SS resumed (round 3).
- 2026-12-04: 5-hour usage limit had paused Fable SS round 3 and G-ST; both resumed via SendMessage (work on disk intact).
  Shared disk 9.5 GB free (our .lake/build 6.3 GB; probes 4.7 MB).
- 2026-12-04: **G-ST DONE (c0de0e9)**: stage structure theorem for the BallDet gluing (IsTop corners on the outer cycle, one block
  per vertex, block first return = s.leftNb, FInv interface + stub flags; 10 modules, 1613 lines; oracles 82,147 corners / 45,448 stage
  pairs, 0 failures). BD-S launched (RigidHdetSet*: the three BallDet edge-set identifications). Fable SS round 3 running.
- 2026-12-04: **Fable SS round 3 DONE (b9ba0c2)**: `ae_sliceG_isSome` (lemma_4_7 conjunct 1), `ae_hout`, `ae_sliceG_lengths`,
  `ae_increment_eq_slice` UNCONDITIONAL (11 modules, 2823 lines; SS total ≈ 5.7k). thm_1_7_i/ii now need only lemma_4_7.
  Fable resumed on rigidity (NC, sliceDSet_subset_side, transport, slices_determined). BD-S (BallDet sets) running.
- 2026-12-04: Fable rigidity round (b56c78b): **NC** for the Lean SideEdgesHalf (pinch risk settled), full SFM (colour form),
  ae_exists_sideRadius, SliceGood/SliceGood2 (+ a.s.), `slices_determined_of_sideTransport` — one open hypothesis hT (geodesic
  transport under RestrPartIso). TR launched (Sonnet first, per interface; SliceTransport*). BD-S running.
- 2026-12-04: BD-S (e490a33): BallDet edge sets — clause 3 (k ≤ 0 right) and clause 2 (k ≤ 0 left) a.s.; clause 1 (k ≥ 0 left)
  conditional on hOldL, hOldNew (face exhaustion; oracle-true). **Fable BALLDET-F launched** (fresh agent; BallDet* → lemma45).
  TR (hT transport, Sonnet) running.
- 2026-12-04: TR (58d6c87): transport hT reduced to hSegU — (a) geodesic segments [core, ~40%], (b) root, (c) outer arc; region
  via colour transport done; SliceGood3 a.s. TR2 launched (Sonnet: arc, avoid-set transport, side-greedy lemma, then (a)(b)).
  Fable BALLDET-F running.
- 2026-12-04: TR2 (56374ec): hSegU reduced to SegGeodCore (prefix transport + θ' = θ) and SegArcCore (outer arc); both need the
  outer-face walk of the side restriction and a side-greedy bridge (planar; next Fable after BallDet; possible shortcut via the
  M_{0,∞} greedy characterization + distance exchange + NC). T6bF-pre launched (Lemma412*: MapWM.mirror, sliceH ↔ mirror sliceG,
  ae_sliceH_isSome, lemma_4_12_of_parts). Fable BALLDET-F running.
- 2026-12-04: Fable BALLDET-F partial (0ed08d0): clause 1 a.s. (hOldL, hOldNew); `ballDet_of_glue` reduces BallDet to three gluing
  statements h1–h3; restrPartIso_of_dartMap, IsBlock.next_*. Common missing tool with rigidity's SegArcCore: outer-face walk of a
  restriction (φ-orbit, preserved by any PartIso) identified with the stage outer cycle. Fable resumed (full budget): h3 → h2 → h1.
  T6bF-pre running.
- 2026-12-04: T6bF-pre (c1580db): MapWM.mirror, aemeasurable_sliceH_lawN, law transfer, `lemma_4_12_of_parts` (frozen conclusion;
  hypotheses lemma_4_7 at W and W.dual, HTransport, G ⟂ H). Design correction: y_k ↦ x_{k+1} (qm_y_x_index); transport at τ₁.
  T6bF-2 launched (HQuadCompare via committed C3a exports; HTransportQuad mirror slice transport). Fable BALLDET-F running.
- 2026-12-04: **BALLDET-F round 2 (3d7b0fd): h3 proved** (glue3_det, no assumptions) + reusable gluing machinery (GlueSys/FRet,
  RestrSpec, restrPartIso_glue, star_next). Fable resumed on h2 (β-gluing in M_{n,∞}) → h1 → BallDet → lemma45. T6bF-2 running.
- 2026-12-04: T6bF-2 (e353e00): **HQuadCompare proved**; mirror slice toolkit (ksubDM_transport_mirror, root ^^^ 1;
  exists_mirrorRestrPartIso_of_ballOfSub_eq; sliceMap_mirror_of_mirrorRestrPartIso); `lemma_4_12_of_slice_parts`. HTransportQuad
  reduced to HQuadMirror (R-slice, hardest) + HGReindex. HGReindex launched (Sonnet, Lemma412R*). Fable BALLDET-F round 3 running.
- 2026-12-04: BALLDET-F round 3 (7a3e940): **AUTO-31** — uniform BallDet clauses 1–2 false (unbounded face degree); Lemma 4.5
  re-routed to pointwise gluing (`lemma45_of_glue_loc` from pointwise h1, h2; h3 done). restrPartIso_glue2 + β rotation laws
  proved; h2 gaps: LinC at stubs, hatMap' as flagged restriction, β chain, reach, a.s. Fable resumed. HGReindex running.
- 2026-12-04: BALLDET-F round 4 (f2240c3): h2 rotation law complete (LinC incl. lower-left stubs), β chain rules, stabilisation.
  Remaining h2 gaps are mechanical → H2-rest launched (Sonnet, BallDetH2R*). Fable freed for the planar items (h1 east-time β-gluing,
  rigidity cores, HQuadMirror). HGReindex running.
- 2026-12-04: HGReindex (277746f): conditional on GBaseHat (quadrant planar fact; index-shift dictionary, class transfer at τ₁
  and region comparison proved). **Fable RIGID-CORE launched** (fresh agent: SegGeodCore, SegArcCore → slices_determined).
  H2-rest (Sonnet) running. Queued: GBaseHat, h1 east-time β-gluing, HQuadMirror, side determination (prop_1_8_v, G ⟂ H).
- 2026-12-04: usage limit paused H2-rest and RIGID-CORE before any files landed; both resumed via SendMessage. Disk 8.9 GB free.
- 2026-12-04: RIGID-CORE partial (c7ecb5e): SegArcCore/SegGeodCore over SliceGood3 alone are not provable (J1, outer-corner
  uniqueness, q 0 presence, common cuts are missing from the package) → restated over a stronger a.s. good set (internal, approved);
  arc core two-walk half proved given ArcFacts. **ArcFacts non-vacuity pending** (hard rule 3; not consumed by any anchor).
  Fable resumed: ae_arcFacts, SegGeodCoreOn, Good-parametric re-chain. H2-rest running.
- 2026-12-04: H2-rest partial (4633d78): `hatMap'_eq_ballOfSub_prime` (M̂' as flagged restriction), root data, abstract
  chain identification/reach; `restrPartIso_glue2w` (agreement only on the glued reach; internal). Resumed: real chain data, laws,
  a.s. assembly. Fable RIGID-CORE round 2 running.
- 2026-12-04: **h2 PROVED (a94e4c4)**: `h2_of_good` (Lemma 4.5 clause 2, pointwise; H2Good a.s.), `lemma45_of_glue_h1` (Lemma 4.5
  from h1 only; h2, h3 discharged). Same Sonnet worker now on h1 (east-time β-gluing + old part) → unconditional lemma45.
  Fable RIGID-CORE round 2 running (told of 2 name clashes).
- 2026-12-04: RIGID-CORE round 2 (e0ea135): **ae_arcFacts** (non-vacuity done), **segArcCoreOn_good4**, Good-parametric re-chain
  `slices_determined_of_coresOn`, P_m transport. Only SegGeodCoreOn remains for slices_determined (P_j transport, θ' = θ; colouring
  route; reusable for HQuadMirror and prop_1_8_v / G ⟂ H). Fable round 3 running. Sonnet on h1.
- 2026-12-04: h1 partial (0ecf699): east-time stub correspondence. h1 needs east-time β-gluing laws at the root vertex, flags
  incl. consumed UL edges, T.UL-chain identification + restrPartIso_glue for the old part. Sonnet resumed on its 5-step plan.
  Fable RIGID-CORE round 3 (SegGeodCoreOn) running.
- 2026-12-04: h1 step 1 (970555f): `hatMap'_eq_ballOfSub_primeE` (east-time flagged restriction). Old darts lie along β^L, so the
  orchestrator proposed a two-stage h1: (A) Old + M̂' along the finite consumed-UL interface (h3 machinery), then (B) that piece +
  M̂-left along β_n (h2 machinery; old darts only at the root). Sonnet resumed. Fable RIGID-CORE round 3 running.
- 2026-12-04: h1 analysis: two-stage plan partly holds — β_n has old darts at the root x and possibly at h = head(T.active) (if
  β(1) = λ'_0); Stage A needs a flagged glue constructor. Fresh Sonnet H1-pre launched (BallDetH1A*: flagged glue, β(1) case, east
  anchor + T.UL chain, Stage A). Root/h wrap redo queued for Fable after RIGID-CORE.
- 2026-12-04: H1-pre (190c0df): flagged glue constructor, T.UL chain + east anchor, `ballEq_glueA_of_root` (Stage A conditional
  on hall, hroot); β(1) = λ'_0 can occur at east times (face x y, x ≥ 1) → Stage B needs the wrap redo at x and at h. Resumed on
  hall, hroot, unconditional Stage A. Fable RIGID-CORE round 3 running.
- 2026-12-04: **slices_determined UNCONDITIONAL (4bf0e9c)** — Fable RIGID-CORE round 3: local antisymmetry at first divergence;
  reusable `geod_transport` / `prefix_core`. lemma_4_7 now needs only lemma45 (h1). **Fable H1B-F launched** (fresh: h1 Stage B →
  lemma45 → lemma_4_7 provider). Sonnet H1-pre on hall/hroot (Stage A).
- 2026-12-04: H1-pre round 2 (7bd94d7): h1 Stage A unconditional when β_n(1) = λ'_0 (stageA_det); `hall` holds only for
  T.UL ∖ {λ_n}; case β_n(1) ≠ λ'_0 open and the k ≥ 0 hdet clause flagged for re-examination (sent to Fable H1B-F to settle
  first). GBaseHat launched (Sonnet, Lemma412S*: quadrant face fact → unconditional HGReindex).
- 2026-12-04: GBaseHat worker: GBaseHat / **HGReindex FALSE** (quadrant cut vertices lie on both rays; frozen dual-connectivity
  LeftFacesHalf cannot cross the external corner at a pinch, so sliceG on quadrant walks loses faces). Orchestrator check: the
  frozen sliceH is the repaired barrier-difference region (contains pinch faces) — NO frozen defect; only the internal route via
  sliceG(Zhat …) is dead. New route: HTransport directly via colour/closed-curve region characterisations + mirror; G ⟂ H and
  prop_1_8_v via side determination (slices_determined, mirror at W.dual, prop_3_7). Rest-interface spike launched.
- 2026-12-04: **Fable H1B-F (663f40a): h1, unconditional lemma45, lemma_4_7 provider** (hdet k ≥ 0 true as stated; gluing
  order reversed via h2 on the shifted walk). **SEALED: lemma_4_7 (edc3cad), thm_1_7_i/ii (49fa98f), prop_1_8_i/ii** — 33 sealed,
  2 drafts (prop_1_8_v, lemma_4_12). AU-L47 batch audit next. Rest-interface spike (lemma_4_12, prop_1_8_v) running.
- 2026-12-04: AU-L47 PROVED (lemma_4_7, thm_1_7_i/ii, prop_1_8_i/ii: fidelity PASS, EXCESS 0; all Prop packages on the chains have a.s. lemmas). All 33 sealed theorems audited PROVED.
- 2026-12-04: rest interface (b915cf2; HTransport oracle 2385/2385, controls fail as expected). Shared item SideMirror (quadrant
  side classes mirror) closes prop_1_8_v and G ⟂ H; HTransport via colour characterisations (new SFM_H for the repaired sliceH).
  Launched: Sonnet S-1 (RestS1*: side-function lemmas, conditional lemma_4_12_final / prop_1_8_v_final) and Fable F-1
  (SideMirror*, HTransport*).
- 2026-12-04: **S-1 DONE (d1b2825)**: def SideMirror, side-function lemmas N1–N4, `lemma_4_12_final` [hT, hS], `prop_1_8_v_final` [hS],
  S4 `ae_qSide_quad_eq_planeSub`. Fable F-1 (SideMirror, HTransport) running. RESULTS.md draft launched (Sonnet).
- 2026-12-04: RESULTS.md draft committed (ea78a45; check_results OK, 33 declarations). Usage limit paused Fable F-1 (10 files on disk); resumed.
- 2026-12-04: **F-1 (Fable, 69b3c66): SideMirror and HTransport proved**; providers ad02c02; **ALL 35 THEOREM ANCHORS SEALED**
  (62d6ce5; gate ALL CHECKS PASSED, EXTERNALS OK 35, QUIVER SCAN OK). Manifest: 269 definitions + 35 theorems, all SEALED.
  AU-LAST audit running. Next (M11): RESULTS.md final, clean in-place rebuild of the committed tree (disk too tight for a second
  build tree: .lake/build 7.3 GB vs 8.4 GB free), gate + check_results, tag verified-full-build, final report.
- 2026-12-04: **AU-LAST PROVED** (prop_1_8_v: IndepFun of ℕ → ℤ processes, non-degenerate via prop_1_8_iv/thm_1_7_iv; lemma_4_12:
  sliceH matches Def 4.11 incl. pinch indices; all chains discharged; no DRAFT_SORRY in the manifest). **All 35 theorem anchors
  sealed and audited PROVED.** F-2 (ERRATA AUTO-23 text stale) fixed. F-1: pinch-configuration region check rests on R5b finite reviews.
- 2026-12-04: **M11 DONE — PROJECT COMPLETE.** RESULTS.md final (8b3c2d4; check_results OK, 35 declarations). Clean in-place
  rebuild of the committed tree (all 1436 modules from scratch, 21111 jobs, 458 s; packages reused by hard link): full gate ALL
  CHECKS PASSED (EXTERNALS OK 35, QUIVER SCAN OK). `review/FINAL-REPORT.md` (10dfe88). Tags all-sealed, verified-full-build.
- Queued: global review + verifier, linter gate; packets K1–K8 (Thm 2.5), instantiation of
  the generic walk results for `Step`/`Weights` (exists_unique_quadrantLaw, Lemmas 3.9–3.12), spike D (§4 BG25-pattern design).
