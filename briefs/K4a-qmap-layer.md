# Brief K4a — the marked-map layer Q for Thm 2.5 (QMap, QIso, IsQ, kmapQ, I9)

Goal: the part of packets K1/K4 of `review/plans/thm25-design.md` that K1K3 did not build: the marked map of a KMSW state and
the intrinsic class Q (design §2, invariant I9 of §4), so that the peel/glue packets (K4b, K5) can run over abstract marked
maps. Read design §§2–5 and §7 first, then the oracle definition of Q: `tools/ref/kmsw_inverse.py` (`RS`, `q_markings`,
`outer_cycle`, `peel`, test T5) — **the oracle's `q_markings` is the reference definition of Q; the Lean `IsQ` must say the
same thing.**

Existing material you build on (read the signatures; do not edit these files):
- K0/K1K3 `BipolarBusemann/Internal/KMSW/*`: `KState.Inv`, `Good`, `good_runSteps`, `kmapCM s h`, `kmap s h :
  DirectedMapWithMissing (Fin (2 * s.E.length))`, `kmap_isPlanar`, `kmap_isAcyclic` (present edges), `kmap_isOuter_iff`,
  `kmap_missing_iff` (missing = UR ∪ LL), `kmap_faceSucc`, Lemma 2.7 (`lemma_2_7_lengths`, `lemma_2_7_mono`,
  `lemma_2_7_sources`, `lemma_2_7_sinks` — (P3) is Lemma 2.7(4) read in the completed map), local step lemmas (`KMapStep`).
- K2 `BipolarBusemann/Internal/Maps/{CycleChanges,FaceShape,FaceShapeRep,FaceShapeCor}`: `FSHyp`, `face_shape`,
  `vertex_shape`, `outer_shape_gen`, corollaries, all generic over the dart type `D`.
- Frozen definitions `BipolarBusemann/Frozen/KMSW/*`, `Frozen/Maps/*` (`IsBipolar`, `Rep`, `DIso`, `KIso`, `KReps`).

Recommended representation (deviation from design §2, allowed and preferred): a marked map is the **completed** map
`B : DirectedMapWithMissing D` with **no** missing edges and `tail` = the reference orientation (missing edges of the state
are oriented by their reference orientation, as in the oracle where `fwd d := d even` for every edge), together with a
predicate/finset `miss` of missing edges and the four lists `UL UR LR LL : List D` (each edge listed by its forward dart).
Then K2's `FSHyp`/FS apply verbatim to `B`. If you find a strong reason to use design §2's bare structure instead, say why.

Deliverables (names indicative; check rule 12 for clashes):
1. `QMap D`, `QIso M N` (dart bijection commuting with α, φ, tail, miss and mapping the four lists elementwise), with `refl`,
   `symm`, `trans`.
2. `QMap.IsQ` = the oracle's Q, two-sided: `B` connected, χ = 2, acyclic (completed map, missing edges included), unique
   source `u` and sink `tp`, both on the outer face; outer face = `UL ++ UR ++ (LR.reverse.map α) ++ (LL.reverse.map α)` as
   one φ-cycle; `UL ≠ []`, `LR ≠ []`; `UL ++ UR` and `LL ++ LR` are the two directed boundary paths from `u` to `tp`; the
   four lists are pairwise disjoint as edge sets and `Nodup`; `miss` = edges of `UR ∪ LL`; (P3) every vertex of the UR path
   other than `tp` has exactly one outgoing edge in `B`, every vertex of the LL path other than `u` has exactly one incoming
   edge in `B`. Also `IsQ1 := IsQ ∧ LL = []`, `IsFinal := IsQ ∧ UR = [] ∧ LL = []`, `present`. State the satisfiability
   lemma (rule 3) as `isQ_kmapQ_init`.
3. `kmapQ s h : QMap (Fin (2 * s.E.length))` for `h : Good s` (same `α`, `φ` as `kmapCM`; tail d := d even; miss from `E`;
   lists from the state), with `kmapQ_toCM : (kmapQ s h).B.toCombinatorialMap = kmapCM s h` (or the equivalent) and the
   relation to K1K3's `kmap` (same map, missing edges forgotten).
4. **I9**: `isQ_kmapQ_runSteps (w : List Step) : (kmapQ (runSteps w) _).IsQ` and the cone corollary
   `isFinal_kmapQ_cone` (for `w : ConeWalk n ℓ r`: `IsFinal`, `|UL| = ℓ`, `|LR| = r`, `|E| = n`), via I7/I11 (`lemma_2_7_*`).
   Prove I9 directly by induction over `KState.step` using K0/K1K3 list invariants and the local step lemmas (the design's
   alternative route through `glue` is NOT required here). The new content is: acyclicity of the completed map (missing
   edges included), the pole/outer-path structure, disjointness, and (P3).
5. `fsHyp_of_isQ : M.IsQ → FSHyp M.B` (so K2 applies to every Q-map).

Test statements first on random walks (`#eval` probes in `.lake/probes/k4a/`; cross-check with `tools/ref/kmsw.py` /
`kmsw_inverse.py`) before proving. Placement: new modules under `BipolarBusemann/Internal/KMSW/Q*.lean` (e.g. `QMap.lean`,
`QIso.lean`, `QInv*.lean`), ≤ 1500 lines each, module headers. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`.
Validation: `lake build` per module; `#print axioms` (probe, deleted); grep for forbidden constructs. Hard rules
`briefs/_hard_rules.md` (repeat them to yourself; they bind you). Ownership: ONLY new files `BipolarBusemann/Internal/KMSW/Q*.lean`
and `.lake/probes/k4a/`. Another agent works on `graph/`.
Stop condition: deliverables 1–5 proved, or 4 hours (partial landings with exact status are useful: then 1–3 + as much of 4
as possible). Report: files, signatures, approach, commands + outputs, axioms, deviations from the design, and what K4b
(glue/peel) should know.
