# Brief K4b — `glue` on Q-maps and the step relation `kmapQ (s.step t) ≅ glue (kmapQ s) t`

Goal: the forward half of packet K4 of `review/plans/thm25-design.md` (read §§2–4 and §§6–7; §3 defines `glue`), on top of
the Q layer K4a (`BipolarBusemann/Internal/KMSW/Q*.lean`: `QMap` = completed map `B` + `miss` + `UL UR LR LL`, `QIso` with
`refl/symm/trans`, `IsQ` (= oracle `q_markings`), `IsQ1`, `IsFinal`, `present`, `kmapQ s h`, `isQ_kmapQ_runSteps`,
`isFinal_kmapQ_cone`, `fsHyp_of_isQ`, `IsQ.chain_upper/lower`, `Good.vt_eq_iff`, `isSrc_iff`). Oracle:
`tools/ref/kmsw.py` (forward procedure) and `tools/ref/kmsw_inverse.py` (`peel`, `forward_rs`); frozen procedure:
`BipolarBusemann/Frozen/KMSW/KState_step.lean`, `KState_stepEast.lean`, `KState_stepFace.lean`, `KState_init.lean`.

Scope (one-sided, which is all Thm 2.5 needs): `Admissible M t := t = east ∨ (t = face x y ∧ x + 1 ≤ M.UL.length)` — i.e.
Def 2.3 cases (1)(a), (1)(b), (2)(a); case (2)(b) (new missing lower-left edges) is NOT needed: along a cone walk `L ≥ 0`, so
every step is admissible and `LL = []` throughout (state this as a lemma `admissible_of_cone_prefix` if it is cheap; K6 needs
it).

Deliverables (names indicative; rule 12):
1. Transport: `QIso.isQ : QIso M N → M.IsQ → N.IsQ`, and the same for `IsQ1`, `IsFinal`, `present`, list lengths.
2. `glue (M : QMap D) (t : Step) : QMap (GlueDart …)` on a dart type that adds the new darts to `D` (e.g. `D ⊕ Fin k` with `k`
   = 0 for (1)(a), 2 for (1)(b), `2 (y + 1)` for (2)(a)); exactly Def 2.3: (1)(a) make `UR[0]` present (`UL := UL ++ [UR[0]]`,
   `UR := UR.tail`, no new darts); (1)(b) attach a pendant edge at the top (`UR = []`); (2)(a) add the face with right run
   `UL[-(x+1):]` and left run `y` new missing edges plus the new active edge from the tail of `UL[-(x+1)]` to the old top,
   new lists as in the design (§3, inverse of peel case (c) with `m = 0`). Define `glue` on any `M`, the lemmas assume
   `IsQ M` and `Admissible M t`.
3. `glue_congr : QIso M N → QIso (glue M t) (glue N t)` (and `Admissible` is invariant under `QIso`).
4. **The step relation** `kmapQ_step (h : Good s) (ht : Admissible (kmapQ s h) t) : Nonempty (QIso (kmapQ (s.step t) (h.step t))
   (glue (kmapQ s h) t))` — the darts of `s.step t` are those of `s` plus the new edges appended by the step (check the
   frozen `stepEast`/`stepFace` for the edge ids), so the bijection is `Fin (2|E'|) ≃ Fin (2|E|) ⊕ Fin k`.
5. `glue_isQ : M.IsQ → Admissible M t → (glue M t).IsQ` and `IsQ1` preserved, `present (glue M t) = present M + 1`. If the
   abstract proof is long, first land the corollary for `kmapQ` images (immediate from 1, 4 and I9) and report.
6. Small: `isBipolar_of_isFinal` — for `M : QMap (Fin N)` with `IsFinal M`, `IsBipolar M.B` (frozen `IsBipolar`), with
   `leftLen M.B = |UL|`, `rightLen M.B = |LR|` (K4a's notes: source/sink outer from `IsQ.source/sink`, `outer_mem`, the outer
   cycle clause; K2's `outer_shape` gives the lengths).

Test statements first on random walks if useful (`.lake/probes/k4b/`; the oracle's `forward_rs`, `peel` show the list
surgery). Placement: new modules `BipolarBusemann/Internal/KMSW/Glue*.lean` (e.g. `Glue.lean`, `GlueIso.lean`, `GlueStep*.lean`,
`GlueIsQ*.lean`), ≤ 1500 lines each, module headers. Do not edit existing files (add small lemmas in your own files). Never
import `Frozen/Anchors/*` or `Internal/Anchors/*`. Validation: `lake build` per module; `#print axioms` (probe, deleted);
grep for forbidden constructs. Hard rules `briefs/_hard_rules.md`. Ownership: ONLY new files
`BipolarBusemann/Internal/KMSW/Glue*.lean` (the existing `Geo*.lean` files are not yours) and `.lake/probes/k4b/`. Another agent works on `graph/`.
Stop condition: deliverables 1–4 and 6 proved (5 if possible), or 4 hours; partial landings with exact status are useful.
Report: files, signatures, approach, commands + outputs, axioms, deviations from the design, notes for K5 (peel).
