# Brief K0 — KMSW procedure: list-level invariants (wf_step, Lemma 2.7 (1),(2),(4), Lemma 2.8)

Goal: the first proof packet on the frozen surface (tag `surface-v1`): packet K0 of `review/plans/thm25-design.md`
(read its §§1–3 and the K0 row of the packet table). Prove, about the FROZEN definitions `BipolarBusemann.KState`,
`KState.init`, `KState.step`, `KState.stepEast`, `KState.stepFace`, `runSteps`, `KState.wf`, `KState.edge`,
`KState.active`, and `stage`/`stageN` (files under `BipolarBusemann/Frozen/KMSW/` and `Frozen/Infinite/`):
1. **wf_step** (invariant I1 of `review/audits/AU-M1-defs.md`): `KState.wf s → KState.wf (s.step t)` for every step t, and
   `KState.wf (runSteps w)` for every word w (from `wf_init`). Consequently the `getD`/`headD` defaults of `step`, `edge`,
   `active`, `stepFace` are never used on reachable states: state and prove the "no default" lemmas the design lists.
2. **Lemma 2.7 (1), (2), (4)** (paper.txt L786–812; formulas from the PDF p. 14) for the stage maps of a walk: the four
   boundary-list lengths (2.7) in terms of the walk's running minima; monotonicity of the lower-left and lower-right lists
   in b (they only grow by appending, with the same ids); every vertex on the lower-left (upper-right) boundary has no
   incoming (outgoing) present edge in the stage map (state (4) at list level through the edge records' tail/head ids
   and `present`/missing flags, as the design suggests; no planar-map structure needed).
3. **Lemma 2.8** (L816–840): for s ≤ t, the active edges λ_s, λ_t have the same tail (head) iff L(s) = L(t) = min_{[s,t]} L
   (resp. R(s) = R(t) = min_{[s,t]} R) — for the stage family of ONE run (the design's `stage ξ a (b − a)` shift lemma).
Lemma 2.7(3) (decreasing in a) is NOT in scope (design Q-B: separate packet).
Placement: `BipolarBusemann/Internal/KMSW/*.lean` (new; ≤ 1500 lines each; module headers; you may `public import` frozen
definition files — they are SEALED definitions — but NEVER a file under `Frozen/Anchors/` or `Internal/Anchors/`).
Name the main theorems so they can be cited by graph node: e.g. `wf_runSteps`, `lemma_2_7_lengths`, `lemma_2_7_mono`,
`lemma_2_7_sources_sinks`, `lemma_2_8`.
Test: before proving, `#eval`-check each statement on random walks (a probe in `.lake/probes/k0/`), and cross-check against
`tools/ref/kmsw.py` (`python3 -I`) where useful.
Validation: `lake build` of each new module; `#print axioms` of the main theorems (probe; delete it); grep forbidden
constructs. Hard rules `briefs/_hard_rules.md` (in particular rule 4: never import a DRAFT_SORRY anchor or its provider).
Ownership: ONLY new files under `BipolarBusemann/Internal/KMSW/` and `.lake/probes/k0/`. Another worker writes
`graph/packets/`; do not touch it.
Stop condition: 1–3 proved, or 4 hours — then report exactly what is proved and the obstruction (partial landings are useful).
Report: files, exact signatures, approach, commands + outputs, axioms.
