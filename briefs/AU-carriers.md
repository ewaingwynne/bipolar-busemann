# Brief AU-carriers — independent refute-first audit of the carrier design

Goal: an independent audit of `review/plans/carriers.md` (spike A), deciding for each design decision D1–D10 and each
open question Q1–Q8 (its §11) ACCEPT / ACCEPT-WITH-FIX / REJECT, before any definition is frozen. You did not write the
design; try to refute it. The standard (`~/.claude/skills/lean-orchestrator/SKILL.md`, "Admit definitions by their
mathematics"): a definition must mean the source object on its whole public carrier — no fallback/default branches, no
valid-locus-only semantics, no arbitrary witness choices, no over-broad carriers with invented behaviour, no
characterization promised for later.

Ownership (the only files you may create/edit):
- `review/audits/AU-carriers.md` (report)
- untracked Lean probes under `.lake/probes/auC/` (delete at the end; keep decisive probe text in the report)

Read: `CLAUDE.md`, `PLAN.md` §6, `ERRATA.md` (all findings so far), `review/source-audit/S1.md` (conventions!),
`S2.md` (P2, P3, P9, P10, Q1), `S3.md` (P3, P5, P11), `review/plans/carriers.md` (whole), `tools/ref/kmsw.py` and
`tools/ref/geodesic.py` (the reference models; the Lean state machine must agree with kmsw.py), the DLQG1 sources the
design imports (`~/ext-src/dlqg1/DirectedDistances/PlanarMap/CombinatorialMap.lean`, `MirrorMap.lean`,
`GeneralEndpointGeodesic.lean`, `DirectedPath/LongestDistance.lean`, `Probability/BSLocalCriterion.lean`,
`BSLocalCylinderMeasurable.lean`), and the paper (PDF pages 4–24, 33–37 via the Read tool on `source/busemann.pdf`).

Check in particular:
1. **Semantics.** For every proposed definition anchor (carriers.md §9): does it mean the paper's object for EVERY input
   (every step sequence, every finite map)? Examples to scrutinize: `evLim` (is `Classical.choose` from an eventual-
   value existence legitimate, i.e. is the eventual value unique?); `Glue`/`Vtx` (is the equivalence closure the paper's
   vertex identification of Def 2.9, including identifications that appear only for earlier start times, S2-P2?);
   `xk`/`xWest` (paper L372–378 and S1-P8: vertices without outgoing edges skipped); `HalfPlane` (do its arrows include
   exactly the non-missing edges of M_{a,∞}; is a vertex with no edge representable and harmless?); leftmost/rightmost
   outgoing via the rotation (S1-Q2); `LeftFaces`/`RightFaces` (do they give the paper's "weakly left/right of P"
   including vertices and edges on P, for finite bipolar maps with P source-to-sink, and in the infinite cases?);
   `IsRestriction` (does a relational definition of M^L make "the class of M^L" a function of M?); `Mnlr` (darts
   `Fin (2n)`: does every bipolar map with n edges have exactly 2n darts; how are maps with missing edges (G_k, H_k)
   handled, Q5); `weightRep` (0^0 = 1, S1-P2) and `lawMn`/`lawMLR` (the premise of positive total weight, S2-P10);
   `LocalMap` and `BallClass` (radius convention Q6; do ball classes record orientation, missing flags and the root
   dart; is `LocalMap` the BS space for the maps that occur; is `none` handled without fallback semantics);
   `IsBusemann`/`BusemannExists` (S1-P5/P6: finiteness, U : K → ℤ, uniqueness, "for all admissible sequences").
2. **DLQG1 carrier fit.** `DirectedMapWithMissing` conventions (`tail`, `missing`, `outer`, `IsOuter`, `faceSucc =
   rot⁻¹ * edgeInv` or as defined) versus S1's dart conventions (φ = next dart of the face on the left). Is the
   orientation/face convention consistent with "face type (a,b) = (left, right) boundary lengths" and with `mirror`
   swapping (a,b) ↔ (b,a)? Elaborate a probe that builds the KMSW map of a small walk (e.g. the Fig. 3 walk) and checks
   faceType counts with `decide`/`#eval` if feasible.
3. **Module system.** The spike's probes were plain files. Re-elaborate the core definitions (Step, Weights + ν, the
   finite-map iso/class type, KState + step, stage/HalfPlane/Glue/Vtx/evLim, LocalMap with DLQG1's criterion, the
   Busemann predicate) as `module` files with `public import`, `@[expose] public section`, in `.lake/probes/auC/`, and
   report any failure (instances such as `MeasurableSpace Step := ⊤`, `Countable` derivations, `noncomputable`).
   Run with `cd ~/bipolar-busemann && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean <file>`.
4. **Downstream usability.** For Thm 2.5, Cor 2.6, Lemma 2.19, Prop 2.11, Lemma 2.14, Prop 3.7, Prop 4.1, Thm 1.6–1.7,
   Prop 1.8: can each statement be written on these carriers without extra hypotheses? List any statement that would need
   an added premise or a non-literal reading.

Report (`review/audits/AU-carriers.md`): a verdict table (D1–D10, Q1–Q8, and each definition anchor of §9 that you
examined), findings with evidence (probe text + output), required fixes, and residual risks. Verdict ACCEPT only if you
re-derived the semantics yourself.
Stop condition: report done, or 3 hours of work. No tracked Lean files. Hard rules (`briefs/_hard_rules.md`) apply.
