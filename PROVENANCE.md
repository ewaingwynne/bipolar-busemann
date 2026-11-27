# Provenance of vendored and copied code

| File | Origin | Changes | Licence |
|---|---|---|---|
| `BipolarBusemann/Infrastructure/Walk/IIDShift.lean` | `~/directed-distance-ust` (author's BGW26a formalization, private repo `ewaingwynne/directed-distance-ust`) `DirectedUST/Infrastructure/Walk/IIDShift.lean` @ 49cf5c9 | namespace/module path `DirectedUST.Infrastructure.Walk` → `BipolarBusemann.Infrastructure.Walk`; header | author's own code |
| `BipolarBusemann/Infrastructure/Walk/StrongMarkov.lean` | same project, `DirectedUST/Infrastructure/Walk/StrongMarkov.lean` @ 49cf5c9 | same | author's own code |
| `BipolarBusemann/Internal/CutGlue/SeparationCover.lean` | structure follows DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b) `DirectedDistances/PlanarMap/PlanarPathCut*.lean`: `pathCutLeftStep`/`pathCutRightStep` closures and the `pathCut_darts_cover` argument | rewritten from scratch on the general-face carrier (no code copied); attribution in the module docstring (AUTO-21) | Apache-2.0 (DLQG1) |
| `BipolarBusemann/Internal/CutGlue/SeamAcyclic.lean` (`seam_reach_lifts`) | DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b) `DirectedDistances/PlanarMap/PlanarPathGlueBasePackage.lean` | copied verbatim, made non-private; the face-permutation glue idea of `PlanarPathGlue` followed with new code (AUTO-21) | Apache-2.0 (DLQG1) |

DLQG1 (Apache-2.0) is a Lake dependency; no code copied from it so far (one structural adaptation above). Any copied DLQG1 lemma gets an
attribution header naming the source file and commit 5c4602b, and a row here.
