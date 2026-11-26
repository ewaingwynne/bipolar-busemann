# Brief SA — design spike A: Lean carriers for maps, the KMSW procedure, infinite maps, local topology

Goal: a Lean-oriented carrier design `review/plans/carriers.md`, with the key definitions elaborated in untracked probes,
fixing how every object of the paper's statements is represented, so that the frozen anchors (PLAN.md §6) can be written.
Carriers must mean the source objects on their whole public domain (no fallback branches, no promised-later
characterizations; see `~/.claude/skills/lean-orchestrator/SKILL.md` "Admit definitions by their mathematics").

Ownership (the only files you may create/edit):
- `review/plans/carriers.md`
- untracked Lean probes under `.lake/probes/spikeA/` (delete at the end; keep the final probe text inside carriers.md
  as code blocks)

Read first: `CLAUDE.md`, `PLAN.md` §§2, 3, 5, 6, `ERRATA.md`, `review/source-audit/S1.md` (especially P3–P6, P9, Q2,
"Lean-relevant conventions"), `review/M0-survey-maps.md`, `tools/ref/kmsw.py` (the reference model of Def 2.3 — your Lean
state machine should match it step for step), paper.txt §§1–2 and §4.1 (L80–1300, L2082–2296), and for patterns the DLQG1
files named in survey A: `~/ext-src/dlqg1/DirectedDistances/PlanarMap/CombinatorialMap.lean`, `MirrorMap.lean`,
`FiniteBipolarBoundary.lean`, `GeneralEndpointGeodesic.lean`, `BipolarBoundaryBaseIso.lean`, `KMSWMapIsoClass.lean`,
`KMSW/BoundaryDynamics.lean`, `KMSW/StageRotation.lean`, `KMSW/KMSWWholePlaneColimit.lean`,
`Probability/BSLocalCriterion.lean`, `Probability/BSLocalCylinderMeasurable.lean`. DLQG1 modules we may import are listed
in `BipolarBusemann/Infrastructure/DLQG1Imports.lean`; prefer importing them over re-inventing.

Design questions (answer each with a concrete Lean declaration sketch, elaborated in a probe where it matters):
1. **Weights and steps.** `Weights` structure (ω : ℕ → ℕ → ℝ≥0 or on ℕ+ × ℕ+, η, (1.3)–(1.5)); I as a type; ν as a
   `Measure`/`PMF` on I; Ω*, ν* (2.12)–(2.13); walk laws on `ℕ → I`, `ℤ → I` (`Measure.infinitePi`), Z = partial sums.
2. **Finite maps.** Abstract finite directed planar maps with missing edges (Def 2.1), the four boundaries (Def 2.2),
   bipolar (Def 1.1), face types (a,b) and counts f_{a,b}, size, left/right boundary lengths; the isomorphism notion
   (S1 convention 1: unrooted, orientation-preserving, external face marked) and the countable class types
   M_{n,ℓ,r}, M_{ℓ,r}. Can DLQG1's `DirectedMapWithMissing` / `BipolarMapWithBoundaryBase` carry this (survey A says
   they are face-degree free but lack isomorphism classes and face-type statistics)? Decide: import and extend, or own.
   Def 1.3 and Def 2.17 laws as measures on the class types (with ⊤ σ-algebra).
3. **KMSW procedure (Def 2.3)** for general steps with the S1-P4 reading: state record (active edge, four boundary
   lists, faces with left/right boundary edge lists, missing flags, reference orientation), the step function, and the
   map read off the state (darts, rotation). How planarity (Euler characteristic) and acyclicity will be proved by
   induction (sketch only). Edge labels: non-missing λ_j has label j (S1 convention 9).
4. **Infinite maps (Def 2.9, §2.2 conventions L947–956).** Walk-built M_{a,b} for −∞ ≤ a ≤ b ≤ ∞ from Z : ℤ → ℤ×ℤ;
   edges λ_n indexed by ℤ; vertices and rotation as stabilized finite data. Pick a representation that makes
   "leftmost/rightmost directed path from v to ∞ / from −∞ to v" (L316–333), β_n^L, β_n^R, β_n (4.1), x_k (L372), y_k, z_k,
   M_{0,∞} (Def 1.4, also via Lemma 2.13), M̂_{n,∞}, M̂′_{n,∞} (L2148–2168) definable for EVERY walk (pointwise), with
   good behaviour a.s. Compare with DLQG1's colimit (`WholePlaneEdge W` quotient + rotation hypothesis) and say why
   your choice is simpler.
5. **Left/right of a path** without the Jordan curve theorem: combinatorial definition of the submap weakly left/right
   of a simple directed (bi-infinite or boundary-to-boundary) path, and how M^L, M^R (Lemma 2.19), M̊^{L,q}, M̊^{R,q}
   (Lemma 4.5), G_k (Def 4.6), H_k (Def 4.11) are defined from it. State which basic lemmas each later proof needs.
6. **Map-valued random variables, laws, independence, local topology.** Countable class types for finite maps; for
   infinite rooted maps a space of rooted locally finite map classes with the ball-class topology/σ-algebra from DLQG1
   `localClassTopology b`; ball classes (radius-r balls with missing-edge info and orientation) and the compatibility
   hypothesis of `tendsto_iff_localCylinder`; the mirror (inverse rotation; DLQG1 `MirrorMap`). Exactly how Prop 2.11
   (convergence of the uniformly rooted M_{n_k}), Lemma 2.14 (φ(M_{−∞,∞}) has the law of M*_{−∞,∞}), Prop 3.7,
   Prop 4.1 (independence of M̂ and M̂′, law of M̂ = quadrant map law), Lemmas 4.5/4.7 would be stated on these types.
7. **Paths, distances, geodesics.** Quiver of present directed edges; LDP/SDP via DLQG1 `ldp`/`sdp` (S1-P5: LDP may be
   +∞); Def 2.16 (finite leftmost/rightmost XDP geodesic), Def 3.5 (infinite), the Busemann predicate of Def 1.5
   (deterministic, S1-P6; finiteness required), and how Thm 1.6 / 1.7 / Prop 1.8 will be stated (Thm 1.7: for every
   measurable X that a.s. satisfies the predicate).
8. **Quadrant map** (Def 3.1): the map built from the walk Ẑ under P̂ (law constructed in spike B; here only the
   carrier: infinite KMSW of a one-sided walk `ℕ → ℤ×ℤ`), cut vertices (Def 3.2), beads (Def 3.13), first bead D.

For each object give: Lean name, type, defining body (or construction outline), which paper item it serves, whether it
will be frozen (definition anchor) or internal, and the characterization lemmas needed. Elaborate in probes at least:
the `Weights` structure and ν, the finite-map carrier and its isomorphism/class type with face-type counts, the KMSW
state record and step function (one full step function for general (−x,y)), the infinite edge/vertex representation,
and the ball-class space instance chain with DLQG1's criterion. Run probes with
`cd ~/bipolar-busemann && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/spikeA/<F>.lean`.

Deliverable `review/plans/carriers.md` (≤ 800 lines): decisions with reasons, declaration sketches, probe results
(commands + outputs), the list of definition anchors proposed for freezing, open questions for the orchestrator, and
risks (especially planar side-of-path lemmas and the infinite-map representation).

Stop condition: design written, or 4 hours of work. No tracked Lean files. Hard rules (`briefs/_hard_rules.md`) apply.
