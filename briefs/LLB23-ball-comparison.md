# Brief LL-B23: the window event, the deterministic ball comparison (Lemma DC), and the interior exhaustion

## Goal

This brief covers packets LL-B2 and LL-B3 of `review/plans/local-limit-design.md`. Read §2.2 and §2.3 in full, and §2.5
for how the assembly uses them. Read `review/source-audit/S2.md` P3 and P6 as well. These packets give the map side of
the second and third statements of Prop 2.11: on a high-probability window event, the radius-`r` ball around `λ_0` is a
function of the walk window. LL-B4 (committed: `Internal/LocalLimit/Window*`) gives the walk side.

## Existing material (read; do not edit)

- **LL-B1** (`Internal/Infinite/*`, just landed): `Emb`, `Emb.run`, `glue_mono`, `embed_run`, `Loc`,
  `Loc.phi_transport`, `Loc.orbit`, `Loc.intV`, `IntV` (a vertex off the outer cycle), `selTime_mono`, `selTime_embed`,
  `lamId_inj`, `present_is_lam`, `planeLim_eq_of_interior`.
- **K0–K4a** (`Internal/KMSW/*`): `Good`, `kmap`, `Good.vt_eq_iff`, `lemma_2_7_*`, `lemma_2_8`.
- **Walk theory** (`Infrastructure/Walk/Fluct/*`: `Recurrence`, oscillation; `Internal/Walk/*`): the four oscillation
  conditions (2.10) for the two-sided walk under `W.lawZ`. Check what is already proved (`ext:rw-oscillation`,
  `eq:2.10` in DEPGRAPH.md) and instantiate it.
- **Frozen**: `Frozen/Local/*` (`ballOfPlane`, `ballOfHalf`, `ballOfSub`, `IsBallAtSub`, `RFMapOn*`, `ballCls`,
  `LocalMap.ball`, `BallClass`) and `Frozen/Infinite/*` (`stage`, `endId`, `KSub`, `KSubDM`, `Vtx`, `Glue`, `HalfPlane`,
  `evLim`, `evLimBot`).

## Deliverables (names indicative; rule 12)

1. **Window event `G_{K,r}`.** For a window `p ∈ Step^{[−K+1, K]}`, take the stage `m_p := stage ξ (−K) (2K)` with
   `ξ|window = p`. `G_{K,r}(p)` says: every vertex at graph distance `≤ r` from the tail of `λ_0` is off the outer cycle
   of `m_p`. Distance counts all edges, missing ones included. Let `B(p)` be the radius-`r` ball class of `m_p` rooted at
   the tail dart of `λ_0`. Show that `G_{K,r}` and `B` depend only on the window, and that both are measurable
   (decidable on a countable set).
2. **(b) Ball from interior.** This is pure finite combinatorics. If every vertex of `Reach r` of `A` is interior in `A`,
   and `A ↪ A'` preserves `rot`/`edgeInv` on the darts at interior vertices, then the radius-`r` balls of `A` and `A'`
   agree. Prove it by induction on `r`. State it for the frozen `RFMapOn`/`ballCls` objects, or whatever carrier
   `ballOfSub`/`IsBallAtSub` use.
3. **Lemma DC (i), (ii), (iii).**
   - (i) For every `ξ` and every `a ≤ −K` with `a + k ≥ K`: `G_{K,r}(ξ|window)` implies that `stage ξ a k` rooted at
     `λ_0` has radius-`r` ball `B(ξ|window)`. Use the LL-B1 embedding plus 2.
   - (ii) Hence, on `G_{K,r}`, `ballOfPlane ξ 0` has radius-`r` ball equal to `B(ξ|window)`, with no almost-sure
     qualifier. Check how the frozen `ballOfPlane` takes its eventual limits.
   - (iii) The finite version. If `K ≤ j ≤ n−1−K` and `G_{K,r}` holds for the window of `ζ` around `j`, then the ball of
     `M_n = stage ζ 0 (n−1)` around `λ_j` equals `B(window)`. Here `M_n` is the cone map of Cor 2.6.
4. **(LL-B3) Interior exhaustion.**
   - On the oscillation event `Osc` (probability one), every vertex of `M_{−∞,∞}` has finite degree, and every vertex
     reachable from `λ_0^-` within distance `r` is interior in `stage ξ (−K) (2K)` for all `K ≥ K₀(ξ, r)`. The argument,
     design §2.3: a vertex lies on `UL`/`UR` only while unconsumed; `UL`, `UR` reset at the weak running minima of `L`,
     `R`; symmetrically for `LL`, `LR` as `a → −∞`; once interior, always interior by monotonicity, LL-B1 / Lemma 2.7.
   - Hence `P(G_{K,r}) → 1` as `K → ∞`.
   - Also `ballOfPlane ξ 0 ≠ none` a.s., so the plane law is a genuine probability measure on `LocalMap`.

## Before proving

Test 1–3 numerically first. The design's §9 reports 0 violations on several hundred comparisons. `tools/ref/locallimit.py`
is read-only; copy what you need into probes.

## Placement and validation

- New modules go in `BipolarBusemann/Internal/LocalLimit/Ball*.lean` and `Internal/LocalLimit/Exhaust*.lean`, at most 1500
  lines each, with module headers.
- Never import a DRAFT_SORRY anchor or any provider.
- Validation:
  - `lake build` per module;
  - `#print axioms` in a probe, deleted afterwards;
  - grep for forbidden constructs.
- Hard rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files `Internal/LocalLimit/{Ball,Exhaust}*.lean` and `.lake/probes/llb23/`. Another worker writes
`Internal/Quadrant/*` and `Internal/Anchors/prop_3_3.lean`.

## Stop condition and report

Stop when 1–4 are proved, or after 4 hours. If you must stop early, land 1–3 first.

Report:
- files and signatures;
- approach;
- commands and their outputs;
- axioms;
- which oscillation facts you used and where they came from.
