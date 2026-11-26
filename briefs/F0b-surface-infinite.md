# Brief F0b — frozen-candidate definitions, part 2: infinite maps, local topology, conditioned walk, §§3–4 objects

You APPEND the exact final definitions for the infinite objects to the statement-surface candidate
`.lake/probes/surface/Carriers.lean` (part 1 = the 97 declarations already there, written by F0a, validated against
`tools/ref/kmsw.py` on 1,111,111 walks; a snapshot is `Carriers.part1.lean`). These declarations will be reviewed by a
fresh auditor, shown verbatim to the author, and frozen byte-for-byte (`tools/freeze_from_probe.py`; same one-paragraph
format as part 1 — read the file's existing style and the brief `briefs/F0a-surface-finite.md` §"Format", which applies
verbatim). Final code: every definition means the source object on its whole carrier (no fallback branch with invented
behaviour, no characterization used as a definition), documented with a `paper.txt:Lx` locator.

Do NOT change part-1 declarations, except to fix a genuine error — then report it explicitly (diff against
`Carriers.part1.lean`). You may add instances to `Step` (`Countable`, `MeasurableSingletonClass`, …).

Design: `review/plans/carriers.md` Rev 2 §§4–8 with `review/audits/AU-carriers.md` and `AU-carriers-2.md` (apply every
fix in your scope: `ofRooted` total, `localOfRel` with uniqueness, `leftOutHalf` guard `a ≤ j`, the corrected leftmost/
rightmost rule with the outer-corner clause, B2 `xWest` via `Nat.count`, no `lawOfPartial`); `ERRATA.md` (AUTO-3, AUTO-5,
AUTO-6, AUTO-8, AUTO-9); `review/source-audit/S3.md` (P3, P5, P11) and `S4.md` (P1, P2, P5, P6 and the root/flag
conventions for M̂′, G_k, H_k); `review/plans/fluctuation-design.md` §§2–3 (ladder process, U, the h-transform).

## Scope
- Stages and infinite maps (Def 2.9, L847–876, L947–969): `stage`/`stageN` (one- and two-sided step sequences), ids,
  `HalfPlane` quiver (M_{a,∞}), `Glue`, `Vtx` quiver (M_{−∞,∞}), `evLim`, `evLimBot`, boundary entries, x_k (k ∈ ℤ, L372,
  Option-valued, B2), the leftmost/rightmost outgoing edge in M_{a,∞} and in M_{−∞,∞} (L316–333; S1-Q2), leftmost/rightmost
  paths from a vertex to ∞ and from −∞ to a vertex, β_n^L, β_n^R (L957–963), β_n (4.1), y_k, z_k (L437–444), faces of the
  whole-plane map (`faceLeftOf`, `faceRightOf`) and the infinite sides `LeftFacesPlane`/`RightFacesPlane`.
- Local topology (AUTO-6, AUTO-9): `RFMapOn`/`RFMap`, `RFIso` (equivalence proved), `rfSetoid`, `BallClass` (+ `Countable`),
  `RestrictRel`, `LocalMap` (with its `TopologicalSpace := localClassTopology …`, `borel`, `BorelSpace` instances — compat
  as an instance-free fact; note `LocalMap.compat` is a theorem and may NOT appear as a top-level `theorem`: inline it where
  an instance or definition needs it, or leave DLQG1's criterion to the statements), the stub-ball extraction relations and
  `Option LocalMap` extractions rooted at the tail dart (`ballOfHalf`, `ballOfPlane`, `LocalMap.ofRooted` total for finite
  rooted maps), `LocalMap.mirror`, and the uniformly-edge-rooted law of a finite class (for Prop 2.11) IF it can be defined
  without fallback; otherwise say how Prop 2.11 will express it.
- Conditioned walk (§3.1): the strict descending ladder process (3.1) of the first coordinate of a step sequence `ℕ → Step`,
  the renewal function U (3.2) (ℝ≥0∞-valued, from `Weights.lawN`), the h-transform as a literal predicate on laws of step
  sequences: `IsQuadrantLaw W x μ` ⇔ for every n and every step word w of length n,
  μ{first n steps = w} = (Π ν(w_i)) · U(x + L_w(n)) / U(x) · 1{x + L_w(j) ≥ 0 ∀ j ≤ n} — (3.3)/(3.4), started at (x, y);
  (the law itself is NOT defined: theorem anchors quantify over μ with `IsQuadrantLaw W 0 μ`, and an existence-and-uniqueness
  anchor makes it non-vacuous — explain any alternative you find better); events A_n, B_n (3.5) on step sequences.
- Quadrant map (Def 3.1) = one-sided stage of the step sequence; its left/right boundaries from the eventual lists (S3-P5);
  cut vertices (Def 3.2); the first bead D (L1923–1931) as an `Option` class value; λ̂_n.
- §4 objects: M̂_{n,∞}, M̂′_{n,∞} (L2104–2170; root/flag conventions per S4), τ_k (4.2), q-most infinite XDP geodesics from a
  vertex (Def 3.5; leftmost/rightmost; `Option`-valued via uniqueness, no default), P^q_{x_k}, θ_k, θ_k^− (4.4) as smallest
  numbers (Option), slices G^q_k (Def 4.6) and H^q_k (Def 4.11) as `Option` values of the missing-edge class type `MapWM`,
  M̊^{L,q}_{x_k,∞}, M̊^{R,q}_{x_k,∞} (Lemma 4.5) as `Option LocalMap`, the Busemann predicate (Def 1.5: `XDPKind.fin?`,
  `Admissible`, `IsBusemann`, `BusemannExists` with U : K → ℤ, AUTO-5), and `Thm16`-style helpers only if they are
  definitions the statements need.

## Validation (report commands + outputs)
1. `lake env lean .lake/probes/surface/Carriers.lean` clean; no `sorry`/`axiom`/forbidden constructs; `#print axioms` for
   every declaration with a proof term ⊆ {propext, Classical.choice, Quot.sound}.
2. Extend the test harness (`mktest.sh`, a new tests file) with `#eval` checks of the infinite-map layer on long random
   finite windows against `tools/ref/kmsw.py`, `quadrant.py` (leftmost/rightmost edges at every vertex, x_k, cut vertices,
   first-bead criterion, τ_k = first hitting of −k by R for k ≥ 0 and τ_{−k} = T_k — Lemma 4.3 on finite windows), and a
   decidable check that `IsQuadrantLaw`'s right-hand side sums to 1 over words of length n ≤ 4 for the triangulation weights
   (U(x) = x+1 there) — this checks the transcription of (3.4).
3. The one-paragraph format: run the freeze tool's `blocks()` on the file (import it from `tools/freeze_from_probe.py` with
   `python3 -I`) and report the declaration count.

Ownership: ONLY files under `.lake/probes/surface/`. Hard rules `briefs/_hard_rules.md` (no tracked Lean files, no commits, no
subagents, no background processes; use `timeout`). Another worker is writing `review/plans/local-limit-design.md`,
`tools/ref/locallimit.py`, `.lake/probes/spikeC/`; do not touch them.
Report: the new declaration list (name — source object — locator), validation outputs, deviations from carriers.md Rev 2
with reasons, any part-1 change (diff), open questions. Stop condition: validated, or 4 hours of work.
