# Brief F0a — frozen-candidate definitions, part 1: steps, weights, finite maps, KMSW procedure, finite laws

You write the **exact final** definitions that the frozen statement surface needs for §§1–2 (finite objects), as one
untracked module probe `.lake/probes/surface/Carriers.lean`. These declarations will be reviewed by a fresh auditor,
shown verbatim to the author, and then frozen byte-for-byte, one declaration per file (`tools/freeze_from_probe.py`).
They are final code, not a sketch: every definition must mean the source object on its whole carrier (no fallback
branch with invented behaviour, no characterization used as a definition), be documented, and be stable enough that
no later proof needs to change it.

Design to implement: `review/plans/carriers.md` **Rev 2** (§§1–3, 5 finite part, 7 finite part, 9), with its audits
`review/audits/AU-carriers.md` and `review/audits/AU-carriers-2.md` (apply every fix that concerns your scope: F-items
and B-items), and the conventions of `review/source-audit/S1.md` ("Lean-relevant conventions") and `S2.md`
(P2, P9, P10, P12). Rulings and AUTO decisions: `ERRATA.md` (AUTO-1, AUTO-2, AUTO-7, AUTO-12 in particular).

## Scope (finite objects only; part 2 = infinite maps, local topology, conditioned walk, §4 objects)
- `Step`, `Step.vec`, `Step.swap` (dual), the range lemma is NOT part of the candidate (lemmas go to the test file).
- `Weights` (ω on ℕ+ × ℕ+, η, (1.3)–(1.5) as fields; S1-P1/AUTO-7), `Weights.c`, `Weights.nu : Measure Step` by
  (1.7)–(1.8), its `IsProbabilityMeasure` instance (PROVED inside the instance paragraph — no `sorry`), `Weights.dual`
  (2.12) with its fields proved, `nuDual` (2.13) if distinct; walk laws on `ℕ → Step` and `ℤ → Step`
  (`Measure.infinitePi`), increments and the walk Z = (L, R) with Z(0) = 0 (paper L711–712; one-sided and two-sided).
- Finite maps: the carrier (DLQG1 `DirectedMapWithMissing (Fin N)`), `DIso` (S1 convention 1; `DIso.outer` compares
  faces), the setoid with `iseqv` PROVED, `IsBipolar` (Def 1.1 + source/sink on the external face), face types and
  `faceCount` f_{a,b} (only on maps without missing edges, B4), `leftLen`/`rightLen`, size; class types `Mnlr n ℓ r`
  (M_{n,ℓ,r}), `MLR ℓ r` (M_{ℓ,r}), the universal class type `MAll` and the missing-edge class type `MapWM` (B5, Q5),
  all with `Countable`/`Finite` instances proved; `weightRep`/`weight` (0^0 = 1, S1-P2); `lawMn` (Def 1.3, (1.2)) and
  `lawMLR` (Def 2.17, (2.14)) as normalized sums of Diracs on the class types, with premise "positive total weight"
  handled WITHOUT a fallback (e.g. defined for every Ω as the normalized measure, with the normalization being a
  `ℝ≥0∞` quantity, and the theorem statements carrying `0 < C`; explain your choice).
- KMSW procedure (Def 2.3, AUTO-2): `ERec`, `KState`, `KState.init`, `stepEast`, `stepFace`, `step`, `runSteps`,
  `outerCycle`, `faceCycle`, `phi?`, `faceTypes`, `wf` (decidable well-formedness, B6), and the relational link to the
  abstract carrier `KIso`, `KReps`; the cone walks and events of Thm 2.5 and (2.3): `ConeWalk n ℓ r` (with the
  n = 1 / `n - 1` care of AU-carriers-2), `coneEvent` E(n, ℓ, r); E(r), τ_r of Lemma 2.18 (2.15).
- Finite paths and geodesics: the quiver of present directed edges of a finite map, `XDPKind` (LDP/SDP via DLQG1
  `ldp`/`sdp`), `IsXDPGeodesic`, `IsLeftmostGeodesic` / `IsRightmostGeodesic` (Def 2.16, source-to-sink in a bipolar
  map, S2-P9), sides `IsDartPath`, `IsSimplePath`, `FaceAdj`, `LeftFaces`, `RightFaces`, `IsRestriction`, `IsLeftPart`,
  `leftPart?`, `rightPart?` (with the corrected outer clause, AU-carriers-2 F-item), `geodLen?`; the classes M^L_{ℓ,h},
  M^R_{h,r}, M^h_{ℓ,r} of Lemma 2.19's proof are NOT needed (they are proof objects).
- Beads (Def 3.13) as a predicate on finite maps (the first bead itself is part 2).

## Format (required by `tools/freeze_from_probe.py`; read its docstring)
- `Carriers.lean` is a Lean module: `module`, `public import` lines (Mathlib + only DLQG1 modules listed in
  `BipolarBusemann/Infrastructure/DLQG1Imports.lean` + `BipolarBusemann.Infrastructure.Walk.*` if needed), a module
  docstring, `@[expose] public section`, `noncomputable section` only if needed, and ONE `namespace BipolarBusemann …
  end BipolarBusemann`.
- Every top-level declaration is one paragraph: docstring `/-- … -/` (required for every definition: which source object,
  with `paper.txt:Lx` locator), optional `open … in` / attribute lines, then the declaration. **No blank line inside a
  declaration; exactly one blank line between declarations.** No `variable`, no `section` inside the namespace, no
  `sorry`, no `theorem`/`lemma` declarations (a proof term needed for well-definedness stays inside its definition's or
  instance's paragraph).
- Names: check with grep that no name clashes with DLQG1 modules you import or Mathlib (hard rule 12).

## Validation (all must pass; report commands and outputs)
1. `cd ~/bipolar-busemann && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/surface/Carriers.lean`
   — no errors, no `sorry` (grep the file), no `axiom`.
2. A test file `.lake/probes/surface/CarriersTest.lean` = the candidate bytes + a tests section (generate it by
   concatenation so the tested bytes are exactly the candidate's) with `#eval` batteries printing, for all walks with
   ≤ 6 steps and coordinates ≤ 2 (and the Fig. 3 walk), the data needed for an oracle comparison; a script
   `.lake/probes/surface/check_oracle.py` (`python3 -I`) compares that output with `tools/ref/kmsw.py` (import it
   read-only): boundary lists, face types, `phi`, cone membership and (ℓ, r), Euler characteristic, `wf`. Also in the test
   file: the range lemma for `Step.vec`, `IsProbabilityMeasure` sanity, and a non-vacuity example `Weights` (triangulation
   weights ω_{1,2} = ω_{2,1} = 1) proving every field (hard rule 3).
3. `#print axioms` for every instance/definition with a proof term: only `propext`, `Classical.choice`, `Quot.sound`.

Ownership: ONLY files under `.lake/probes/surface/`. Hard rules `briefs/_hard_rules.md` apply (no tracked Lean files,
no commits, no subagents, no background processes). Report: the declaration list (name — source object — locator), the
validation outputs, every design deviation from carriers.md Rev 2 with the reason, and open questions.
Stop condition: candidate validated, or 4 hours of work (then report the exact state).
