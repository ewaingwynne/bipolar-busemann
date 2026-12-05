# Final report: formalization of Borga–Gwynne–Wang, *Busemann functions for directed distances in bipolar-oriented planar maps*

Date: 2026-12-04. Repository: `ewaingwynne/bipolar-busemann` (private). Summary table: `RESULTS.md`.

## Outcome

* **All 35 theorem anchors are sealed and proved.** The anchors are:
  - §1: Thm 1.6; Thm 1.7 (i)–(iv); Prop 1.8 (existence along `y_k` and `z_k`, (i)–(v), the law of `Y_{-1}`);
  - §2: Thm 2.5, Cor 2.6, Prop 2.11 (three parts), Lemmas 2.13 (two), 2.14, 2.15 (two), 2.18, 2.19 (two);
  - §3: the quadrant law, Prop 3.3, Lemmas 3.6, 3.11, 3.14, Prop 3.7;
  - §4: Prop 4.1, Lemmas 4.7 and 4.12.

  The 269 frozen definitions they use are sealed as well. Every intermediate lemma of the paper is a proved internal lemma
  (`DEPGRAPH.md`).
* **No `sorry`, no extra axioms.** Every anchor depends only on `propext`, `Classical.choice` and `Quot.sound`:
  - `tools/check.sh`: `EXTERNALS OK (35 sealed theorems)`, `QUIVER SCAN OK`, `ALL CHECKS PASSED`;
  - `tools/check_results.py`: `RESULTS OK`, 35 declarations.

  The gate also confirms there is no `native_decide`, no heartbeat override and no `opaque`/`axiom` placeholder in any
  tracked file.
* **Every anchor is audited.** Fresh Sonnet statement audits (`review/audits/AU-*.md`, `lean-statement-audit`) were run
  against the paper and the PDF. Each covered:
  - the pinned ABI and closure hashes;
  - an independent reconstruction of the statement;
  - a five-bin table, with 0 EXCESS everywhere;
  - compiled inhabitation probes;
  - the seal diff;
  - axioms;
  - a trace of every conditional helper and Prop package on the provider chain, each discharged or given its a.s.
    non-vacuity lemma.

  All audits returned `STATUS: PROVED`. Since the approved surface (tags `surface-v1/v2/v3`), the only change to any anchor file
  is its proof body.
* **Clean rebuild.** All 1,436 project modules compile from scratch, and the full gate and `check_results.py` pass. See §"Build verification".

## Size

203k lines of Lean in 1,436 modules:

| Part | Lines | Files | Contents |
|---|---|---|---|
| Frozen statement surface | 13.0k | 304 | one declaration per file |
| `Internal/` (paper-specific proofs) | 170k | 1,034 | |
| `Infrastructure/` (source-independent) | 20k | 98 | walk fluctuation theory, the general-face KMSW procedure, combinatorial maps, local topology, Brownian motion (vendored from the author's `directed-distance-ust`, `PROVENANCE.md`) |

DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean`) is consumed read-only through a narrow, closure-checked import set.

## What the author decided, and what was decided automatically

* **Author rulings (`ERRATA.md`).**
  - R0: standing instructions.
  - R1: Lemma 3.11 is formalized in full.
  - R2: default exclusions.
  - R3: work from the PDF.
  - R4: the statement surface.
  - R5: restore the barrier clause of `IsQMostGeodesic` and repair the `sliceH` face set, as a versioned re-freeze.
  - R6: a two-line fix of a quiver-instance defect in `IsInfGeodesic`, which made `lemma_3_6` false as frozen; re-freeze
    `surface-v3`. Since R6, `tools/quiver_scan.py` has been part of the gate.
* **31 orchestrator AUTO rulings.** These are readings and routes that keep every frozen statement. The late ones change an
  internal route:
  - AUTO-28: the mirror keeps the tail.
  - AUTO-29: G2 needs `BeadGood`, a.s.
  - AUTO-30: a design inequality was false.
  - AUTO-31: the uniform ball-level determination `BallDet` is false for unbounded face degree; the route was changed to
    pointwise gluing.
* **Source errata (confirmed in the M1 source audit).** These are typographical or numbering issues; none changes a result.
  - E-cand-1: a [BG25] v1 lemma number.
  - E-cand-2: a sign in an exponent.
  - E-cand-3: a boundary naming.
  - E-cand-4: Lemma 4.10 should read `k ∈ ℤ≥0`.

## Notable findings during the proof

* **F7 / R6:** `HalfPlane ζ` is a `def` equal to `ℕ`, so `X.dist (u : HalfPlane ζ)` silently used the order-category quiver on
  `ℕ`. Found by a worker whose proof of `lemma_3_6` failed. Lesson: audits must check elaboration, not text.
* **Pinch indices:** in the quadrant map, cut vertices lie on both boundary rays. The frozen dual-connectivity face sets
  therefore cannot cross an external corner, and slices computed inside the quadrant lose faces there. This was an internal
  route only. The frozen `sliceH` (the repaired barrier-difference region of R5) and `sliceG` on the half-plane are unaffected,
  as checked by AU-LAST.
* **Rigidity by local antisymmetry:** `slices_determined` (each slice is a function of the class of a side of a q-most
  geodesic) is proved by transporting geodesics through stage-level partial isomorphisms. The q-most rule's local form fails
  at the first divergence, and no compactness argument is needed.

## Process notes

* **Agents.** At most two subagents ran at a time. Sonnet did most packets. Fable was used for nine packets, each after a
  Sonnet attempt stalled, and never two at once:
  - B3F (Lemma 4.13/BR2);
  - HREG-S2 (past region of M̂′);
  - BD-G2 (no-leak lemma);
  - B9A-REST (Lemma 4.5 side identification);
  - SS (slice structure);
  - BALLDET-F (Lemma 4.5 gluing);
  - RIGID-CORE (`slices_determined`);
  - H1B-F (`h1`, Lemma 4.5, `lemma_4_7`);
  - F-1 (`SideMirror`, `HTransport`).
* **Probed interfaces.** The hard packets were preceded by probed interface specs (`review/plans/*-interface.md`), each with
  every Lean statement elaborated and the riskiest claim checked by a finite oracle (`tools/ref/oracles/`). Several oracles
  caught false design statements before any Lean was written.
* **Conditional helpers.** Downstream results were proved early as conditional helpers whose hypotheses are the exact types
  of unproved inputs. Examples: `thm_1_7_i_of_lemma47`, `prop_1_8_i_of_thm17`, `lemma_4_12_final`. Each was closed later by a
  one-line provider.
* **Interruptions.** Several 5-hour usage limits paused workers. All were resumed from saved state with no loss.

## Remaining caveats

* AU-LAST F-1: the identification of the `sliceH` face set with the paper's region at every pinch configuration rests on the
  auditor's reading plus the R5b reviews' finite checks. No counterexample was found.
* Style-linter warnings (lines over 100 characters, a few deprecations) remain in many files. None is an error.

## Build verification

The check was run at commit `8b3c2d4`, with the working tree identical to the committed tree: `git status` is clean and there
are no untracked files.

The project's build outputs (`.lake/build`, 7.3 GB) were deleted. The dependency builds in `.lake/packages` were reused by hard
link, as in a fresh clone. This replaced a second clone, because the shared disk had 8.4 GB free and a second build tree
would not have fit.

Results:
- `lake build` compiled every module under `BipolarBusemann/` from scratch: `Build completed successfully (21111 jobs)`, 458 s
  wall time.
- The full `tools/check.sh` gate:
  - `FROZEN-ANCHOR GUARD OK`
  - `ABI OK (304 anchors)`
  - `EXTERNALS OK (35 sealed theorems)`
  - `QUIVER SCAN OK`
  - `ALL CHECKS PASSED`
- `tools/check_results.py`: `35 declarations in RESULTS.md; 35 with standard axioms only`, `RESULTS OK`.

Tags: `surface-v1`, `surface-v2`, `surface-v3` (the frozen surface), `depgraph-v1`, `all-sealed`, and `verified-full-build` (this
commit).

**PROJECT COMPLETE.**
