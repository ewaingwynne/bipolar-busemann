# Brief LL-T1 — the local walk-recovery rules R1–R3 as invariants of KMSW stages (flag-free)

## Goal

Packet LL-T1 of `review/plans/local-limit-design.md`. Read §4.2 (the rules and why they hold), §4.3 (Φ and the coupling),
§4.5 (T1, which you are proving) and the packet table. The rules recover the walk step `ξ_n` and the neighbouring edges
`λ_{n−1}` and `λ_{n+1}` from the flag-free rooted map near `λ_n`, without times or flags. This is the foundation of the
reflection transport (LL-T2…T6), which Prop 4.1's first statement, Argument 4.9 and Lemma 2.15 (leftmost) need.

## The rules (design §4.2; conventions of `tools/ref/kmsw.py`)

Darts are `2e` (tail→head) and `2e+1`. `phi d` is the next dart of the face on the LEFT of `d`. `σ = α φ⁻¹` is the
counterclockwise neighbour at the origin of `d`. Outgoing darts at a vertex are contiguous. Let `e = λ_n`, `s = tail e`,
`T = head e`.

- **R1 (step).** `ξ_n = (1,−1)` iff the clockwise neighbour `φ(2e+1)` of `2e` at `s` is an incoming dart, i.e. `e` is the
  rightmost outgoing edge at `s`. Otherwise `ξ_n = face x y`, where `F` is the face of `2e+1`, `y+1` is the number of
  reverse darts on its cycle, and `x+1` is the number of forward darts.
- **R2 (predecessor).**
  - If `ξ_n` is east, `λ_{n−1}` is the leftmost incoming edge at `s`: the first incoming dart going counterclockwise from
    `2e` through the outgoing block.
  - If `ξ_n` is a face step, `λ_{n−1}` is the last forward dart of `F`.
- **R3 (successor).**
  - If `φ(2e)` is a reverse dart, `ξ_{n+1}` is a face step and `λ_{n+1}` is the edge of the last reverse dart of the run
    following `2e` on the face to the left of `e`.
  - Otherwise `ξ_{n+1}` is east and `λ_{n+1}` is the rightmost outgoing edge at `T`.

The design calls these "exactly `peel` read with UL, UR replaced by their infinite-volume limits". The K5 peel case
analysis (`Internal/KMSW/PeelDef.lean`: `peelCaseAt` with the dart tests `φ l = α l`, `tail (φ (α l))`; `faceRuns`,
`back_run`) and the face-shape lemma K2 (`edgeInv_face_shape` and the corollaries) are the natural tools.

## Deliverables (names indicative; rule 12)

1. **Flag-free rule functions.** Define `Rule.step`, `Rule.pred` and `Rule.succ` on a rooted flag-free rotation system:
   the frozen `RFMapOn` / `RFMap`, rooted at a dart. They must read only `rot`, `edgeInv` and orientation, with no flags and
   no times.
2. **`rules_stage`.** For every `ξ`, `a`, `k` and `n` with `a < n < a + k`, in the stage `stage ξ a k` with flags erased and
   rooted at `λ_n`:
   - `Rule.step = some (ξ n)`;
   - `Rule.pred = some (root of λ_{n−1})`;
   - `Rule.succ = some (root of λ_{n+1})`.

   State the index conventions exactly as the frozen `stage` / `lamId` use them. Prove this by induction over
   `KState.step`, i.e. as stage invariants. The design estimates about 1.2k lines per rule; split one module per rule.
   Treat the boundary cases `n` near `a` or near `a + k` exactly: the rules hold even for edges near the window ends
   (design evidence: 0/1200 failures).
3. **(T2) Stabilisation.** The rules read only darts at `s`, at `T` and on `F`. Show that for any embedding preserving
   `rot` and `edgeInv` at those darts (LL-B1's `Loc` setting, or the `ball` setting), the rule values agree. This is what
   makes them well defined on the plane map, where those vertices are interior.

## Before writing Lean

Test first, numerically, with `python3 -I tools/ref/locallimit.py recover` (read-only; the design reports 6960/6960), and
port the exact Lean definitions of the rules to that script for a check.

## Existing material

- `Internal/KMSW/*`: `Good`, `kmap`, `kmapQ`, `Peel*`, `PeelQ*`, `PeelR*`, `Thm25*`, `KMapStep` local step lemmas.
- `Internal/Maps/FaceShape*`.
- `Internal/Infinite/*` (LL-B1): `Emb`, `Loc`, `Loc.phi_transport`, `selTime_*`, `lamId_inj`, `present_is_lam`.
- `Internal/LocalLimit/Ball*` (LL-B23): `kRF`, `ballCls_eq_of_embed`.
- `Frozen/Local/{RFMap,RFMapOn,...}`, `Frozen/Infinite/{stage,lamId,endId}`.

## Placement and validation

- **Placement.** New modules `BipolarBusemann/Internal/Transport/Rule*.lean`, each ≤ 1500 lines, with module headers. Never
  import a DRAFT_SORRY anchor or any provider.
- **Validation.** `lake build` per module; `#print axioms` in a probe, deleted afterwards; grep for forbidden constructs. Hard
  rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files under `BipolarBusemann/Internal/Transport/` and `.lake/probes/llt1/`. Another worker writes
`Internal/CutGlue/Inverse*`.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. Partial landings are useful in the order R1, R3, R2, T2.

Report: files, signatures, approach, commands and outputs, axioms, and any rule that needed a corrected statement.
