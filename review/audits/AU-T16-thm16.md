# AU-T16: audit of sealed anchor `thm.thm_1_6.v1` (`BipolarBusemann.thm_1_6`, Theorem 1.6)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-11-28.

DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

## 1. Pin

- Manifest entry `thm.thm_1_6.v1`: state SEALED, source `paper.txt:L379-382`, export `BipolarBusemann.thm_1_6`.
- `leanprobe abi` gives `abi_sha256 = dee93ec6...41afa`, the same as the manifest.
- `git diff 2ac4754` of the frozen file differs in one line only: `by sorry` became `by exact BipolarBusemann.Internal.thm_1_6 W xdp`.
  The seal commit is `196a8ad`.
- `lake build BipolarBusemann.Frozen.Anchors.thm_1_6` succeeds. The only warnings are long-line lint warnings.
- `leanprobe axioms` gives `[propext, Classical.choice, Quot.sound]`, `nonstandard: []`.
- `python3 -I tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.

## 2. Reconstruction (paper Def 1.5 L356-371, Thm 1.6 L379-382)

Source: for XDP in {LDP, SDP}, almost surely
(1) there is a sequence of distinct vertices `w_j`, `j ≥ 1`, such that for each `k ∈ K`, `u_k` reaches `w_j` for all large `j`;
(2) there is a unique `U : K → ℤ` with `U(0) = 0` and, for every sequence `w` as in (1) and all `k, k'`,
`U(k') − U(k) = XDP(u_{k'}, w_j) − XDP(u_k, w_j)` for all large `j`.
Theorem 1.6 applies this to `M_{0,∞}` along `{x_k}_{k∈ℤ}`, so `K = ℤ`.
AUTO-3, AUTO-5 and AUTO-8 are the relevant rulings.

Lean, expanded:

- `Admissible K u w` is `Injective w ∧ ∀ k ∈ K, ∀ᶠ j in atTop (ℕ+), Nonempty (Quiver.Path (u k) (w j))`.
  This matches (1): injectivity, reachability, and "for all sufficiently large j".
- `IsBusemann X K h0 u U` is
  `U 0 = 0 ∧ ∀ w, Admissible K u w → ∀ k k', ∀ᶠ j, ∃ m n, fin? (u k') (w j) = some m ∧ fin? (u k) (w j) = some n ∧ U k' − U k = m − n`.
  This matches (2): the normalisation `U(0) = 0`, the quantification over every admissible `w`, and the eventual equality.
  Finiteness of both values is the AUTO-5 reading (the paper's formula would be meaningless at ±∞).
- `XDPKind.fin?`: `some n` iff `dist = ↑n`, else `none`. The `h.choose` is unique because the cast is injective.
  LDP = −∞ (`⊥`) and unbounded LDP (`⊤`) both give `none`, as intended.
- `BusemannExists u := (∃ w, Admissible K u w) ∧ ∃! U, IsBusemann ..`. This is (1) and (2) with uniqueness.
- `BusemannExistsAlong` and `BusemannAlong` bind `u : ℤ → HalfPlane ζ` with `v k = some (u k)` for `k ∈ K`.
  This is the AUTO-8 requirement that every `x_k` exists.
- K = `Set.univ`, with the required `0 ∈ K`. The paper says "sub-interval of ℤ"; the instance needed is `K = ℤ`, so this is faithful.
- Boundary vertices: `xk ζ k = if 0 < k then xEast ζ (k−1).toNat else xWest ζ (-k).toNat`.
  This is the west-to-east enumeration with `x_0 = λ_0^-` and `x_1 = λ_0^+`. The kind of vertex is not weakened.
  `ζ = shiftSeq ξ 0` has increments `ξ 1, ξ 2, …`, which is the walk `Z|[0,∞)` that builds `M_{0,∞}` (AUTO-3).
- Both XDP kinds are covered: `xdp : XDPKind` is `ldp | sdp` and is universally quantified.
- Conjunct 2 is the AUTO-5 / AUTO-8 measurable-version strengthening.
  - `X : (ℤ → Step) → ℤ → ℤ` is `Measurable` for `MeasurableSpace.pi` on both sides.
  - `Step` carries the discrete σ-algebra (`instMeasurableSpaceStep := ⊤`). `ℤ → Step` is the product σ-algebra, which is the right
    one for `W.lawZ = Measure.infinitePi`. The σ-algebra on `ℤ → ℤ` is the product of the discrete one on `ℤ`.
    So measurability means every `ξ ↦ X ξ k` is measurable, which is meaningful.
  - The a.s. clause is `BusemannAlong`, the same `IsBusemann` predicate along the same `xk` vertices.

### Carrier (R6), checked with `pp.explicit` on the compiled declarations

- `BusemannExistsAlong` elaborates to `∃ u, ... ∧ @BusemannExists (HalfPlane ζ) (instQuiverHalfPlane ζ) xdp K h0 u`.
- `BusemannAlong` elaborates to `∃ u, ... ∧ @IsBusemann (HalfPlane ζ) (instQuiverHalfPlane ζ) xdp K h0 u U`.
- Inside, `Admissible` and `XDPKind.fin?` take the same `inst`. `fin?` is `@XDPKind.dist X V inst a b` with that same instance variable.
  There is no order-category-on-ℕ fallback.
- The `HalfPlane ζ` instance is `Hom v w := {e // IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w}`.
- `thm_1_6`'s own type contains only `BusemannExistsAlong` and `BusemannAlong` applied to `shiftSeq ξ 0`, so the carrier is fixed
  at the definitions and the generic quiver is only ever instantiated at `HalfPlane (shiftSeq ξ 0)`.

## 3. Five-bin binder table

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (fields `ω, η, η_pos, nonDiag, sum_left, sum_right, moment`) | STANDING | Standing assumptions (1.3)-(1.5), `paper.txt:L185-229`; AUTO-7 |
| 2 | `xdp : XDPKind` (`ldp \| sdp`) | SOURCE | "Fix any XDP ∈ {LDP, SDP}" |
| 3 | Instances | none (`Measure` and σ-algebra structure comes from the definitions) | TYPING |

Counts: SOURCE 1, STANDING 1, TYPING 0 explicit binders (instances come with the definitions), RULED 0, EXCESS 0.
The `Weights` fields were expanded: each is one of (1.3), (1.4) (two sums), (1.5), plus `η > 0`, which is the exponent `2 + η` of (1.5).
There are no hypotheses about admissible sequences, cut vertices, `HatCtx` or the existence of `x_k`.

## 4. Inhabitation

- `Weights` is inhabited by `exampleWeights` (`Internal/LocalLimit/ConnectorExample.lean`), with `ω₂,₃ = ω₃,₂ = 1/3`, `η = 1`.
  The triangulation weights are covered per AUTO-7.
- `W.lawZ = Measure.infinitePi fun _ => W.nu` is a probability measure: `instIsProbabilityMeasureLawZ`
  (`Internal/LocalLimit/ExhaustMain.lean:46`), from `instIsProbabilityMeasureNu` (`Frozen/Walk/instIsProbabilityMeasureNu.lean`).
  I confirmed `example (W) : IsProbabilityMeasure W.lawZ := inferInstance` and `example := BipolarBusemann.thm_1_6 W xdp` both elaborate.
  So the a.s. claim is not about a null event.
- The conclusion cannot be satisfied trivially: see the F2 section.

## 5. F2 vacuity assessment

- `IsBusemann` alone is vacuous in `w` if no admissible sequence exists. The frozen statement is not, for two reasons.
- Conjunct 1 uses `BusemannExistsAlong`, which unfolds to `BusemannExists`.
  That demands `∃ w, Admissible ..` and `∃! U, IsBusemann ..`, matching Def 1.5 (1) and (2) including uniqueness.
  So the frozen statement is the strong form and the F2 vacuity does not apply to it.
- Conjunct 2 on its own uses only `IsBusemann`. In the theorem it is conjoined with conjunct 1, whose a.s. event includes the
  admissible sequence. So `X` is forced to equal the unique Busemann `U` of Def 1.5 a.s.
  Conjunct 2 is not a free-standing vacuous claim (for example `BusemannAlong` for an arbitrary `X`).
  As a standalone export `BusemannAlong` would be weaker than Def 1.5. That matters only if a downstream anchor (Thm 1.7, Prop 1.8)
  uses it without also assuming `BusemannExists`; this is for the orchestrator to keep in mind (note, not a defect of this seal).
- The provider proves non-vacuity directly:
  - `ae_east_admissible` (`Internal/Section4/Thm16East.lean`) proves that `seqOf ζ (eastVtx ζ)` is Admissible for every `u` with `xk ζ k = some (u k)`.
  - `exists_isBusemann` and `isBusemann_unique` give existence and uniqueness given that sequence.
  - `ae_thm16` (`Thm16Main.lean`) builds the `∃ w` and the `∃!` explicitly.
- Finding F2 (for the author, not a seal failure): `IsBusemann` and `BusemannAlong` as separate defs carry no admissible-sequence
  existence requirement. They are weaker than Def 1.5 if read alone. The theorem is nevertheless the strong form.

## 6. Provider sanity

- `Internal/Anchors/thm_1_6.lean` is `by have h := ae_thm16 W xdp; ...`, with `busLim` as the measurable `X`
  (`measurable_busLim_shift`).
- `ae_thm16` filters on `lemma_4_3_exists W`, `ae_busemann_const W X` and `ae_east_admissible W`, all unconditional a.s. theorems.
  No `HatCtx` or `_of_` premise reaches the statement, and none appears in `ae_thm16`'s type.
- `grep sorry` finds no hit in `Thm16*`, `CommonCut*` or `QBusLim*`. The only `sorry` hits are in unrelated draft frozen anchor files.
- Import closure of `Internal.Anchors.thm_1_6`: 826 modules. Every frozen anchor in it
  (`lemma_2_13_submap`, `lemma_2_15_right`, `lemma_2_19_*`, `prop_2_11_exists`, `prop_2_11_limit`, `prop_2_11_limit_properties`, `exists_unique_quadrantLaw`)
  is SEALED. No `DRAFT_SORRY` anchor or provider is imported.
- Not verified: I did not read all 1969 provider lines line by line. I relied on the build, the axiom check (no `sorryAx`) and the assembly files.
  I did not check whether the `HatPrime*` files are in the closure; the closure computed above is textual (import statements).
  I did not specifically re-check `ae_hatCtx` discharging `HatCtx`. The axiom check and the absence of any `HatCtx` in the statement and assembly show the final theorem does not assume it.

## 7. Findings

1. F2 (note): see section 5. The theorem is strong; the standalone `IsBusemann` / `BusemannAlong` defs are not a complete Def 1.5.
2. Minor: `Frozen/Anchors/thm_1_6.lean:45` exceeds 100 characters (lint only).
3. No EXCESS binder, no quiver-carrier defect, no sorry or axiom.
