# AU-T17: audit of sealed anchors `thm.thm_1_7_iii.v1` and `thm.thm_1_7_iv.v1` (Theorem 1.7 (iii), (iv))

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Date: 2026-11-28.

## Verdict lines

### `BipolarBusemann.thm_1_7_iii`
DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

### `BipolarBusemann.thm_1_7_iv`
DECLARATION_FIDELITY: PASS
SEAL: PASS
AXIOMS: PASS (`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`)
STATUS: PROVED

## 1. Pin

- Manifest: both entries state SEALED, source `paper.txt:L399-415`, exports `BipolarBusemann.thm_1_7_{iii,iv}`,
  frozen files `Frozen/Anchors/thm_1_7_{iii,iv}.lean`. Seal commit `1acb7ac` (one commit for both).
- `leanprobe abi` equals the manifest `abi_sha256`: (iii) `f27a4eed...af866e`, (iv) `6063575f...0a518`.
- `git diff 2ac4754` of each frozen file is exactly one line: `by sorry` became
  `by exact BipolarBusemann.Internal.thm_1_7_{iii,iv} W xdp X hX hB`.
- Shared definitions are byte-identical to the manifest hashes recorded in the entries (sha256 prefixes: `Admissible` 927f2b77,
  `BusemannAlong` c21c9aa1, `IsBusemann` 4241c588, `XDPKind_fin_opt` 4175370f). I therefore bind to AU-T16 for their audit.
- `lake build BipolarBusemann.Frozen.Anchors.thm_1_7_iii BipolarBusemann.Frozen.Anchors.thm_1_7_iv`: success (long-line lint
  warnings only).
- `leanprobe axioms`: `[propext, Classical.choice, Quot.sound]`, `nonstandard: []`, for both.
- `python3 -I tools/quiver_scan.py`: 222 occurrences, 0 suspicious, `QUIVER SCAN OK`.

## 2. Reconstruction (paper Thm 1.7, L399-407; PDF formulas agree with the transcript)

Source: XDP in {LDP, SDP}, X the Busemann function of Thm 1.6. (iii) For all k >= 1: LDP: X(k) - X(k-1) <= -1; SDP:
X(k) - X(k-1) >= -1. (iv) The support of X(1) is not a singleton.

Lean (identical for hypotheses): `W : Weights`, `xdp : XDPKind`, `X : (ℤ → Step) → ℤ → ℤ`, `hX : Measurable X`,
`hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp univ _ (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)`. This is the AUTO-5/AUTO-8
convention: X is a measurable version that a.s. satisfies the Busemann predicate along `x_k` (the paper's "the Busemann function as
in Theorem 1.6").

### (iii) sign conventions (adversarial check)

`IsBusemann` gives, for k, k' in K, eventually in j, `U k' - U k = m - n` with `m = fin?(u k', w j)` and `n = fin?(u k, w j)`,
i.e. `U(k') - U(k) = XDP(x_{k'}, w_j) - XDP(x_k, w_j)`, which is (1.12). Take k = j, k' = j+1 (Thm17Incr). The quiver edge
`x_j ⟶ x_{j+1}` (`t17_hom`, from `lemma_4_3_right`) gives, with `a = x_j`, `b = x_{j+1}`, `m = XDP(b, w)`, `n = XDP(a, w)`:
- LDP: `LDP(a, w) >= 1 + LDP(b, w)`, so `m + 1 <= n` and `X(j+1) - X(j) = m - n <= -1`.
- SDP: `SDP(a, w) <= 1 + SDP(b, w)`, so `n <= m + 1` and `X(j+1) - X(j) = m - n >= -1`.

These agree with the printed (iii), with the frozen `IsBusemann` convention. `t17_dist_edge` is stated with the right
argument order (checked by reading, and the whole file compiles, so a swapped order would not close the `omega` steps).
Range: the statement has `1 ≤ k` and the a.s. quantifier is outside `∀ k` (`∀ᵐ ξ, ∀ k, 1 ≤ k → ...`), so all k simultaneously.
Both conjuncts are guarded by `xdp = ldp` / `xdp = sdp`, so each case asserts exactly one inequality (the guards are not vacuous
because `xdp` is a variable).

### (iv) support on ℤ and degeneracy (adversarial check)

- `pp.explicit` of the compiled export gives `@Measure.support ℤ instTopologicalSpaceInt Int.instMeasurableSpace (Measure.map (fun ξ => X ξ 1) W.lawZ)`,
  with `X : (ℤ → Step) → ℤ → ℤ` measurable for `MeasurableSpace.pi` on both sides. Topology on ℤ is the discrete one
  (`DiscreteTopology ℤ` found by `inferInstance`).
- Probe (compiled, no sorry): `x ∈ μ.support ↔ 0 < μ {x}` for any `μ : Measure ℤ`. So the support is the set of atoms of positive mass,
  the intended meaning.
- Degeneracy: the statement `¬ ∃ c, support = {c}` would hold trivially if the support were empty. Probe: for every `W`, `X`, `hX`,
  `(W.lawZ.map fun ξ => X ξ 1).support.Nonempty` holds (the pushforward is a probability measure, `measure_compl_support`).
  So the statement means exactly "at least two atoms", which is the paper's meaning. The conclusion does not hold for a degenerate
  reason. Moreover the provider does not rely on this: it derives a contradiction from `support = {c}` directly (a.s. `X(1) = c`).
- Fidelity of `¬ ∃ c : ℤ, support = {c}`: "not a singleton" in the Set sense, all c ∈ ℤ. Faithful.

### Hypotheses `hX`, `hB` versus the paper

`BusemannAlong` is `IsBusemann` plus the existence of the vertices `x_k`; alone it lacks the Def 1.5 (1) existence of an admissible
`w` (AU-T16 finding F2). The hypothesis is therefore WEAKER than "X is the Busemann function of Def 1.5", so the theorem is
STRONGER than the paper's: it holds for every measurable a.s. `IsBusemann` function, with the admissible sequence supplied by
the provider (`ae_east_admissible`). Fine. Satisfiable: the sealed `thm_1_6` conjunct 2 (checked by `#check`, signature
`∃ X, Measurable X ∧ ∀ᵐ ξ ∂W.lawZ, BusemannAlong ...` with exactly the same `BusemannAlong` instantiation) supplies such an X for
every `W` and `xdp`. Measurability of the hypothesis is only used for (iv) (`Measure.map`); (iii) does not need it, no harm.

## 3. Five-bin binder table (same for both anchors)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (fields `ω, η, η_pos, nonDiag, sum_left, sum_right, moment`) | STANDING | standing assumptions (1.3)-(1.5); AUTO-7 |
| 2 | `xdp : XDPKind` | SOURCE | "Let XDP ∈ {LDP, SDP}" |
| 3 | `X : (ℤ → Step) → ℤ → ℤ` | TYPING | the Busemann function as a function of the walk and k (AUTO-8) |
| 4 | `hX : Measurable X` | RULED | AUTO-5 / AUTO-8 (measurable version; BGW26a convention) |
| 5 | `hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong ...` | SOURCE | "X is the Busemann function as in Theorem 1.6" (weaker than Def 1.5, see above); AUTO-5/AUTO-8 |
| 6 | instances (`Measure`, σ-algebras, topology on ℤ) | TYPING | from the definitions; no logical content |

Counts, each of (iii) and (iv): SOURCE 2, STANDING 1, TYPING 2, RULED 1, EXCESS 0. `BusemannAlong` expands to
`∃ u, (∀ k ∈ univ, v k = some (u k)) ∧ IsBusemann ...` (existence of `x_k` and the Busemann predicate): no hidden extra premise
(no admissible-sequence, cut-vertex or `HatCtx` hypotheses).

## 4. Inhabitation

- `Weights` is inhabited (`exampleWeights`, AU-T16 section 4); `W.lawZ` is a probability measure
  (`instIsProbabilityMeasureLawZ`), so `∀ᵐ` is not about a null event.
- Hypotheses `hX`, `hB` are jointly satisfiable via the sealed `thm_1_6` conjunct 2 (`#check @thm_1_6` compiled).
- Composition witness (compiled in the transient probe): `example (W xdp X hX hB) : <exact (iii) type> := BipolarBusemann.thm_1_7_iii W xdp X hX hB`,
  and the same for (iv) at the reconstructed type. Also the pair `thm_1_6` + `thm_1_7_iii` composes at the type level (the `X` from
  `thm_1_6` has precisely the type and hypothesis shape consumed). Probe file deleted.

## 5. Provider sanity

- (iii): `Internal/Anchors/thm_1_7_iii.lean` filters `ae_thm17_iii W xdp` with `hB`. `ae_thm17_iii` (Thm17Incr) filters
  `ae_east_admissible` and `ae_oscZ` (both unconditional a.s. theorems, `W : Weights` only), produces the edge `t17_hom`, and applies
  `t17_dist_edge`. No hypothesis assumed that is not discharged.
- (iv): `Thm17Main.t17_iv`. Proof: `support = {c}` gives a.s. `X(1) = c`. On the event `{Zhat ∈ cyl [east] ∩ B_1}` (first bead a
  single edge) `Y(1) = -1`, so `c = -1`, using that this event has positive probability (`t17_prob_one_pos`, from `zl_br1_isQuadrantLaw`,
  the quadrant-law identity of Lemma 3.14). Then a face `(a, b)` with `ω_{a,b} ≠ 0` and `b < a` (LDP; `X(1) ≤ b - 1 - a < -1`) or
  `a < b` (SDP; `X(1) ≥ b - 1 - a ≥ 0`) with positive probability (`t17_prob_pos`) gives a contradiction. Both `a.s.` ingredients
  (`ae_t17_values`: `ae_east_admissible`, `ae_oscZ`, `ae_hatCtx`) are unconditional in `W`; `ae_hatCtx` is an a.s. theorem
  (`CommonCutTransfer`), not an assumption.
- Weights witness (`Thm17Wts`): `t17_wts_gt`/`t17_wts_lt` use only `W.nonDiag` (some `ω_{a,b} ≠ 0` with `a ≠ b`), `W.sum_left`,
  `W.sum_right` (`Σ (a-1) ω_{a,b} = 1 = Σ (b-1) ω_{a,b}`, i.e. (1.3) and (1.4)). All three are fields of the frozen `Weights`
  (`Frozen/Walk/Weights.lean:30-38`). The argument is a strict comparison of the two sums (`ENNReal.tsum_lt_tsum` with finite total 1)
  and is correct: if every nonzero `ω_{a,b}` had `a ≤ b`, then `a-1 ≤ b-1` pointwise with strict inequality at `(a0, b0)` and equal sums.
  No new assumption.
- `grep sorry|admit|axiom` over `Thm17*.lean` and `Internal/Anchors/thm_1_7_{iii,iv}.lean`: no hits.
- Import closure (textual crawl, 839 `BipolarBusemann` modules): the frozen anchors in it are `exists_unique_quadrantLaw`,
  `lemma_2_13_submap`, `lemma_2_15_right`, `lemma_2_19_leftmost`, `lemma_2_19_rightmost`, `prop_2_11_exists`, `prop_2_11_limit`,
  `prop_2_11_limit_properties` (all SEALED in the manifest) and the two audited anchors. No DRAFT_SORRY anchor or provider; no file
  in the closure contains `sorry` outside comments (comment-stripped regex).
- Not verified: I did not read every line of the 1386 lines of `Thm17*.lean`; I read `Thm17Incr`, `Thm17Edge`, `Thm17Dist`,
  `Thm17Main`, `Thm17Wts` in full, and relied on the build and `#print axioms` for `Thm17One/Quad/Bridge/Walk/Stage`. The positivity
  of the two events depends on `zl_br1_isQuadrantLaw` / `quadrantLaw_cyl_inter_quadB'`; I checked their types are
  unconditional (only `W : Weights`, with `IsQuadrantLaw W 0 μ` for the specific pushforward `μ` proved by `zl_br1_isQuadrantLaw`).

## 6. Findings

1. No defect. No EXCESS binder, no quiver-carrier defect, no `sorryAx`, no project axiom.
2. Note (strength): both anchors take `hB` with the bare `BusemannAlong`, which is weaker than Def 1.5 (AU-T16 F2). The anchors are
   therefore stronger than the paper statement; the provider supplies the missing admissible sequence itself. No action needed.
3. Note: `ξ ↦ X ξ 1` is measurable only through `hX`; without `hX`, `Measure.map` would be the zero measure and (iv) would hold
   vacuously (empty support). With `hX` as frozen, the pushforward is a probability measure and the support is nonempty (probed), so
   (iv) is the genuine "at least two atoms" statement.
4. Note: (iv) asserts non-singleton support for the pushforward of `W.lawZ` (indexing by `ℤ → Step`), while `X(1)` depends only on
   `ξ 1, ξ 2, ...` via `shiftSeq ξ 0`; this is the AUTO-3/AUTO-8 convention shared with `thm_1_6`, not a defect.
5. Minor: long-line lint warnings in the two frozen files.
