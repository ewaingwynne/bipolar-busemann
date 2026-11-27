# AU-LA: audit of sealed `BipolarBusemann.prop_2_11_exists` (Prop 2.11, first statement)

Auditor: fresh Sonnet. Read-only audit; probes in `.lake/probes/AU-LA/` were deleted.

## Pin
- Manifest `thm.prop_2_11_exists.v1`: kind theorem, state SEALED, path `BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`,
  export `BipolarBusemann.prop_2_11_exists`, provider `BipolarBusemann.Internal.prop_2_11_exists`, source `paper.txt:L918-926`.
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.prop_2_11_exists BipolarBusemann.prop_2_11_exists`
  gave abi_sha256 equal to the manifest value `ab801bef75d0dd0c5fb1b11d49ec8c5b0144f328d500301c2d8445518c02d3ce`.
- Definitions (`coneEvent`, `Zwalk`, `incr`, `Weights`, `Weights.c`, `nu`, `nuMass`, `lawZ`, `Step`, `Step.vec`): each has a single
  `git log` entry, the freeze commit `8d25a12`, so bytes are unchanged and bound to AU-M1-defs. Bodies re-read anyway (below).

## Source reconstruction
Prop 2.11 (L918-926): for Omega satisfying (1.3)-(1.5), for some l, r >= 1 there is an infinite increasing sequence of distinct
positive integers n_k, and constants c1, c2 > 0, alpha in (0,1), all depending on (Omega, l, r), with
P[E(n_k,l,r)] >= c1 exp(-c2 n_k^alpha) for all k (E-cand-2 sign correction). E(n,l,r) (2.3, L713-715) =
{Z(n-1) = (l-1, -r+1), Z(j) in [0,inf) x [-r+1,inf) for 0<=j<=n-1}. Quantifier order: l, r, sequence, constants/alpha may
depend on Omega; the Lean statement has `W` outermost, then l r, n, then c1 c2 alpha, then forall k. Matches; constants cannot depend on k.

Definition bodies re-read:
- `coneEvent n l r = {xi | 1<=n and Zwalk xi (n-1) = (l-1, 1-r) and forall j, 0<=j<=n-1 -> 0 <= (Zwalk xi j).1 and 1-r <= (Zwalk xi j).2}`.
  Exactly (2.3): time n-1, target (l-1,-r+1), cone [0,inf) x [-r+1,inf) for all 0<=j<=n-1. The `1<=n` conjunct is the paper's n>=1.
- `Zwalk xi n = incr xi 0 n` for n>=0 (sum over Ioc 0 n of `(xi k).vec`), Z(0)=0. `Step.vec`: east=(1,-1), face x y=(-x,y) matches (1.6).
- `nuMass`: east = c, face x y = c*omega_{y+1,x+1}; source (1.8) `nu(-x,y)=c omega_{y+1,x+1}`, `nu(-1,-1)`-labelled east step = c. Matches.
  `c=(1+sum omega)^-1` (AUTO-7). `lawZ = infinitePi (fun _ => nu)`: i.i.d. nu increments, Z(0)=0.
- `Weights` fields are exactly (1.3), (1.4), (1.5) plus `eta`.

Specific checks:
- alpha in Ioo 0 1: stronger than or equal to the paper claim ("some alpha in (0,1)"); provider picks alpha in the window (1/2+1/(2+eta),1) of Lemma A.1.
- `StrictMono n` and `forall k, 1 <= n k`: infinite increasing sequence of distinct positive integers. Indexing from k=0 harmless (a shift of the
  source sequence; sealed, ruled in the anchor docstring). Provider n_k = m+kd+1 (source: m+kd+1, k>=1, shift only).
- Exponent `exp(-(c2 * n_k^alpha))` is the E-cand-2 corrected form; `Real.rpow` with nonnegative base, real alpha.
- Bound `ENNReal.ofReal(c1 exp(...)) <= W.lawZ (coneEvent ..)`: correct direction (lower bound), ofReal is faithful as c1 exp > 0.

## Five-bin binder table
| # | Binder / existential | Bin | Citation |
|---|---|---|---|
| 1 | `(W : Weights)` (expands: omega, eta, eta_pos, nonDiag (1.3), sum_left/sum_right (1.4), moment (1.5)) | STANDING | "Suppose Omega satisfies (1.3)-(1.5)", L915; AU-M1-defs |
| 2 | `l r : N`, `1<=l`, `1<=r` (existential) | SOURCE (conclusion) | "some l, r in Z>=1" |
| 3 | `n : N -> N`, StrictMono, `1<=n k` (existential) | SOURCE (conclusion) | "infinite increasing sequence of distinct positive integers" |
| 4 | `c1 c2 alpha`, `0<c1`, `0<c2`, `alpha in (0,1)` (existential) | SOURCE (conclusion) | "constants c1,c2>0 and alpha in (0,1)" with E-cand-2 |
| 5 | `forall k` bound | SOURCE (conclusion) | "for all k" |

Counts: SOURCE 0 premises (4 conclusion rows), STANDING 1 (W), TYPING 0, RULED 0 (E-cand-2 and k>=0 indexing apply to the conclusion; ruled), EXCESS 0.
There are no other explicit, implicit or instance binders (checked with `#check @BipolarBusemann.prop_2_11_exists`: only `W`).

## Inhabitation
A transient probe (deleted) confirmed `example (W : Weights) : <exact reconstructed type> := BipolarBusemann.prop_2_11_exists W` elaborates,
and `IsProbabilityMeasure W.lawZ` is inferred from `infinitePi` of the probability measure `W.nu` (`instIsProbabilityMeasureNu`). The bound
`c1 exp(-c2 n_k^alpha) > 0` and is at most 1 wherever the right side is a probability, so the conclusion is non-trivial (not vacuous).
Non-vacuity of the hypotheses: `Weights` is satisfied by actual weights (audited at M1). Consumption N/A beyond the exact-type example (anchor is a root of the proof side;
`prop_2_11_limit` is consumed elsewhere).

## Seal
`git -C . diff 8d25a12 6d78a27 -- BipolarBusemann/Frozen/Anchors/prop_2_11_exists.lean`: the sole change is `by sorry` ->
`by exact BipolarBusemann.Internal.prop_2_11_exists W`. Prefix/suffix hashes in the manifest unchanged.
`lake build BipolarBusemann.Frozen.Anchors.prop_2_11_exists`: Build completed successfully (18332 jobs); only a longLine linter note on the docstring.

## Axioms
`python3 -I tools/leanprobe.py axioms ...`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`. Probe `#print axioms` agrees. No sorryAx.

## Provider sanity
- Provider `Internal/Anchors/prop_2_11_exists.lean` (75 lines) takes `W` only: `exists_pathNums W` gives `P` with `P.Supported W` (a Prop package with
  the non-vacuity lemma `PathNums.exists_pathNums`), `exists_middleWindow` gives gamma for the window `MiddleWindow eta alpha gamma`
  (non-vacuity `exists_middleWindow`), then `lemmaA1_A5 W P hP hw` produces `c1, c2` (outside `forall k`). Constants are fixed before `k`.
  `PathNums` is pure data (numbers with positivity of `da`, `db`). `Supported` states two steps are in the support of nu (source: a1>b1, b2>a2 with omega>0,
  derived from (1.3),(1.4) in the Lean proof, not assumed).
- Imports of the LocalLimit chain: only `Frozen/Walk/*` and `Frozen/KMSW/coneEvent` (definitions), Infrastructure and Internal modules. No DRAFT_SORRY anchor or its provider.
- grep for `sorry|admit|axiom|native_decide|opaque|unsafe|maxHeartbeats` over the provider and LocalLimit files: no hits.
- Transfer: `measurePreserving_twoToOne` (`twoToOne xi i = xi (i+1)`, pushes `lawZ` to `lawN` via `Measure.eq_infinitePi`) and
  `coneEvent_eq_preimage` (event equals preimage of the one-sided `pathEvent (1,r) (n-1) (l,1)`, shift by (1,1) to the cone Z^2_{>=1} of Appendix A) are proved,
  not assumed. `lawZ_coneEvent` uses `1<=n` and the `n-1` time matches the source proof L3302-3304 (`n_k = m+kd+1`, walk of `n` steps = `n_k - 1`).
- Route: AUTO-11/AUTO-17 (truncation, pigeonhole, Hoeffding, exact connector) instead of [Sto67]/Rosenthal. It proves the printed statement
  for every Weights `W`; the window for alpha is the paper's (1/2+1/(2+eta),1), and the final bound is converted from `P.m+k*P.d` to `n_k = P.m+kd+1` by monotonicity
  of `x^alpha`, since `alpha>0`.
- I did not re-derive each of the ~3600 lines of the middle-phase proof; kernel acceptance with standard axioms and the absence of extra premises settle soundness.
  No hypothesis assumed that the source proves.

## Findings
None blocking. Minor: docstring line over 100 chars (linter note only); sequence indexed from k=0 (ruled).

DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0 premises / 4 conclusion rows, STANDING 1, TYPING 0, RULED 0, EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS ([propext, Classical.choice, Quot.sound])
STATUS: PROVED
