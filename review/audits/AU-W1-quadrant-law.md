# AU-W1: audit of sealed anchor `BipolarBusemann.exists_unique_quadrantLaw`

Auditor: fresh Sonnet. Read-only audit; probes in `.lake/probes/AU-W1/` (deleted).

## 1. Pin
- Manifest `thm.exists_unique_quadrantLaw.v1`, kind theorem, state SEALED, source `paper.txt:L1427-1446`.
- Path `BipolarBusemann/Frozen/Anchors/exists_unique_quadrantLaw.lean`, export `BipolarBusemann.exists_unique_quadrantLaw`.
- Provider `BipolarBusemann.Internal.Anchors.exists_unique_quadrantLaw` / `BipolarBusemann.Internal.exists_unique_quadrantLaw`.
- `python3 -I tools/leanprobe.py abi ...` gives `71def368...8abc9`, equal to the manifest `abi_sha256`.
- `git diff 8d25a12 HEAD --stat -- BipolarBusemann/Frozen` shows only the anchor file (1 line). Every definition in the closure is byte-unchanged since the freeze, so the AU-M1-defs binding holds. `IsQuadrantLaw`, `Weights.U`, `Weights`, `nu`, `nuMass`, `c`, `ladderT/H`, `descTime`, `lawN`, `partSum`, `Step.vec` were re-read anyway.

## 2. Source reconstruction
Fix z=(x,y) in Z>=0 x Z. P^_z is the law of the Markov chain with kernel p^((x1,y1),(x2,y2)) = U(x2)/U(x1) nu(x2-x1,y2-y1) on Z>=0 x Z (3.3). Equivalently (3.4), the n-step law is the free law weighted by U(L(n))/U(x) 1{L(j)>=0, j<=n}. U(x)=sum_k P_0[H_k<=x] (3.2), U(0)=1. The statement is: for each x, this law exists and is unique. The law of the step sequence does not depend on y.

Lean: `forall (W : Weights) (x : N), exists! mu : Measure (N -> Step), IsProbabilityMeasure mu /\ IsQuadrantLaw W x mu`.

- `IsQuadrantLaw`: for every word w, mu(cylinder of w) = [all partial L-sums x+L_w(j) >= 0] * (prod nu{w_i}) * U(x+L_w(n))/U(x). This is exactly the telescoped (3.3), i.e. (3.4) as a prefix formula. `toNat` is harmless: it is only used when x+L_w(n)>=0 by the guard. Cylinders and the word product are the right prefix identification, and they determine a probability measure on the discrete product sigma-algebra (pi-system argument, `ext_of_cyl`).
- `Weights.U x` = sum over k of lawN{exists h, ladderH k = some h and h <= x}, with `lawN` = infinite product of nu. `ladderT` follows (3.1): T_0=0, T_{k+1}=min{j>T_k: L(j)<L(T_k)} (`descTime`), H_k=-L(T_k), `none` when T_k is infinite. This matches (3.1)-(3.2) and includes T_k<infinity in the event. The k=0 term is 1 and the k>=1 terms vanish at x=0 (H_k>=k), so U(0)=1 (probe below).
- `nuMass`: east -> c, face x y -> c * omega_{y+1,x+1}, c=(1+sum omega)^-1, matching (1.7)-(1.8) (checked against the pdftotext lines L244-251). `Step.vec`: east=(1,-1), face x y=(-x,y), matching (1.6). `Weights` fields: nonDiag=(1.3), sum_left/sum_right=(1.4) with ((a-1) as natural number), moment=(1.5) with eta>0. These are the paper's standing assumptions.
- Absence of the start height y of R^: legitimate. The L-step law and weights do not involve y, and the type is the step sequence.
- Uniqueness among probability measures is the right reading of "the law". The paper does not state harmonicity of U (source-audit P1), but existence of a probability measure with these cylinder masses is exactly equivalent to it, so the theorem gives it for free.

## 3. Five-bin binder table
| Binder | Expansion | Bin | Citation |
|---|---|---|---|
| `W : Weights` | `omega : N+ -> N+ -> R>=0` | TYPING | (1.1) |
| | `eta : R`, `eta_pos` | STANDING | (1.5) "some eta>0", fixed constant |
| | `nonDiag` | STANDING | (1.3) |
| | `sum_left`, `sum_right` | STANDING | (1.4) |
| | `moment` | STANDING | (1.5) |
| `x : N` | start height | SOURCE | z=(x,y) in Z>=0 x Z |
| instance `MeasurableSpace Step` | discrete sigma-algebra on the countable I | TYPING | (1.6) |
| (measure `mu`, bound by exists!) | the unknown | n/a (bound variable) | |

Counts: SOURCE 1, STANDING 5, TYPING 2, RULED 0, EXCESS 0. No hidden bundle: `Weights` is the only project structure and was expanded fully. DECLARATION_FIDELITY: PASS.

## 4. Inhabitation and consumption (probes, deleted)
All compile (`lake env lean`), no sorry:
- exact-type `example (W : Weights) (x : N) : exists! mu, ... := BipolarBusemann.exists_unique_quadrantLaw W x`: OK.
- `(exists_unique_quadrantLaw W x).exists` gives a probability measure satisfying `IsQuadrantLaw`: OK for all W, x.
- `1 <= W.U x /\ W.U x != top` for all x (via `U_natCast`, `one_le_renewalU`), so division by `U x` is meaningful: OK. `W.U 0 = 1` via `renewalU_zero`: OK.
- `Nonempty Weights`: an explicit instance, omega_{2,3}=omega_{3,2}=1/3, eta=1, with all five fields proved (no sorry; axioms `propext, Classical.choice, Quot.sound`). So the quantification over W is not vacuous.
INHABITATION: PASS.

## 5. Seal and axioms
- `git diff 8d25a12 b0f4ef4 -- Frozen/Anchors/exists_unique_quadrantLaw.lean`: one line, the proof `by sorry` becomes `by exact BipolarBusemann.Internal.exists_unique_quadrantLaw W x`. Prefix/suffix hashes are in the manifest.
- `lake build BipolarBusemann.Frozen.Anchors.exists_unique_quadrantLaw`: success (only a long-line style warning on the docstring).
- `leanprobe axioms`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.
SEAL: PASS. AXIOMS: PASS.

## 6. Provider sanity
- Provider = `Internal/Walk/{StepBasic,StepLaw,Renewal,QuadrantLaw}` plus `Infrastructure/Walk/CondWalk` and `Fluct`. The imports are Frozen definition files (Walk/*, Infinite/*, Quadrant/IsQuadrantLaw) only. `grep Frozen.Anchors|Internal.Anchors` in Internal/Walk and Infrastructure/Walk: no hits, so no draft anchor or other provider is imported (`Lemmas.lean`, which imports quadA/B, is not on this anchor's chain). No sorry/admit/axiom/native_decide in those trees.
- The `SkipFreeStepLaw (W.nu.map Lstep)` instance is derived from the `Weights` fields: `pos_one` from c>0 and the east mass, `integrable_sq` and `integral_id` from `moment`, `sum_left`, `sum_right`. No extra hypothesis. `U_natCast` and `U_eq_renewalU` identify frozen `W.U` with generic `renewalU`, via `map_lawN`, `ladderT_iff_ladderTime` and `frozenEvent_eq`. They are proved, not assumed.
- `rhs_eq_wordDens`, `partSum_eq_wordSum` and `cylW_listWord` are proved, so the cylinder and `partSum` identifications are correct. Uniqueness: `ext_of_cyl` on prefix cylinders.
- Prop packages: `SkipFreeStepLaw` (instance for every W), `RStepData` (`rstepData_nu`), `RenewalData` (generic, applied to concrete data inside the proof), `DepFun` (a predicate, not an assumption package). All are discharged by real objects.

## Findings
None blocking. Minor, informational only:
1. The docstring of the frozen theorem is over 100 chars (linter warning only).
2. Paper's "conditioning in the sense of [BD94]" is not formalized; the h-transform is the definition (S3 P2/Q1, accepted convention). Equivalence is not needed.

DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 1, STANDING 5, TYPING 2, RULED 0, EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
