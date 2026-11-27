# AU-K8: audit of sealed anchors `BipolarBusemann.cor_2_6` and `BipolarBusemann.lemma_2_18`

Auditor: fresh Sonnet (did not write the code). Skill: lean-statement-audit (sealed theorem). Read-only except this report.
Probes were in `.lake/probes/AU-K8/` and are deleted.

## Pin
- Manifest `thm.cor_2_6.v1` (`paper.txt:L719-735`) and `thm.lemma_2_18.v1` (`paper.txt:L1211-1226`), kind theorem, state SEALED,
  paths `BipolarBusemann/Frozen/Anchors/{cor_2_6,lemma_2_18}.lean`, exports `BipolarBusemann.{cor_2_6,lemma_2_18}`,
  author approval 2026-11-26, rulings R1-R4, AUTO-1..14.
- `python3 -I tools/leanprobe.py abi ...`: cor_2_6 `ba77f1a8...cacf`, lemma_2_18 `a85ce8b7...2caaa`; both equal the manifest `abi_sha256`.
- `git diff --stat 8d25a12 HEAD -- BipolarBusemann/Frozen` lists exactly five anchor files, each a proof-body change. No frozen
  definition changed since the freeze, so the AU-M1-defs bindings stand. I re-read in full: `Weights`, `Weights.c`, `Weights.nuMass`,
  `Weights.nu`, `lawZ`, `Zwalk`, `Step`, `walkPrefix`, `runSteps`, `KReps`, `coneEvent`, `eventR`, `tauR`, `Mnlr`, `weight`, `weightRep`,
  `faceCount`, `faceType`, `massMn`, `lawMn`.
- Source read from `paper.txt` and the PDF (page 22 image for (2.16)/(2.18); formulas not taken from the garbled text).

## Source reconstruction (independent)
- Cor 2.6: for n, l, r >= 1 with P[E(n,l,r)] > 0, conditionally on E, the KMSW image of Z|[0,n-1] has the law (1.2), and
  C_{n,l,r} > 0, C_{n,l,r} = P[E]/c^{n-1}. Check of the exponent: the n-1 steps each carry c; the `east` step has nu = c and
  `face x y` has c*omega_{y+1,x+1} (1.8), so P[walk] = c^{n-1} prod omega^{f}. This is consistent with S1-T1 (2.5), where the
  `c^{#(1,-1)}` factor and the `c^{#(-x,y)}` factors combine to c^{n-1}.
- Lemma 2.18: for r >= 1, conditionally on E(r), the image of Z|[0,tau_r - 1] lies in M_r and P[M(r)=m|E(r)] = c^{s(m)} prod omega^{f}/C_r,
  with C_r = P[E(r)] in (0,1). The PDF shows c^{s(m)} (not c^{s(m)-1}): by (2.17) times nu(1,-1) = c, which is (2.18). s(m) = n is the number of
  edges: the walk has length s(m)-1 (Cor 2.6).

## Anchor 1: `cor_2_6`

### Five-bin table
| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` (fields omega, eta, eta_pos, nonDiag, sum_left, sum_right, moment) | STANDING | (1.3)-(1.5); audited in AU-W1 (explicit instance there) |
| 2 | `n l r : N` | TYPING | n, l, r in Z>=1 |
| 3 | `hn : 1 <= n` | SOURCE | "Fix any n, l, r in Z>=1" |
| 4 | `hl : 1 <= l` | SOURCE | same |
| 5 | `hr : 1 <= r` | SOURCE | same |
| 6 | `hP : 0 < W.lawZ (coneEvent n l r)` | SOURCE | "Assume P[E(n,l,r)] > 0" (L720-721) |

Counts: SOURCE 4, STANDING 1, TYPING 1, RULED 0, EXCESS 0. Recursive expansion of `Weights` finds only the five standing fields. No
instance binder. No project Prop alias in the hypotheses.

### DECLARATION_FIDELITY: PASS
- Conclusion (a): for every class c : Mnlr n l r, `cond lawZ (coneEvent n l r) {xi | KReps (runSteps (walkPrefix xi (n-1))) c} = lawMn n l r {c}`.
  `walkPrefix xi (n-1)` = increments xi 1..xi(n-1) (`(range k).map (j+1)`), i.e. the n-1 increments of Z|[0,n-1] (Z(0)=0).
  `Mnlr` is a finite type (`instFiniteMnlr`), so equality on singletons determines the whole law. The statement does not use the
  weaker "almost surely in M_{n,l,r}": it is equivalent here because `KReps` is only satisfiable by classes of `Mnlr n l r` and the law
  `lawMn` of a finite type is a probability measure once the mass is positive, which is conjunct (b).
- Conclusion (b): `0 < massMn n l r`, where `massMn = tsum_c weight` in ENNReal. This is the paper's C_{n,l,r} > 0, and it is a
  conclusion, not a premise. This agrees with the paper, which derives it (the paper's "Mn,l,r non-empty" comes from the proof).
- Conclusion (c): `massMn = lawZ (coneEvent) / W.c ^ (n-1)`: exponent n-1, S1-T1-corrected (the paper's (2.6) is unaffected by S1-T1).
  `W.c` is the ENNReal constant (1+sum omega)^-1 of (1.7).
- Face-type orientation: `nuMass (face x y) = c * omega (y+1) (x+1)`, matching (1.8) `c*omega_{y+1,x+1}`. `faceType` is
  (non-tail darts, tail darts) of the face cycle = (left length a, right length b), per S1 convention 2 and AU-M1-defs. So step `face x y`
  gives a face of type (y+1, x+1), i.e. `faceCount (y+1) (x+1)`, as in L773. The proof (`Cor26Faces`/`Cor26Census`/`Cor26Weight`) derives
  `prod nu{w_j} = c^{n-1} * weight c` from exactly this identification, so a transposition would make the proved identity false for asymmetric
  omega; the identity is proved, so the orientation in the frozen definitions is internally consistent with the source.
- `coneEvent`: `1 <= n`, `Zwalk xi (n-1) = (l-1, 1-r)`, and `0 <= L(j)`, `1-r <= R(j)` for 0 <= j <= n-1; matches (2.3). The conjunct `1 <= n`
  is redundant with `hn`.

### Inhabitation (compiled transiently, deleted)
`ConnectorExample.exampleWeights` (omega_{2,3} = omega_{3,2} = 1/3, eta = 1). `coneEvent 1 1 1 = Set.univ` (proved), so
`0 < lawZ (coneEvent 1 1 1)` (probability measure), and `cor_2_6 exampleWeights 1 1 1 ..` yields `0 < massMn 1 1 1 /\ massMn 1 1 1 = 1`. The
conclusion is non-vacuous. The exact reconstructed type, with body `BipolarBusemann.cor_2_6 W n l r hn hl hr hP`, compiles. Axioms of the probe:
`propext, Classical.choice, Quot.sound`.

### SEAL
`git diff 8d25a12 a88016a -- BipolarBusemann/Frozen/Anchors/{cor_2_6,lemma_2_18}.lean`: for each file exactly one line changes,
`by sorry` -> `by exact BipolarBusemann.Internal.cor_2_6 W n l r hn hl hr hP` (resp. `Internal.lemma_2_18 W r hr`). Prefix, statement and suffix are identical.
`lake build BipolarBusemann.Frozen.Anchors.cor_2_6 BipolarBusemann.Frozen.Anchors.lemma_2_18`: build completed (warm, 3 s; only a long-line style warning in the lemma_2_18 docstring/statement line).

### AXIOMS
`python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.cor_2_6 BipolarBusemann.cor_2_6`:
`["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.

### Provider sanity
`Internal/Anchors/cor_2_6.lean` states exactly the frozen type and returns `Cor26.cor26_main W hn hl hr hP`. `Cor26*` files (1.0-200 lines each): no
`sorry`/`axiom`/`opaque`/`native_decide`/heartbeat override (grep). Imports are Frozen definition modules, sealed `Thm25Main`/`Thm25Iso` (thm_2_5 is
SEALED and AU-K PROVED), `Internal.LocalLimit.AssemblyTransfer` (generic, non-anchor) and other Internal modules; no `Frozen.Anchors.*` import, no draft provider.
No assumed hypothesis.

STATUS (cor_2_6): PROVED

## Anchor 2: `lemma_2_18`

### Five-bin table
| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `W : Weights` | STANDING | (1.3)-(1.5) |
| 2 | `r : N` | TYPING | r in Z>=1 |
| 3 | `hr : 1 <= r` | SOURCE | "Fix any r in Z>=1" |
| 4 | (inner) `l n : N`, `c : Mnlr n l r` | TYPING | universally quantified in the conclusion, indexes the class set M_r = U_l M_{l,r} (here and n) |

Counts: SOURCE 1, STANDING 1, TYPING 2, RULED 0, EXCESS 0. No instance binder.

### DECLARATION_FIDELITY: PASS
- (2.16) with s(m) = n: for every (l, n, c : Mnlr n l r), `cond lawZ (eventR r) {xi | exists k, tauR r xi = k /\ KReps (runSteps (walkPrefix xi (k-1))) c} = W.c^n * weight c / lawZ (eventR r)`.
  Matches the PDF (2.16)/(2.18): `(1/C_r) c^{s(m)} prod omega^{f}` with C_r = P[E(r)]; exponent n (not n-1), consistent with the extra `east` step of weight c.
  `weight W.omega c` is the (finprod over N+ x N+) product omega_{a,b}^{f_{a,b}(c)}, orientation as above.
- Stopping time: `tauR r xi = inf {n | 1 <= n /\ R(n) = -r}` in N-infinity (paper: smallest n in Z>=1 with R(n) = -r). The prefix `walkPrefix xi (k-1)` is
  the increments of Z|[0,tau_r - 1] (xi 1..xi(k-1)); tau_r >= 1 so `k-1` is a genuine subtraction. `eventR r = forall n : N, n <= tauR r xi -> 0 <= L(n)`:
  (2.15) `L(n) >= 0 for n in [0, tau_r]`; the case tau_r = infinity is read as "all n", a null set (see conjunct 3 and the provider), so it does not alter the law.
- Conjunct 1: `0 < lawZ (eventR r) /\ lawZ (eventR r) < 1` is C_r in (0,1).
- Conjunct 3 (null complement): `cond lawZ (eventR r) {xi | not exists (l n c k), tauR = k /\ KReps ... c} = 0`: this is the paper's "M(r) lies in M_r" (almost surely, and
  includes tau_r < infinity). It is strictly stronger than the paper's implicit statement, not weaker, since it also covers tau_r = infinity.
- Union over l: the classes are `Mnlr n l r` for all (l, n); the degenerate pairs (l or n zero) give empty class types or are proven by the provider; the statement would fail otherwise.
  The family `c^{s}` carries the right dependence on n via the index.
- Orientation of faces: as in Cor 2.6 (`weight` = product of `omega_{a,b}^{faceCount a b}`, face (x,y) step -> (y+1,x+1)).

### Inhabitation (compiled transiently, deleted)
Exact reconstructed type with body `BipolarBusemann.lemma_2_18 W r hr` compiles. For `exampleWeights`, r = 1: `Mnlr 1 1 1` contains a class `c` with `0 < weight c` (from
`massMn 1 1 1 = 1`), and the conditional probability of `{xi | ...c}` is positive, from `c^1 * weight c / P[E(1)] > 0` with `P[E(1)] < 1`. Probe axioms: `propext, Classical.choice, Quot.sound`.
The conclusions are therefore not vacuous.

### SEAL
As above, one-line proof-body change only. Build OK.

### AXIOMS
`python3 -I tools/leanprobe.py axioms BipolarBusemann.Frozen.Anchors.lemma_2_18 BipolarBusemann.lemma_2_18`:
`["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.

### Provider sanity
`Internal/Anchors/lemma_2_18.lean` states the frozen type verbatim and returns `Lemma218.lemma218_main W r hr`. `Lemma218{Event,Hit,Main,Final}.lean`: no `sorry` etc. (grep).
The recurrence argument in `Lemma218Hit`: `instSkipFreeStepLawNegR W : SkipFreeStepLaw (W.nu.map negR)` is derived from `Weights` fields only: `ae_le_one` by cases on `Step`;
`pos_one` from `nu {east} = c > 0`; `integrable_sq` from the `moment` field via `integrable_of_le_mom`; `integral_id` from `integral_Rstep W` (the `sum_right` field).
Then Hewitt-Savage (`infinitePi_hs_zero_one`) and `Fluct.Recurrence` give `-R` unbounded above a.s.; skip-free then hits level r (`exists_hit`), and `lawZ{tau = top} = 0` via the measure-preserving `twoToOne` map. No assumed hypothesis, no import of any anchor or draft provider
(imports: Frozen definitions, `Cor26Cyl`, sealed `Thm25Main`, `Infrastructure.Walk.Fluct.Recurrence`, `Internal.Walk.StepLaw`, `Internal.LocalLimit.*`).

STATUS (lemma_2_18): PROVED

## Verdict lines
```
cor_2_6:    DECLARATION_FIDELITY: PASS | bins SOURCE 4 STANDING 1 TYPING 1 RULED 0 EXCESS 0 | INHABITATION: PASS | SEAL: PASS | AXIOMS: PASS (propext, Classical.choice, Quot.sound) | STATUS: PROVED
lemma_2_18: DECLARATION_FIDELITY: PASS | bins SOURCE 1 STANDING 1 TYPING 2 RULED 0 EXCESS 0 | INHABITATION: PASS | SEAL: PASS | AXIOMS: PASS (propext, Classical.choice, Quot.sound) | STATUS: PROVED
```

## Findings (none blocking)
1. (FYI) `faceType` orientation is checked here by the end-to-end proof of `prod nu = c^{n-1} * weight` (it would be false for transposed asymmetric omega) and by AU-M1-defs
   / S1 convention 2, not by an independent geometric probe in this audit.
2. (FYI) `coneEvent` contains the redundant conjunct `1 <= n`; harmless because `hn` is a hypothesis.
3. (FYI) `eventR` at `tau_r = top` is read as "for all n" (the paper leaves E(r) undefined there); the null-complement conjunct and the provider's `lawZ{tau = top} = 0` make this immaterial.
4. (style) the `lemma_2_18` frozen file triggers a 100-character line warning at line 50; frozen file, not touched.
