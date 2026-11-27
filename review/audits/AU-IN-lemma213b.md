# AU-IN: audit of `BipolarBusemann.lemma_2_13_boundaries` (manifest `thm.lemma_2_13_boundaries.v1`)

Auditor: fresh Sonnet. Seal commit 4074145; baseline 8d25a12. Source: `source/busemann.pdf` pp. 17-18 (checked against the PDF:
underline/overline L/R of the four boundaries and (2.11) match `paper.txt:L970-978`), Def 2.9, Remark 2.10, Lemma 2.7, proof L989-1046.

## Verdict lines
- DECLARATION_FIDELITY: PASS (with FLAG-1, FLAG-2 below, both author-approved under R4/S-c)
- FIVE_BIN: SOURCE 0 explicit binders beyond `W : Weights` (itself a STANDING premise: (1.3)-(1.5)); STANDING 1 (`W`); TYPING 0; RULED 0; EXCESS 0
- INHABITATION: PASS (concrete `Weights` exhibited; `W.lawZ` is a probability measure)
- SEAL: PASS (only the proof body changed from the baseline)
- AXIOMS: propext, Classical.choice, Quot.sound; no sorryAx, nonstandard = []
- STATUS: PROVED

## 1. Pin
- `leanprobe.py abi` gives abi_sha256 (`7e3746d1227dad2b9562cdfda2bd6e48491553a2dde2d6672c156bc5002c3a85`), equal to the manifest value.
- All 21 `definition_closure` hashes of the entry that I checked in the manifest (betaL, betaR, edgeTime, endId, evLim, evLimBot, lamId, leftInPathPlane, leftInPlane, leftOutPlane, leftPathPlane, lrTimes, planeEdgeTime, planeLim, rightOutPlane, rightPathPlane, shiftSeq, stage, stageN, ulTimes, urTimes) and all KMSW/Walk entries match the files on disk (script: sha256 compare, all True).
- `git diff 8d25a12 HEAD -- Frozen/Infinite/stage.lean`: docstring range only (`L847-856` -> `L847-861`); definition body unchanged (it is in the R5 re-freeze set, hash still matches the manifest).
- `git log -- Frozen/Anchors/lemma_2_13_boundaries.lean`: 4074145 (seal), 8d25a12 (freeze). Not touched by R5.

## 2. Five-bin table (binders of the exported theorem)
| Binder | Bin | Citation |
|---|---|---|
| `(W : Weights)` (fields ω, η, η_pos, nonDiag, sum_left, sum_right, moment) | STANDING | (1.3)-(1.5), `paper.txt:L185-229`; Lemma 2.13 lives under these assumptions |
| ξ, n | bound inside the statement (`∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ`) | "Almost surely ... for all n ∈ ℤ": order of quantifiers correct (a.s. event outside, n inside) |

No Prop alias or bundle; no instance binders. Counts: SOURCE 0, STANDING 1, TYPING 0, RULED 0, EXCESS 0.

## 3. Per-conjunct source map
Notation: `LL = ∂_L`, `LR = ∂_R`, `UL = \bar∂_L`, `UR = \bar∂_R`.
| # | Lean | Source sentence | Verdict |
|---|---|---|---|
| B1 | `Monotone (j ↦ {e | e ∈ (stage ξ n j).LL})` | Lemma 2.13: "lower-left boundaries ∂_L M_{n,j} ... increasing sequences of sets" (via Lemma 2.7(2)) | faithful (edge ids are persistent for fixed start n) |
| B2 | `lamId (shiftSeq ξ n) 0 ∉ LL` for all j | "none of the sets contains λ_n" | faithful |
| B3 | `∀ k, ∀ᶠ j, k ≤ LL.length` | proof: "these sets increase to an infinite set" (L1031ff.), Remark 2.10 | proof-step, not printed in the statement; true and needed for β^L. Stronger than the printed statement, within the paper's own proof; not EXCESS (conclusion, not premise) |
| B4 | `∀ k:ℕ+, ∃ t, betaL ξ n k = some t` | the definition of β_n^L (L957-963) presupposes the path exists for all k (AUTO-8, S-b) | added presupposition, author-approved (R4) |
| U1 | `a' ≤ a ≤ n → urTimes a ⊆ urTimes a'` | "upper-right boundaries ∂R M_{-j,n} ... increasing" with a = -j (Lemma 2.7(3)) | faithful; a ranges over all integers ≤ n, a superset of j ≥ 0 / j ≥ |n| |
| U2 | `a ≤ n → n ∉ urTimes a` | "none of the sets contains λ_n" (fourth sequence) | faithful |
| U3 | `{t | ∃ a ≤ n, t ∈ urTimes a} = {t | ∃ k, betaR ξ n k = some t}` | (2.11): `\bar∂_R M_{-j,n} ↑ β_n^R` | faithful (union of increasing sets = limit); β_n^R(k), k ≥ 1 corresponds to `betaR ξ n k` |
| R1 | `j ≤ j' → lrTimes n j ⊆ lrTimes n j'` | "lower-right boundaries ∂_R M_{n,j} increasing" | faithful |
| R2 | `(lrTimes n j).Nonempty → n ∈ lrTimes n j` | "all of the non-empty sets contain λ_n" | faithful |
| R3 | `⋃_j lrTimes n j = {n} ∪ {β_n^R(k)}` | (2.11): `∂_R M_{n,j} ↑ {λ_n} ∪ β_n^R` | faithful |
| L1 | `a' ≤ a ≤ n → ulTimes a ⊆ ulTimes a'` | "upper-left boundaries \bar∂_L M_{-j,n} increasing" | faithful |
| L2 | `a ≤ n → (ulTimes a).Nonempty → n ∈ ulTimes a` | "non-empty sets contain λ_n" | faithful |
| L3 | `⋃_{a ≤ n} ulTimes a = {n} ∪ {β_n^L(k)}` | (2.11): `\bar∂_L M_{-j,n} ↑ {λ_n} ∪ β_n^L` | faithful |
| E1 | every `e ∈ (stage ξ a (n-a).toNat).UR` has an eventual time | proof, "edges in the fourth sequence ... are going to be identified with edges in the second sequence"; Remark 2.10 "no edge remains on the upper-right boundary", `\bar∂_R M_{-j,n} ↑ β_n^R` as sets of edges of M_{-∞,∞} | implicit in the printed `↑` (an element of the set must be an edge of M_{-∞,∞}); explicit formalization (F-F, R4) |
| E2 | `∀ k:ℕ+, ∀ᶠ j, LL.reverse[k-1]? = some e` | same infinitude as B3 (k-th edge from the east exists) | logically equivalent to B3 (redundant); fine |
| E3 | for `betaL ξ n k = some t`, eventually in a → -∞ the k-th (0-based `reverse[k]`, 0 = λ_n) UL edge has time t | proof: "edges in the first sequence ... identified with edges in the third sequence except λ_n"; Remark 2.10 "gluing edge by edge along their boundaries" | positional strengthening of the printed set-equality; added clause F-F, approved by R4 (S-c); evidence in AU-M1-anchors P1 |

No conjunct lacks a source sentence. The three that go beyond the printed (2.11) are B3/E2 (a proof step of the paper), B4 and E1/E3 (the identification the paper takes for granted); all have been approved under R4.

FLAG-1 (strength): E3 is a positional claim not printed in the lemma; it is TRUE per the evidence of AU-M1-anchors and proved (provider `bdy_E3`), approved (R4 S-c). Not a defect.
FLAG-2 (carrier detail): `urTimes/ulTimes/lrTimes` drop edges that have no time. For UR this is closed by E1. For UL/LR the definitions' docstrings state all their edges are non-missing, hence timed; R2/L2 ("nonempty") are therefore not weakened. (F2 of AU-M1-defs, junk for `n < a`, is guarded: every use has `a ≤ n`, and E3 uses `a → -∞` where `a < n` eventually.)

Monotonicity directions: LL, LR increase in j; UL, UR increase as a decreases (a' ≤ a gives the larger set at a'). Correct versus Lemma 2.7(2),(3).

Index shift: `betaL ξ n k = leftInPathPlane ξ (k-1) (n,false)`: k = 1 gives the leftmost incoming edge at λ_n^-, then iterates at the tail `(t,false)`. `betaR ξ n k = rightPathPlane ξ (k-1) (n,true)`: k = 1 gives the rightmost outgoing edge at λ_n^+, iterating at the head `(t,true)`. Both match L957-963. Times vs ids: `planeLim` converts the id to the time `a + i` via `edgeTime`/`lamId` before limits (`k → ∞`, then `a → -∞`), as in Def 2.9.

## 4. Inhabitation (probe, deleted)
Probe file (importing the frozen anchor and `Internal.LocalLimit.ExhaustMain`) compiled with `lake env lean`:
- `example (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ... (statement retyped from the source reconstruction) := BipolarBusemann.lemma_2_13_boundaries W` elaborates (exact type).
- `example (W : Weights) : IsProbabilityMeasure W.lawZ := inferInstance` elaborates (`instIsProbabilityMeasureLawZ`).
- A concrete `W0 : Weights` (ω_{1,2} = ω_{2,1} = 1, others 0, η = 1) was constructed; `#print axioms W0` = [propext, Classical.choice, Quot.sound]. So the a.s. statement is non-vacuous.

## 5. Seal and axioms
- `git diff 8d25a12 4074145 -- Frozen/Anchors/lemma_2_13_boundaries.lean`: a single hunk, `by sorry` -> `by exact BipolarBusemann.Internal.lemma_2_13_boundaries W`. Nothing else.
- `lake build BipolarBusemann.Frozen.Anchors.lemma_2_13_boundaries`: "Build completed successfully (18662 jobs)" (all cached).
- `python3 -I tools/leanprobe.py axioms ...`: `{"axioms": ["propext","Classical.choice","Quot.sound"], "nonstandard": []}`.

## 6. Provider sanity
- Provider `Internal/Anchors/lemma_2_13_boundaries.lean` states the same type as the anchor, derived from `lemma_2_13_boundaries_partial` (11 conjuncts), `bdy_U3`, `bdy_R3`, `bdy_B4`, `bdy_E3`, `bdy_L3`, each applied under `ae_oscZ W` (the a.s. event is *produced*: `OscZ` = the eight oscillation conditions (2.10), proved a.s. by `ae_oscZ`); no smuggled hypotheses (the final theorem has only `W`).
- `grep` of `sorry|admit|native_decide|axiom|unsafe|maxHeartbeats|opaque|implemented_by` in `Internal/Boundary/*` and the provider: no hits.
- Prop packages: `structure LQ` and `RQ` (internal invariants) have creation lemmas `LQ.init`, `RQ.activate` that supply them from the real stage maps (`good_stageN`), so they are satisfiable; `OscZ` is proved a.s. (non-vacuous). They are not premises of the exported theorem.
- Import closure of the provider (223 BipolarBusemann modules, computed from import lines) contains no DRAFT_SORRY anchor or provider module (intersection with the 44 non-sealed theorem anchors/providers is empty).
- `Internal/Boundary/*` has no direct DLQG1 import (`import DirectedDistances` grep: none); no Apache/DLQG1 copy markers, so no PROVENANCE entry is needed.
- Files are at most 170 lines each (about 2651 lines in all, under the 1500 limit).

## Findings
No failures. Notes: FLAG-1, FLAG-2 above; B3 and E2 are equivalent (harmless redundancy); the paper's "∂_R M_{-j,n}" uses j ≥ |n|, the Lean quantifies a ≤ n (superset, fine).
