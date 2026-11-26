# AU-M1-anchors: independent pre-approval audit of the 35 theorem anchors

Auditor: fresh Sonnet agent, 2026-11-26 (brief `briefs/AU-M1-anchors.md`, skill `lean-statement-audit`, pre-approval mode).
Pinned candidate: `.lake/probes/surface/Surface.lean`, sha256 `c920567252072780d45022e71759541b6a7c86e91eec4a8db4ea0772e766f625`
(recomputed: match), 35 `theorem` declarations (`grep -c`: 35), all with `by sorry`. Elaboration re-run on a copy
(`lake env lean .lake/probes/auA/S.lean`): only the 35 `declaration uses sorry` warnings.

Method. (1) Paper statements read from `source/busemann.pdf` pp. 3-9, 10-43 (Defs 1.1-1.5, Thms 1.6-1.7, Prop 1.8, Thm 2.5, Cor 2.6,
Prop 2.11, Lemmas 2.13-2.15, 2.18, 2.19, Defs 3.1-3.5, Prop 3.3, Lemmas 3.6, 3.11, 3.14, Props 3.7, 4.1, Lemmas 4.7, 4.12) BEFORE the candidate;
quantifier order, premises, conclusions, witness scope reconstructed. (2) ERRATA rulings, then the candidate, definitions expanded
(`Weights`, `IsQuadrantLaw`, `Weights.U`, `IsBusemann`, `BusemannExists(Along)`, `Admissible`, `XDPKind.fin?`, `xk`/`xWest`/`xEast`, `yVtx`/`zVtx`,
`leftPart?`/`rightPart?`/`geodLen?` and the `IsLeftPart`/`IsRightPart`/`IsLeftmostGeodesic` chain, `SideDarts`/`LeftFaces`, `IsQMostGeodesic`/`IsInfGeodesic`,
`SideEdgesHalf`, `qSideMap`, `hatMap`/`hatMap'`, `sliceG`/`sliceH`/`sliceMap`/`coalescence?`, `firstBead`/`firstCutIdx`, `CutVertex`, `ballOfPlane`/`ballOfSub`/`localOfRel`,
`LocalMap`, `IsPlaneLaw`, `lawMnRooted`, `ulTimes`/`urTimes`/`lrTimes`/`pathTimes`, `diffusiveWalk`/`conditionedLimitPath`, `Weights.massMn/lawMn/massMLR/lawMLR`).
(3) Only then `ANCHORS.md` (RC-1..RC-20, open questions). Not audited here (covered by AU-carriers / AU-carriers-2, S1, oracles): the faithfulness of the
`KState` state machine to Definition 2.3, `KIso`, `wf` fencing, `KState.leftOut`-family rules.

## 1. Verdict table

| # | anchor | verdict | one-line reason |
|---|---|---|---|
| 1 | `thm_1_6` | ACCEPT | exact Thm 1.6 (+AUTO-8 `x_k` exist); `∃!` U on one a.s. event; K = ℤ |
| 2 | `thm_1_7_i` | ACCEPT | independence of `X(k)-X(k-1)`, `k∈ℤ`, mutual (`iIndepFun`), every measurable a.s.-Busemann X (AUTO-5) |
| 3 | `thm_1_7_ii` | ACCEPT | same-law for `k≥1` and for `k≤0` separately; as printed |
| 4 | `thm_1_7_iii` | ACCEPT | a.s. for all `k≥1`, LDP `≤-1`, SDP `≥-1` |
| 5 | `thm_1_7_iv` | ACCEPT | `¬∃c, support = {c}` is equivalent to "not a.s. constant" on ℤ |
| 6 | `prop_1_8_exists_y` | ACCEPT | `y_k` exist, `K = ℤ≥0`, Busemann function exists |
| 7 | `prop_1_8_exists_z` | ACCEPT | same for `z_k` (`z_0 = x_{-1}`) |
| 8 | `prop_1_8_i` | ACCEPT | independence of `Y(k)-Y(k-1)`, `k≥1` |
| 9 | `prop_1_8_ii` | ACCEPT | "stationary" = identically distributed (S1-P7); with (i) this is exactly strict stationarity |
| 10 | `prop_1_8_iii` | ACCEPT | as 1.7(iii) |
| 11 | `prop_1_8_iv` | ACCEPT | as 1.7(iv) |
| 12 | `prop_1_8_v` | ACCEPT | independence of the sequences `(Y(k))_{k≥0}`, `(X(k))_{k≥0}` in `ℕ→ℤ` |
| 13 | `prop_1_8_law_z` | ACCEPT | `Y_{-1} =ᵈ Y` as random elements of `ℕ→ℤ` |
| 14 | `thm_2_5` | ACCEPT | the two `∃!` say: relation is the graph of a function ConeWalk→M_{n,ℓ,r} and of its inverse |
| 15 | `cor_2_6` | ACCEPT | per-class `cond` law, `C>0`, `C = P[E]/c^{n-1}`; classes are disjoint (Thm 2.5) so the law is the image law |
| 16 | `prop_2_11_exists` | ACCEPT | `∃ℓ r (n_k) c₁ c₂ α` in the printed order, E-cand-2 applied |
| 17 | `prop_2_11_limit` | ACCEPT | one μ for all "aforementioned" `(ℓ,r,{n_k})`; uniform-edge rooting verified; weak convergence |
| 18 | `prop_2_11_limit_properties` | ACCEPT | a.s. defined, locally planar, infinite, acyclic, every vertex has in- and out-edge |
| 19 | `lemma_2_13_boundaries` | ACCEPT-WITH-FIX | (a) `∂̄_R M_{-j,n} ↑ β_n^R` loses "every UR edge becomes an edge"; (b) the LL clause (`∂_L M_{n,j} ↑ β_n^L`) has no link to `β_n^L` except existence; make the positional identification explicit |
| 20 | `lemma_2_13_submap` | ACCEPT | faces/edges identification as printed; vertices implied (Q5); rotation-system agreement is an RC for the author |
| 21 | `lemma_2_14` | ACCEPT | `μ.map mirror = μ'` for the cylinder-characterized laws; non-vacuous via Prop 2.11 for `W` and `W.dual` |
| 22 | `lemma_2_15_right` | ACCEPT | a.s. ∀ vertex pairs: paths exist and merge, `s,t ≥ 0` |
| 23 | `lemma_2_15_left` | ACCEPT | same, leftmost |
| 24 | `lemma_2_18` | ACCEPT | `C_r = P[E(r)] ∈ (0,1)`, class law (2.16), `M(r) ∈ M_r` a.s. |
| 25 | `lemma_2_19_leftmost` | ACCEPT-WITH-FIX | `leftPart?`, `rightPart?`, `geodLen?` are `Option`: as stated the conclusion is satisfied if they were all `none`; add a.s. `isSome` |
| 26 | `lemma_2_19_rightmost` | ACCEPT-WITH-FIX | same |
| 27 | `exists_unique_quadrantLaw` | ACCEPT | non-vacuity of `IsQuadrantLaw` (3.3)-(3.4); `U` finite, `U(0)=1` |
| 28 | `prop_3_3` | ACCEPT | a.s. infinitely many cut vertex ids (Def 3.2 via eventual boundary lists) |
| 29 | `lemma_3_6` | ACCEPT | a.s. ∀ vertex ∃! q-most geodesic; `left` covers rightmost |
| 30 | `prop_3_7` | ACCEPT-WITH-FIX | `Option LocalMap`-valued: add a.s. `isSome` of both sides (else `none` could carry the independence) |
| 31 | `lemma_3_11` | ACCEPT | exact limit process, Mathlib `IsBrownianReal`, uniform-on-compacts Borel space; measurability checked by hand |
| 32 | `lemma_3_14` | ACCEPT | formula term by term as (3.11); no vacuity (mass equation) |
| 33 | `prop_4_1` | ACCEPT-WITH-FIX | `hatMap'` can be `none`: add a.s. `isSome` of `hatMap'`; rest as printed |
| 34 | `lemma_4_7` | ACCEPT-WITH-FIX | `sliceG : Option MapWM`: add a.s. `∀ k, isSome` |
| 35 | `lemma_4_12` | ACCEPT-WITH-FIX | same for `sliceG`, `sliceH` (`k ≥ 1`) |

Totals: 25 ACCEPT, 10 ACCEPT-WITH-FIX (19, 25, 26, 30, 33, 34, 35 are the substantive ones; the fix texts below), 0 REJECT.
All fix texts below were elaborated (with `sorry`) in `.lake/probes/auA/F.lean` (no errors).

## 2. Fix texts (exact replacement; all elaborate)

**F-A (open question 2: a.s. definedness of `Option`-valued objects; `lemma_2_19_leftmost`, `lemma_2_19_rightmost`).** Replace the binders `(h : ℕ) (A B : Set (Option MAll))`
and the conclusion `<EQ h A B>` by a conjunction; for the leftmost case

```
theorem lemma_2_19_leftmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPart? xdp ω.2).isSome ∧ (rightPart? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)), <EQ h A B> := by
```
(`<EQ h A B>` = the existing displayed `cond … = cond … * cond …`); for the rightmost case replace `leftPart?`, `rightPart?` in the first conjunct by
`leftPartOfRightmost?`, `rightPartOfRightmost?` (and keep `geodLen?`). Reason: `A`, `B` range over ALL subsets of `Option MAll`, so if `leftPart?` were
constantly `none` the conditional-independence equation holds trivially (`M^L` constant). The paper's `M^L`, `M^R`, `|P|` are objects, not options.
(An `∀ ω : MLR ℓ r` version is also true mathematically; the a.s. form is the minimal one that closes the gap.)

**F-B (`prop_3_7`).** Conclusion becomes
```
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ
```
(`isSome` includes that the unique leftmost geodesic from `x_0` exists, i.e. `qGeod left xdp ζ 0` is `some`, and that `ballOfSub` found its unique limit).

**F-C (`prop_4_1`).** Insert, between the first and second conjunct, `(∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome) ∧` (the second conjunct, a.s. `hatMap` defined, is already there).

**F-D (`lemma_4_7`).** Prepend the conjunct `(∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧` to the existing conjunction (the whole conclusion
becomes `A ∧ iIndep ∧ (∀ k ≥ 1, …) ∧ (∀ k ≤ 0, …)`, associativity as written in `F.lean`).

**F-E (`lemma_4_12`).** Prepend `(∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧ (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧`.

**F-F (`lemma_2_13_boundaries`, two additions; elaborated as `fix_lemma_2_13_extra`).** Add to the conjunction, under the same `∀ᵐ ξ, ∀ n`:
```
(∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
    ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t) ∧                              -- every UR edge becomes an edge
(∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e) ∧           -- k-th LL edge from the east exists
(∀ k : ℕ+, ∀ t : ℤ, betaL ξ n k = some t → ∀ᶠ a in atBot,
    ((stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind (planeEdgeTime ξ a (n - a).toNat) = some t)  -- positional link to β_n^L
```
The first conjunct: `urTimes` silently drops UR edges that never become active, so `⋃ urTimes = β_n^R` does not say `∂̄_R M_{-j,n} ⊆ β_n^R` (the paper's
"↑ β_n^R" does). The last two make the positional identification (open question 1) a statement: the `k`-th LL edge of `M_{n,j}` from the east corresponds to the
`(k+1)`-st UL edge from the east of a far-past start, whose time is `β_n^L(k)`. Both are TRUE (see §4, probe P1); they are not extra hypotheses.

## 3. Five-bin binder tables

Bins: S source premise; ST standing (fields of `Weights`, AUTO-7); T typing; R ruling (ID); Q quantifier of the claim; EXCESS none found anywhere.
`W : Weights` is ST in every row (fields `nonDiag` (1.3), `sum_left/sum_right` (1.4), `moment` (1.5), `η_pos`: expanded; each is a printed assumption).
`xdp : XDPKind` is S ("XDP ∈ {LDP, SDP}"). `left : Bool` is S ("q ∈ {L, R}" / "the same holds verbatim for rightmost").

| anchor | binders (bin) | S | ST | T | R | Q | EXCESS |
|---|---|---|---|---|---|---|---|
| `thm_1_6` | `W` ST, `xdp` S | 1 | 1 | 0 | 0 | 0 | 0 |
| `thm_1_7_i..iv` | `W` ST, `xdp` S, `X` T, `hX : Measurable X` T, `hB` R (AUTO-5, "X is the Busemann function as in Thm 1.6": a.s. `BusemannAlong`, whose unfolding is `∃u, x_k = u_k ∧ IsBusemann`, i.e. exactly Def 1.5(1)(2) with the AUTO-5 finiteness reading) | 1 | 1 | 2 | 1 | 0 | 0 |
| `prop_1_8_exists_y/z` | `W` ST, `xdp` S | 1 | 1 | 0 | 0 | 0 | 0 |
| `prop_1_8_i..iv, v, law_z` | `W` ST, `xdp` S, `Y`/`X`/`Y₁` T, `hY`… T, `hB…` R (AUTO-5) | 1 | 1 | 2-4 | 1-2 | 0 | 0 |
| `thm_2_5` | `n ℓ r` Q (typing of the object), `hn hℓ hr` S ("n, ℓ, r ∈ ℤ≥1") | 3 | 0 | 0 | 0 | 3 | 0 |
| `cor_2_6` | `W` ST, `n ℓ r` Q, `hn hℓ hr` S, `hP : 0 < P[E]` S ("Assume P[E(n,ℓ,r)] > 0") | 4 | 1 | 0 | 0 | 3 | 0 |
| `prop_2_11_exists` | `W` ST | 0 | 1 | 0 | 0 | 0 | 0 |
| `prop_2_11_limit` | `W` ST; inside: `ℓ r n` Q, `1≤ℓ, 1≤r, StrictMono n, 1≤n k` S, bound `∃ c₁ c₂ α…` S ("aforementioned") | 4 | 1 | 0 | 0 | 3 | 0 |
| `prop_2_11_limit_properties` | `W` ST | 0 | 1 | 0 | 0 | 0 | 0 |
| `lemma_2_13_*` | `W` ST | 0 | 1 | 0 | 0 | 0 | 0 |
| `lemma_2_14` | `W` ST, `μ μ'` T, `hμ hμ'` R (AUTO-9: cylinder characterization of the laws; AUTO-4 for mirror) | 0 | 1 | 2 | 2 | 0 | 0 |
| `lemma_2_15_*` | `W` ST | 0 | 1 | 0 | 0 | 0 | 0 |
| `lemma_2_18` | `W` ST, `r` Q, `hr` S | 1 | 1 | 0 | 0 | 1 | 0 |
| `lemma_2_19_*` | `W` ST, `xdp` S, `ℓ r` Q, `hℓ hr` S, `hC : 0 < massMLR` R (AUTO-12: the object M exists only for `C_{ℓ,r}>0`; implies "M_{ℓ,r} nonempty"), `h A B` Q | 3 | 1 | 0 | 1 | 3 | 0 |
| `exists_unique_quadrantLaw` | `W` ST, `x` Q | 0 | 1 | 0 | 0 | 1 | 0 |
| `prop_3_3`, `lemma_3_6`, `prop_3_7` | `W` ST, `μ` T, `hμ : IsQuadrantLaw W 0 μ` R (Q1: manuscript-defined predicate (3.3)-(3.4); satisfiability = `exists_unique_quadrantLaw`), `xdp left` S | 2 | 1 | 1 | 1 | 0 | 0 |
| `lemma_3_11` | `W` ST, `μ` T, `[IsProbabilityMeasure μ]` T (implied by `hμ`: empty word gives `U(0)/U(0)=1`), `hμ` R, `Ω' P`, `[IsProbabilityMeasure P]`, `B` T, `hB : IsBrownianReal` T, `hcont` T (continuous modification; the law of the limit is the same), `hind` T | 0 | 1 | 6 | 1 | 0 | 0 |
| `lemma_3_14` | `W` ST, `μ` T, `hμ` R, `n ℓ r M` Q (the bead), `hM : IsBead M.1` S ("let 𝔡 be a finite bead") | 1 | 1 | 1 | 1 | 4 | 0 |
| `prop_4_1` | `W` ST, `n` Q; inside `μ` with `IsQuadrantLaw W 0 μ` R, `r c` Q | 0 | 1 | 0 | 1 | 3 | 0 |
| `lemma_4_7`, `lemma_4_12` | `W` ST, `xdp left` S | 2 | 1 | 0 | 0 | 0 | 0 |

No binder is EXCESS. No convenience hypothesis, no estimate, no gate. Bundles expanded: `IsQuadrantLaw` (one equation per word; for `w = []` it gives
`μ univ = 1`), `BusemannAlong` (above), `Weights` (five fields, all printed), `IsPlaneLaw` (cylinder equation). Hard rule 3 satisfiability lemmas exist for the
two Prop packages: `IsQuadrantLaw` ↔ `exists_unique_quadrantLaw`; `IsPlaneLaw` ↔ `prop_2_11_limit` (∃ μ with it) and `prop_2_11_limit_properties`.

## 4. Findings per anchor (refute-first)

### Theorem 1.6, Theorem 1.7(i)-(iv), Proposition 1.8
Reconstruction: Def 1.5 "exists a.s." = (1) ∃ distinct `w_j` with `u_k →` `w_j` eventually, for each k; (2) ∃! U with `U(0)=0` and (1.12) for every admissible w, all k,k',
for j large. Lean: `BusemannExists` = `(∃ w, Admissible) ∧ ∃! U, IsBusemann`, `IsBusemann` quantifies over EVERY admissible w and `k k' : K`, `∀ᶠ j`: matches. The only
addition is the finiteness of the two XDP values (AUTO-5): it is a strengthening for Thm 1.6/Prop 1.8-exists, and for the "X is the Busemann function" hypotheses it
only excludes `∞-∞` situations the paper's (1.12) cannot mean. K = ℤ (Thm 1.6) and `Set.Ici 0` (Prop 1.8), both "sub-interval of ℤ containing 0". `x_k` enumeration
(`xk`): `x_0 = λ_0^-`, `x_1 = λ_0^+`, west vertices without outgoing edge skipped, east ones all present a.s. (printed above Thm 1.6). The conclusion "x_k exists for all k"
is a strengthening (AUTO-8). `yVtx`: leftmost path from `x_0 = λ_0^-` (`endId ζ 0 false`), `zVtx`: from `x_{-1} = xWest ζ 1`: as printed. The graph is `HalfPlane ζ` with
present edges only (`IsActiveEdge`): edges of `M_{0,∞}` are `{λ_k, k ≥ 0}` (Def 1.4, Lemma 2.13).
Quantifiers: (i)-(iv) are each `∀ X measurable, a.s. Busemann → property`; the paper's single X satisfies all four, a conjunction over a universally quantified X, so the split
loses no witness. Properties are invariant under a.s.-equal versions (laws, a.s. bounds), so "every measurable version" is not stronger than the paper's "the Busemann function".
(ii): `k ≥ 1` vs `X(1)-X(0)` and `k ≤ 0` vs `X(0)-X(-1)`: printed. (iii): two implications on `xdp`: printed. (iv): `Measure.support` of the law of `X(1)` on the discrete ℤ is
`{c}` iff a.s. constant; non-empty for a probability measure: printed. Prop 1.8(ii) "stationary": under (i) (a separate anchor) identically distributed + independent = strictly
stationary, so the conjunction of the anchors is the paper's statement. (v): both sequences are random elements of `ℕ → ℤ` (product σ-algebra), `X|[0,∞)` indexed by `ℕ ⊂ ℤ`: printed.
Residual: Thm 1.7 and Prop 1.8(i)-(v) are vacuous if no measurable version exists. One exists mathematically (the a.s. unique U is a limit of measurable XDP differences along a
measurable admissible sequence), but the anchors do not assert it. Recommendation (not a fix; author's choice): optionally strengthen `thm_1_6` to also conclude
`∃ X, Measurable X ∧ ∀ᵐ ξ, BusemannAlong …`, which removes the vacuity possibility for the whole 1.7 family at the price of a statement stronger than the paper's Thm 1.6.
Open question 3: see §5.

### Theorem 2.5, Corollary 2.6
`ConeWalk`: `w.length + 1 = n`, start `(0,0)`, `partSum` end `(ℓ-1, 1-r)`, all partial sums in `[0,∞)×[1-r,∞)` (j = 0..n-1): printed (2.3) / Thm 2.5. `Mnlr n ℓ r`: bipolar
(no missing, planar, acyclic, unique source/sink on the external face), `leftLen = ℓ` counts present tail darts on the outer face (edges oriented with the outer face on their
left: Def 2.2), `rightLen = r`, `n` edges = `2n` darts, up to `DIso` (rotation- and orientation-preserving, outer-face-preserving). Two `∃!` = a bijection. Cor 2.6: `coneEvent`
carries `1 ≤ n`, `Zwalk … (n-1) = (ℓ-1, 1-r)` and the cone for `0 ≤ j ≤ n-1`: (2.3). `walkPrefix ξ (n-1)` = increments `ξ 1 … ξ (n-1)`: `Z|[0,n-1]` with `Z(0) = 0`. The classes `{KReps (runSteps …) c}`
are pairwise disjoint (a state `KIso` to two classes forces an isomorphism) so "per-class `cond` = `lawMn {c}` for all c" is the law of the image (and `lawMn` is a probability
measure since `0 < massMn`). `c^(n-1)` in `ℝ≥0∞` with `c ≤ 1`, nonzero: fine.

### Proposition 2.11 (three anchors), open question on uniform edge rooting
Statement 1: `∃ ℓ r ≥ 1, ∃ {n_k} strictly increasing positive, ∃ c₁ c₂ > 0, α ∈ (0,1), ∀ k, ofReal(c₁ exp(-c₂ n_k^α)) ≤ lawZ(coneEvent (n_k) ℓ r)`: printed order (constants depend on Ω, ℓ, r and
the sequence), E-cand-2 applied, nontrivial (`α<1`). Statement 2: "for any aforementioned ℓ, r, {n_k}" is a UNIVERSAL over the triples satisfying the statement-1 property;
`prop_2_11_limit` has exactly that hypothesis, a single `μ` quantified first (so independence of choices is encoded), `ν k := lawMnRooted (n k) ℓ r` required to be a probability measure
(follows from the bound: `P[E] > 0` ⇒ `0 < massMn` by Cor 2.6). `lawMnRooted` verified term by term: `Cn⁻¹ ∑_c w(c) · (1/|fibre|) ∑_{M ∈ fibre} (1/n) ∑_{edge e of M} δ_{(M, tail dart of e)}`; the
number of tail non-missing darts is `n` (bipolar, no missing), so the inner average is the uniform measure on edges and the outer weights give `P[M_n = c] = w(c)/C`; normalization per class (not
per representative) makes it independent of the labelled-representative count. Root = tail dart of the root edge = Lean `ballOfPlane ξ 0` root (`2 * lamId`), consistent on both sides.
Topology: `localClassTopology` on `LocalMap`, `Tendsto … (𝓝 μ)` in `ProbabilityMeasure` = convergence in law = convergence of random rooted maps in the BS topology. `IsPlaneLaw`
= cylinder probabilities of the walk-built map; cylinders form a π-system generating the Borel σ-algebra (AU-carriers-2), so μ is determined. Statement 3 supplies a.s. definedness (the
sum over `c` of the cylinder equation then gives total mass 1, but only if the events are measurable; statement 3 states definedness directly, so nothing depends on this) and the properties of the
limit "infinite bipolar-oriented map with no sink and no source": locally planar + infinite (stub balls), acyclic (no non-trivial loop in `Quiver.Path v v`), no source/sink (every vertex has an in- and out-edge). Three-way
split carries no shared existential witness ((ℓ, r, n_k) of statement 1 are universally re-introduced in statement 2). ACCEPT.

### Lemma 2.13 (two anchors) — FIX F-F, open questions 1 and 5
Reconstruction: first part = (2.11): four families increasing, `λ_n` ∉ LL, UR; `λ_n ∈` nonempty LR, UL; `LL ↑ β_n^L`, `LR ↑ {λ_n}∪β_n^R`, `UL ↑ {λ_n}∪β_n^L`, `UR ↑ β_n^R`.
Lean: LR, UL, UR as sets of times with set-equality of the union to the printed target (nontrivial: the `betaR`/`betaL` times come from separately defined limits `planeLim`); monotone,
`n ∉`, `n ∈ nonempty` as printed; existence of `β_n^L(k)`, all `k`, as a conjunct. Two weaknesses:
(a) `urTimes` keeps only UR ids that eventually become active (`evLim … = some t`); an UR edge that never becomes an edge is not counted, so `⋃ urTimes = β_n^R` does not exclude edges of
`∂̄_R M_{-j,n}` that are not in `β_n^R`. (Paper: "sets of edges … ↑ β_n^R"; also Remark 2.10: none remains on the upper-right boundary.) Fix: first line of F-F.
(b) LL: the only constraints on `(stage ξ n j).LL` are monotonicity, `λ_n ∉`, and unbounded length; `β_n^L` appears only through `∃ t, betaL ξ n k = some t`. There is no link between the k-th
LL edge and `β_n^L(k)`; the comment's "positional identification (Def 2.9)" is not part of the statement. Open question 1 — decision: ACCEPT the positional identification as the reading (the carriers
have no cross-start identification of missing edges) BUT state it: F-F lines 2-3.
Evidence that the positional identification is the true one (probe P1): for random bi-infinite walks (LCG, steps `east` w.p. 0.4, `face x y`, x,y ∈ {0..3}), start `a = -4000`, `n = 0`, `j = 80`,
12 seeds, I mapped each missing LL edge `e` of `stage ξ n j` to the edge of `stage ξ a (n-a+j)` occupying the same position in the right-boundary list of the same face step (the embedding of
Def 2.9: faces are shared, missing edges of the shorter start are the consumed UL edges of the longer start); the images of `LL.reverse` (east → west) equalled
`(UL of stage ξ a (n-a)).reverse.drop 1` on the whole comparable prefix in all 12 seeds (8 seeds with a nonempty comparable prefix, lengths 1-18; 4 had `UL(a,n)` of length 1 so nothing to compare): no
counterexample. Also (induction on the procedure) the new missing edges are prepended to LL west of all older ones and correspond to the next UL edges west of those already consumed. So the
claim "`k`-th LL edge from the east ↔ `β_n^L(k)`" is the correct identification, and F-F's third line is true.
Second anchor: faces: `LeftFacesPlane (pathTimes n) = {j > n, face step}`, right `{j ≤ n}` (east steps create no face); edges: `{t ≥ n}` equals path edges `λ_n, β_n^R` ∪ edges not on `β_n^L` bordering a left face; symmetric for
M_{-∞,n}; sign conditions on `β_n^L` (<n), `β_n^R` (>n) = flags. This is the paper's statement as identification of index sets (edges of `M_{n,∞}` are `{λ_t, t ≥ n}`, Def 2.9). Open question 5: vertices —
decision: NOT needed. A submap with missing edges (Def 2.1) is determined by its edges (present or missing) and faces; the vertices of `M_{n,∞}` are the endpoints of its edges (present or missing),
which includes the `β_n^L` vertices (endpoints of the missing edges), and every path vertex is an endpoint of a path edge. RC to flag to the author: the second part states equality of edge and face
index sets of `M_{n,∞}` and the left region of `M_{-∞,∞}`, not an isomorphism of rotation systems (the stage maps embed in each other by the definition of Def 2.9, so this is not a hole, but it is a reading).

### Lemma 2.14, Lemma 2.15
2.14: orientation-reversing homeomorphisms act as the mirror (AUTO-4): `rot ↦ rot⁻¹`, `edgeInv`, `missing`, `tail` and root dart kept (orientation of edges is preserved by φ, the root edge's tail stays the tail).
`Ω* = dual` is `ω*_{a,b} = ω_{b,a}` with `ν*(−x,y) = ν(−y,x)`: verified from (1.8): `ν*(−x,y) = c ω_{x+1,y+1} = c ω*_{y+1,x+1}`. Conclusion `μ.map mirror = μ'` for cylinder-characterized laws:
the same as "the image is the Ω*-weighted infinite map". Non-vacuity: Prop 2.11 for `W` and `W.dual` (every `Weights` is allowed). 2.15: vertices by representatives `(j,σ)` (every vertex of M_{-∞,∞} is an endpoint of some `λ_j`); all
pairs; path existence `isSome` conjunct (presupposed by the paper), merging `∃ s t ≥ 0, P_x(s+n) = P_y(t+n) ∀ n` (0-indexed edges; same as the paper's `s,t ∈ ℤ≥0`). Rep-independence is a lemma; the Lean statement is at
least as strong on the representatives. Leftmost: separate anchor, same text.

### Lemma 2.18, Lemma 2.19 — FIX F-A
2.18: `E(r)` with `τ_r = ⊤` read as "all n" (a.s. irrelevant); the displayed law per class (`c^n ∏ω^f / P[E(r)]`, `n = s(m)`), `P[E(r)] ∈ (0,1)`, and the "otherwise 0" clause as `cond … = 0` for the complement
(which includes `τ_r = ⊤`). Lemma 2.19 (open question on elementary conditional-independence form): the paper's "conditionally independent given |P|" for a discrete conditioning variable means: for every `h` with `P[|P|=h] > 0`,
`P[M^L ∈ A, M^R ∈ B | |P|=h] = P[M^L∈A | |P|=h] P[M^R∈B | |P|=h]` for all `A,B`. The Lean statement is that, for all `h A B`; for `P[|P|=h]=0` both sides are `0 = 0·0`. Equivalent. Premise `0 < massMLR`
(AUTO-12): the object `M` of Def 2.17 exists only for `C_{ℓ,r} > 0` (footnote 11), so this is the premise in the paper; `massMLR < ∞` is a theorem (Lemma 2.18: if it were `⊤`, `lawMLR = 0` and the equation reads `0=0`, so nothing hides).
Definitions: `leftPart?` is `some x` iff the class `x` of the restriction to the CLOSED LEFT side of the leftmost XDP geodesic (the unique XDP geodesic with every XDP geodesic in its closed right side) is uniquely determined, with the face to the
right of `P` becoming external (the reversed `P`-darts are on the outer face of the restriction); `rightPart?` symmetric. `LeftFaces` = faces reachable from the left faces of `P`-darts by dual adjacency across non-`P`, non-external
edges: the left region (a union of discs each adjacent to `P`). Defect: `none` is a value of `Option MAll` and `A, B` are arbitrary subsets, so the equation is satisfied if `leftPart?` is constantly `none`, and, more generally, for any junk where the
three options are `none` on a set of positive measure the content is partially lost. Hence F-A. The rightmost anchor needed the same.

### Quadrant map block: `exists_unique_quadrantLaw`, Prop 3.3, Lemma 3.6, Prop 3.7, Lemma 3.14 — FIX F-B
`Weights.U` = `∑_k P_0[H_k ≤ x]` with `H_k = -L(T_k)`, `T_{k+1}` = least `j > T_k` with `L(j) < L(T_k)`: (3.1)-(3.2). `U(0)=1` (`H_k ≥ k`), `U(x) ≤ x+1 < ∞`. `IsQuadrantLaw W x μ`: for every word `w`, `μ(first |w| steps = w) = ∏ν(w_i) · U(x+L_w)/U(x) · 1{x + L_w(j) ≥ 0 ∀ j ≤ |w|}`: exactly (3.4) (the law of `(L̂,R̂)|[0,n]` as `P_z`-law weighted; the `y` coordinate does not enter). Unique if exists; existence is a statement
(`exists_unique_quadrantLaw`, Kolmogorov + harmonicity): the predicate is a genuine manuscript-defined characterization with its satisfiability anchor. Prop 3.3: `CutVertex` = vertex id in `leftBdyVtx` (eventual UL boundary lists, starting at `λ̂_0^-`) and in `eastVtx` (eventual LR lists
= `{λ̂_0} ∪ β̂^R`): Def 3.2 (and `λ̂_0^-` is a cut vertex, as in the "equivalently" clause). Lemma 3.6: `∀ᵐ ζ, ∀ x, ∃! p, IsQMostGeodesic`; `IsInfGeodesic` = every sub-segment `p|[a,b]` has length `XDP` of its endpoints (Def 3.5); leftmost = all other infinite geodesics from `x` lie
in the closed right side of `p` (the clause "to the left of the rightmost directed path from x" is automatic, since every directed path from `x` lies weakly left of the rightmost one). Prop 3.7: independence of `qSideMap … true/false` rooted at the source: root canonical (source, first edge of `P̂`
is the rightmost (resp. leftmost) outgoing edge of the source in `M̂^L` (resp. `M̂^R`)), so rooting is no extra information. Defect as in 2.19: `Option LocalMap` valued, `none` isolated, independence of two variables that are `none` with positive probability is not the paper's statement; F-B.
Lemma 3.14: `ν{east}^(n − Σf) ∏_{(a,b)} ν{face (b-1)(a-1)}^{f_{a,b}}` = `ν(1,-1)^{#E-#F} ∏_F ν(1-r_F, ℓ_F -1)` (type `(a,b) = (ℓ_F, r_F)`, step `(-x,y)` ↔ type `(y+1,x+1)`); `finprod`/`finsum` over face types are finite;
`0^0=1` in `ℝ≥0∞`. The bead `d` = `M : Rep n ℓ r` with `IsBead M.1`; `firstBead` is the class of the finite submap bounded by the left and right boundary segments from the source to the first cut vertex, external face = face to the left of the first left-boundary edge. The equation is a
specific positive mass, so a `none`-valued `firstBead` falsifies it (no vacuity). ACCEPT.

### Lemma 3.11
Paper: rescaled walk `n^{-1/2}(L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)` converges in law, uniform on compacts, to 2d BM of correlation ρ started at 0 conditioned to stay in `{a ≥ 0}`; equivalently `(A, ρA+√(1-ρ²)B)`. Lean: step path in
`UniformOnFun ℝ≥0 (ℝ×ℝ) {compact}`, Borel σ-algebra; limit `(√(B₀²+B₁²+B₂²), ρ A + √(1-ρ²) B₃)` for four independent standard BMs (`Mathlib.IsBrownianReal`: pre-Brownian finite-dimensional laws + a.s. continuity); `σ_L, σ_R, ρ` from `variance`, `covariance` of `ν`.
Carrier concern (non-separable ambient space): the random elements are measurable: ζ ↦ path is continuous from the product topology of `ℕ → Step` into the compact-uniform topology (two paths agreeing on the first `m` coordinates agree on `[0, m/n)`), and ω ↦ limit path takes values in the separable subspace of
continuous paths; so `AEMeasurable` holds. Distribution-convergence in this metric space is the paper's notion. `hcont` (every path continuous) only selects a continuous modification (the law of the limit is the same). `[IsProbabilityMeasure μ]` is implied by `hμ`. ACCEPT.

### Proposition 4.1 — FIX F-C
`hatMap (shiftSeq ξ n)` = the quadrant submap: edges of `M_{n,∞}` in the closed right side of `β_n` (`betaEdgesHalf`), rooted at the tail dart of `λ_n`; `hatMap'`: closed left side, `β_n` flagged missing (S4-Q1), rooted at `β_n(1)`. The flag choice is a bijective measurable
relabelling of the paper's `M̂'` (flagging the right boundary path recovers it), so independence is unaffected. Third conjunct: for every `μ` with `IsQuadrantLaw W 0 μ`, equal cylinder probabilities for `(M̂_{n,∞}, λ_n)` and `(M̂, λ̂_0)`; with the second conjunct (a.s. defined) the total mass of the left side is 1, so
the right side is defined `μ`-a.s. too. Defect: `hatMap'` may be `none`; F-C.

### Lemmas 4.7, 4.12 — FIX F-D, F-E
`sliceG left xdp ζ k`: faces strictly between `P^q_{x_{k-1}}` and `P^q_{x_k}` (right of the first, left of the second) up to the coalescence numbers `(θ_k^-, θ_k)` (the componentwise-least pair), plus the two segments; external face = the face on the left of the first edge of the first
path: Def 4.6. `sliceH` for `k ≥ 1` from `y_{k-1}, y_k` with the faces left of the first and right of the second, external face on the right: Def 4.11 and (4.6). Independence is `iIndepFun` (mutual), "all have the same law" = `IdentDistrib` to the reference index: as printed. i.i.d. = independent + identically distributed. `IndepFun` of the two
sequences as `ℕ+ → Option MapWM`: printed. Defect: `Option MapWM`-valued, a.s. `isSome` not stated (RC-20 says "it is Lemma 4.4, not an anchor": but then the anchor does not state that the `G_k` are maps).

## 5. The five open questions of `ANCHORS.md`

1. **Lemma 2.13 positional identification.** ACCEPT the positional identification, but not as a silent reading: it is true (probe P1; construction of Def 2.9) and must be a conjunct (F-F, lines 2-3). The set-equalities for UL, LR, UR are already literal.
Record RC-10 in the author packet as "cross-start identification of the missing edges of `M_{n,∞}` is positional", plus the second-part "index-set identification" reading.
2. **a.s. `isSome` conjuncts.** YES for `prop_3_7`, `lemma_4_7`, `lemma_4_12`, and also for `prop_4_1` (`hatMap'`) and `lemma_2_19_leftmost/rightmost` (`leftPart?`, `rightPart?`, `geodLen?`), see F-A..F-E. They are presupposed by the paper's statements
(the objects are maps, not options) and the pure-Lean reason is that independence/identical-distribution/`cond` equations with arbitrary event sets hold trivially for a `none`-valued variable. `lemma_3_14` and `lemma_2_15` do not need it
(they assert a specific positive mass / `isSome` already). They are mechanical (AUTO-eligible: "mechanical companions": no hypothesis added).
3. **Ambient space `ℤ → Step`.** ACCEPT. `M_{0,∞}` depends only on the increments `ξ 1, ξ 2, …`; any measurable version is a.s. equal to a function of the walk, and every conclusion (independence, laws, a.s. bounds, support) is a property of the law of the
random element and is invariant under null modifications. An abstract probability space carrying a walk with extra randomness adds no generality, because the Busemann function is a.s. a function of the walk. Optional hardening (see §4, Thm 1.6): assert existence of a measurable version.
4. **Delete `Weights.lawMnRootedBall`.** YES: `grep` shows it is no longer in `Surface.lean` (not referenced by any anchor); do not re-introduce it in the frozen surface (it also had the hidden `(2n)!` assumption).
5. **Lemma 2.13 vertices.** Not needed (see §4): vertices of a map with missing edges are the endpoints of its (present or missing) edges, all path vertices included.

## 6. Residual risks and unaudited items

* KMSW state machine (`KState.step*`, `KIso`, `wf`, `leftOut`/`rightOut`/`leftIn`/`rightIn` rules, `faceIdOfDart`) and the carrier lemmas (`ballCls_iso`, `localOfRel_unique`, `wf_step`) were NOT re-audited; every anchor is
conditional on AU-carriers/AU-carriers-2 and the oracle tests.
* Measurability of the events used in `IsPlaneLaw` (`{ξ | ∃ x, ballOfPlane ξ 0 = some x ∧ x.ball r = c}`) and of the `Option`-valued maps is assumed (as lemmas to be proved); `lawZ` of a non-measurable set is an outer measure.
* `IsBusemann` requires finite XDP values (AUTO-5); `thm_1_7`/`prop_1_8` are vacuous if no measurable version exists (not asserted anywhere; optional hardening above).
* `Lemma 3.11` limit built on any space with four independent BMs; the vendored/Mathlib Brownian motion is in Mathlib (`IsBrownianReal`), so the note "vendored later" in ANCHORS.md is moot.
* RC to show the author (not errors): AUTO-5 finiteness, RC-10 positional identification, second part of Lemma 2.13 as index-set identification, "stationary" = identically distributed in Prop 1.8(ii), AUTO-12.

## 7. Probes (all deleted at the end)

* `S.lean`: copy of the candidate; elaborates, 35 `sorry` warnings only.
* `P1.lean`: random-walk simulation (LCG, `stage` computations, `#eval`) of the positional identification LL(n,j) ↔ UL(a,n); results above (12 seeds, no counterexample). A second simulation (suffix property of UL(a,n), a = -300 vs -3000) timed out after 570 s (quadratic edge-time lookups), no result.
* `F.lean`: all fix statements F-A..F-F elaborate (only `sorry` warnings).
