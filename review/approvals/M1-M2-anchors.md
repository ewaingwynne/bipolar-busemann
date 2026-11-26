# M1–M2 statement packet — Appendix A: the 35 theorem anchors, verbatim

Exact text extracted from the candidate `.lake/probes/surface/Surface.lean` (sha256
`ca0e162d39f40dbbfa330f5fc5dff9722a4a181de9f0414f106d688626569a8f`, 2480 lines). Each body `by sorry` becomes the
manifest-bound DRAFT_SORRY placeholder at the freeze. Definitions used here are in the same file (265 declarations,
listed in Appendix B).

## `thm_1_6`

```lean
/-- Theorem 1.6 (`paper.txt:L379-382`; AUTO-8, AUTO-3): for `XDP ∈ {LDP, SDP}`, almost surely every boundary vertex `x_k`,
`k ∈ ℤ`, of `M_{0,∞}` (built from the walk `Z|[0,∞)`, i.e. the increments `ξ 1, ξ 2, …`) exists, and the Busemann function of
`M_{0,∞}` along `{x_k}_{k ∈ ℤ}` exists in the sense of Definition 1.5.  The second conjunct STRENGTHENS the printed statement:
there is a measurable version `X` of the Busemann function (the hypotheses `hX`, `hB` of Theorem 1.7 are satisfiable); the paper
takes the existence of a measurable version for granted (BGW26a convention). -/
theorem thm_1_6 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) := by
  sorry
```

## `thm_1_7_i`

```lean
/-- Theorem 1.7(i) (`paper.txt:L399-415`; AUTO-5): for every measurable `X` that is almost surely the Busemann function of
`M_{0,∞}` along `{x_k}_{k ∈ ℤ}`, the increments `X(k) - X(k-1)`, `k ∈ ℤ`, are independent. -/
theorem thm_1_7_i (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ := by
  sorry
```

## `thm_1_7_ii`

```lean
/-- Theorem 1.7(ii) (`paper.txt:L399-415`; AUTO-5): the increments `X(k) - X(k-1)`, `k ≥ 1`, all have the same
distribution, and the increments `X(k) - X(k-1)`, `k ≤ 0`, all have the same distribution. -/
theorem thm_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) := by
  sorry
```

## `thm_1_7_iii`

```lean
/-- Theorem 1.7(iii) (`paper.txt:L399-415`; AUTO-5): almost surely, for all `k ≥ 1`: in the LDP case
`X(k) - X(k-1) ≤ -1`, in the SDP case `X(k) - X(k-1) ≥ -1`. -/
theorem thm_1_7_iii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) := by
  sorry
```

## `thm_1_7_iv`

```lean
/-- Theorem 1.7(iv) (`paper.txt:L399-415`; AUTO-5): the support of the law of `X(1)` is not a singleton. -/
theorem thm_1_7_iv (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} := by
  sorry
```

## `prop_1_8_exists_y`

```lean
/-- Proposition 1.8, existence for `{y_k}_{k ∈ ℤ≥0}` (`paper.txt:L445-452`): for `XDP ∈ {LDP, SDP}`, almost surely the vertices
`y_k`, `k ≥ 0`, of the leftmost directed path `β_0^V` of `M_{0,∞}` from `x_0` to `∞` exist and the Busemann function `Y`
of `M_{0,∞}` along `{y_k}_{k ∈ ℤ≥0}` exists in the sense of Definition 1.5 (`K = ℤ≥0`).  The second conjunct STRENGTHENS the printed statement: there is a measurable version `Y` of the
Busemann function (the hypotheses of the other Proposition 1.8 anchors are satisfiable); the paper takes this for granted. -/
theorem prop_1_8_exists_y (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat) := by
  sorry
```

## `prop_1_8_exists_z`

```lean
/-- Proposition 1.8, existence for `{z_k}_{k ∈ ℤ≥0}` (`paper.txt:L484-486`): almost surely the vertices `z_k`, `k ≥ 0`, of the
leftmost directed path `β_{-1}^V` of `M_{0,∞}` from `x_{-1}` to `∞` exist and the Busemann function `Y_{-1}` of `M_{0,∞}` along
`{z_k}_{k ∈ ℤ≥0}` exists in the sense of Definition 1.5.  The second conjunct STRENGTHENS the printed statement: there is a measurable version `Y_{-1}` of the
Busemann function (the hypotheses of the other Proposition 1.8 anchors are satisfiable); the paper takes this for granted. -/
theorem prop_1_8_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) := by
  sorry
```

## `prop_1_8_i`

```lean
/-- Proposition 1.8(i) (`paper.txt:L445-452`; AUTO-5): for every measurable `Y` that is almost surely the Busemann function
of `M_{0,∞}` along `{y_k}_{k ≥ 0}`, the increments `Y(k) - Y(k-1)`, `k ≥ 1`, are independent. -/
theorem prop_1_8_i (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ := by
  sorry
```

## `prop_1_8_ii`

```lean
/-- Proposition 1.8(ii) (`paper.txt:L452`; AUTO-5, S1-P7: "stationary" is read as identically distributed): the increments
`Y(k) - Y(k-1)`, `k ≥ 1`, all have the same distribution. -/
theorem prop_1_8_ii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ := by
  sorry
```

## `prop_1_8_iii`

```lean
/-- Proposition 1.8(iii) (`paper.txt:L452`; AUTO-5): almost surely, for all `k ≥ 1`: in the LDP case
`Y(k) - Y(k-1) ≤ -1`, in the SDP case `Y(k) - Y(k-1) ≥ -1`. -/
theorem prop_1_8_iii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) := by
  sorry
```

## `prop_1_8_iv`

```lean
/-- Proposition 1.8(iv) (`paper.txt:L474`; AUTO-5): the support of the law of `Y(1)` is not a singleton. -/
theorem prop_1_8_iv (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} := by
  sorry
```

## `prop_1_8_v`

```lean
/-- Proposition 1.8(v) (`paper.txt:L476`; AUTO-5): for every measurable `Y` (almost surely the Busemann function along
`{y_k}_{k ≥ 0}`) and every measurable `X` (almost surely the Busemann function along `{x_k}_{k ∈ ℤ}`), the Busemann
function `Y` is independent of `X|[0,∞)`. -/
theorem prop_1_8_v (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by
  sorry
```

## `prop_1_8_law_z`

```lean
/-- Proposition 1.8, last claim (`paper.txt:L484-486`; AUTO-5): for measurable versions `Y₁` of the Busemann function `Y_{-1}`
along `{z_k}_{k ≥ 0}` and `Y` along `{y_k}_{k ≥ 0}`, `Y_{-1} =ᵈ Y` (equality in law as random elements of `ℕ → ℤ`). -/
theorem prop_1_8_law_z (W : Weights) (xdp : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ := by
  sorry
```

## `thm_2_5`

```lean
/-- Theorem 2.5 (KMSW bijection; `paper.txt:L702-708`): for every `n, ℓ, r ≥ 1` the KMSW procedure restricts to a bijection
from the cone walks (`ConeWalk n ℓ r`) to the maps `M_{n,ℓ,r}`: every cone walk is sent to exactly one class
(`KReps (runSteps w)`), and every class is the image of exactly one cone walk. -/
theorem thm_2_5 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c) := by
  sorry
```

## `cor_2_6`

```lean
/-- Corollary 2.6 (`paper.txt:L719-735`): for `n, ℓ, r ≥ 1` with `P[E(n, ℓ, r)] > 0`, conditionally on `E(n, ℓ, r)` the class
of the image of `Z|[0,n-1]` under the KMSW procedure has the law `lawMn` of Definition 1.3 (the class `c` has probability
`lawMn {c}`), the normalizing constant `C_{n,ℓ,r}` is positive and `C_{n,ℓ,r} = P[E(n, ℓ, r)] / c^{n-1}`. -/
theorem cor_2_6 (W : Weights) (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hP : 0 < W.lawZ (coneEvent n ℓ r)) :
    (∀ c : Mnlr n ℓ r,
      ProbabilityTheory.cond W.lawZ (coneEvent n ℓ r) {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
        W.lawMn n ℓ r {c}) ∧
    0 < W.massMn n ℓ r ∧ W.massMn n ℓ r = W.lawZ (coneEvent n ℓ r) / W.c ^ (n - 1) := by
  sorry
```

## `prop_2_11_exists`

```lean
/-- Proposition 2.11, first statement (`paper.txt:L918-926`): for some `ℓ, r ≥ 1` there is an infinite increasing sequence
`{n_k}` of distinct positive integers and constants `c₁, c₂ > 0`, `α ∈ (0, 1)` such that for all `k`, the event
`E(n_k, ℓ, r)` has probability at least `c₁ exp(-c₂ n_k^α)` (E-cand-2: the exponent is `n_k^α`; the sequence is indexed by
`k ≥ 0` instead of `k ≥ 1`). -/
theorem prop_2_11_exists (W : Weights) :
    ∃ ℓ r : ℕ, 1 ≤ ℓ ∧ 1 ≤ r ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r) := by
  sorry
```

## `prop_2_11_limit`

```lean
/-- Proposition 2.11, second statement (`paper.txt:L927-933`; AUTO-6, AUTO-9): there is one probability measure `μ` on
`LocalMap`, the law of the walk-built rooted map `(M_{-∞,∞}, λ_0)` (cylinder-characterized by `IsPlaneLaw`), such that for any
`ℓ, r ≥ 1` and any strictly increasing sequence `{n_k}` of positive integers satisfying the bound of the first statement
for some `c₁, c₂ > 0`, `α ∈ (0, 1)`, the laws `lawMnRooted (n_k) ℓ r` of the random map `M_{n_k}` rooted at a uniformly
chosen edge are probability measures converging to `μ` in the Benjamini-Schramm local topology.  In particular the limit
does not depend on `ℓ`, `r` and `{n_k}`. -/
theorem prop_2_11_limit (W : Weights) :
    ∃ μ : ProbabilityMeasure LocalMap, W.IsPlaneLaw (μ : Measure LocalMap) ∧
      ∀ (ℓ r : ℕ) (n : ℕ → ℕ), 1 ≤ ℓ → 1 ≤ r → StrictMono n → (∀ k, 1 ≤ n k) →
        (∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ k, ENNReal.ofReal (c₁ * Real.exp (-(c₂ * (n k : ℝ) ^ α))) ≤ W.lawZ (coneEvent (n k) ℓ r)) →
        ∃ ν : ℕ → ProbabilityMeasure LocalMap,
          (∀ k, (ν k : Measure LocalMap) = W.lawMnRooted (n k) ℓ r) ∧ Tendsto ν atTop (𝓝 μ) := by
  sorry
```

## `prop_2_11_limit_properties`

```lean
/-- Proposition 2.11, third statement (`paper.txt:L927-929`; S2-Q1): the walk-built map `(M_{-∞,∞}, λ_0)` is almost surely an
infinite locally planar rooted map (a point of `LocalMap`) with an acyclic orientation, without source and without
sink (every vertex of `M_{-∞,∞}` has an incoming and an outgoing edge, and there is no directed cycle); in particular it is
bipolar-oriented with no sink and no source. -/
theorem prop_2_11_limit_properties (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∃ x : LocalMap, ballOfPlane ξ 0 = some x ∧ x.IsLocallyPlanar ∧ x.IsInfinite) ∧
      (∀ v : Vtx ξ, (∃ w : Vtx ξ, Nonempty (w ⟶ v)) ∧ (∃ w : Vtx ξ, Nonempty (v ⟶ w))) ∧
      (∀ (v : Vtx ξ) (p : Quiver.Path v v), p.length = 0) := by
  sorry
```

## `lemma_2_13_boundaries`

```lean
/-- Lemma 2.13, first part (`paper.txt:L970-978`, (2.11); S2-P3): almost surely, for all `n ∈ ℤ`: the lower-left boundaries
`∂^L M_{n,j}` and the upper-right boundaries `∂^R M_{-j,n}` are increasing sequences of sets none of which contains `λ_n`;
the lower-right boundaries `∂^R M_{n,j}` and the upper-left boundaries `∂^L M_{-j,n}` are increasing sequences of sets of
which every non-empty one contains `λ_n`; and `∂^L M_{n,j} ↑ β_n^L`, `∂^R M_{n,j} ↑ {λ_n} ∪ β_n^R`,
`∂^L M_{-j,n} ↑ {λ_n} ∪ β_n^L`, `∂^R M_{-j,n} ↑ β_n^R`.  Sets of edges of `M_{-∞,∞}` are sets of times (`ulTimes`, `urTimes`,
`lrTimes`); the missing edges of `∂^L M_{n,j}` (which are edges `λ_t`, `t < n`) are identified with `β_n^L` position by
position, the `k`-th edge from the east with `β_n^L(k)` (Definition 2.9); the identification is stated by three added clauses
(AU-M1-anchors F-F): every upper-right edge of `M_{-j,n}` becomes an edge (so `∂^R M_{-j,n} ⊆ β_n^R` and not only `⋃ ↑ β_n^R`);
the `k`-th lower-left edge of `M_{n,j}` from the east exists for large `j`; and the `k`-th edge of `∂^L M_{-j,n}` west of `λ_n`
has the time `β_n^L(k)` for all sufficiently negative start.  These clauses strengthen the printed (2.11) by making the
positional identification explicit. -/
theorem lemma_2_13_boundaries (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      (Monotone (fun j : ℕ => {e : ℕ | e ∈ (stage ξ n j).LL}) ∧
        (∀ j : ℕ, lamId (shiftSeq ξ n) 0 ∉ (stage ξ n j).LL) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, k ≤ (stage ξ n j).LL.length) ∧ (∀ k : ℕ+, ∃ t : ℤ, betaL ξ n k = some t)) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → urTimes ξ a (n - a).toNat ⊆ urTimes ξ a' (n - a').toNat) ∧ (∀ a : ℤ, a ≤ n → n ∉ urTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ urTimes ξ a (n - a).toNat} = {t | ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ j j' : ℕ, j ≤ j' → lrTimes ξ n j ⊆ lrTimes ξ n j') ∧
        (∀ j : ℕ, (lrTimes ξ n j).Nonempty → n ∈ lrTimes ξ n j) ∧
        {t | ∃ j : ℕ, t ∈ lrTimes ξ n j} = {t | t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t}) ∧
      ((∀ a a' : ℤ, a' ≤ a → a ≤ n → ulTimes ξ a (n - a).toNat ⊆ ulTimes ξ a' (n - a').toNat) ∧
        (∀ a : ℤ, a ≤ n → (ulTimes ξ a (n - a).toNat).Nonempty → n ∈ ulTimes ξ a (n - a).toNat) ∧
        {t | ∃ a ≤ n, t ∈ ulTimes ξ a (n - a).toNat} = {t | t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t}) ∧
      ((∀ a : ℤ, a ≤ n → ∀ e ∈ (stage ξ a (n - a).toNat).UR,
        ∃ t, evLim (fun k => planeEdgeTime ξ a k e) = some t) ∧
      (∀ k : ℕ+, ∀ᶠ j in atTop, ∃ e, (stage ξ n j).LL.reverse[(k : ℕ) - 1]? = some e) ∧
      (∀ k : ℕ+, ∀ t : ℤ, betaL ξ n k = some t → ∀ᶠ a in atBot,
        ((stage ξ a (n - a).toNat).UL.reverse[(k : ℕ)]?).bind (planeEdgeTime ξ a (n - a).toNat) = some t)) := by
  sorry
```

## `lemma_2_13_submap`

```lean
/-- Lemma 2.13, second part (`paper.txt:L979-985`): almost surely, for all `n ∈ ℤ`, `M_{n,∞}` (resp. `M_{-∞,n}`) is the submap of
`M_{-∞,∞}` of the vertices, edges and faces lying weakly to the left (resp. right) of `β_n^L ∪ {λ_n} ∪ β_n^R`, the edges of
`{λ_n} ∪ β_n^R` (resp. `{λ_n} ∪ β_n^L`) being edges of it and the edges of `β_n^L` (resp. `β_n^R`) missing.  In times: the faces
(face steps `j`) on the left of the path are exactly those with `j > n` and on the right those with `j ≤ n`; the edges of
`M_{n,∞}` are the path edges `{λ_n} ∪ β_n^R` together with the edges outside `β_n^L` bordering a face on the left, and these are
the `λ_t`, `t ≥ n`, with `β_n^L` at the times `< n` and `β_n^R` at the times `> n` (and symmetrically for `M_{-∞,n}`: the
`λ_t`, `t ≤ n`).  The vertices of a submap are the endpoints of its edges and of the path. -/
theorem lemma_2_13_submap (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℤ,
      LeftFacesPlane ξ (pathTimes ξ n) = {j | n < j ∧ ξ j ≠ Step.east} ∧
      RightFacesPlane ξ (pathTimes ξ n) = {j | j ≤ n ∧ ξ j ≠ Step.east} ∧
      {t : ℤ | n ≤ t} = {t | (t = n ∨ ∃ k : ℕ+, betaR ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaL ξ n k = some t) ∧ ∃ j ∈ LeftFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      {t : ℤ | t ≤ n} = {t | (t = n ∨ ∃ k : ℕ+, betaL ξ n k = some t) ∨
        ((¬ ∃ k : ℕ+, betaR ξ n k = some t) ∧ ∃ j ∈ RightFacesPlane ξ (pathTimes ξ n),
          faceLeftOf ξ t = some j ∨ faceRightOf ξ t = some j)} ∧
      (∀ (k : ℕ+) (t : ℤ), betaL ξ n k = some t → t < n) ∧
      (∀ (k : ℕ+) (t : ℤ), betaR ξ n k = some t → n < t) := by
  sorry
```

## `lemma_2_14`

```lean
/-- Lemma 2.14 (`paper.txt:L1068-1070`; AUTO-4, AUTO-9; S2-P7: the statement is distributional): for any `μ` the law of the
infinite `Ω`-weighted bipolar-oriented planar map `(M_{-∞,∞}, λ_0)` and any `μ'` the law of the infinite `Ω*`-weighted one,
the image of `μ` under the reflection (`LocalMap.mirror`: the rotation is inverted, orientations kept) is `μ'`. -/
theorem lemma_2_14 (W : Weights) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ) (hμ' : W.dual.IsPlaneLaw μ') :
    μ.map LocalMap.mirror = μ' := by
  sorry
```

## `lemma_2_15_right`

```lean
/-- Lemma 2.15, rightmost case (`paper.txt:L1114-1118`; S2-P8: enumeration of the edges of a path from `0`): almost surely, for
all vertices `x, y` of `M_{-∞,∞}` (given by representatives `(j, σ)` of their classes), the rightmost directed paths `P_x^R`,
`P_y^R` from `x`, `y` to `∞` exist and merge: there are `s, t ∈ ℤ≥0` with `P_x^R(s + n) = P_y^R(t + n)` for all `n ∈ ℤ≥0`. -/
theorem lemma_2_15_right (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (rightPathPlane ξ n p).isSome) ∧ (∀ n : ℕ, (rightPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, rightPathPlane ξ (s + n) p = rightPathPlane ξ (t + n) q := by
  sorry
```

## `lemma_2_15_left`

```lean
/-- Lemma 2.15, leftmost case (`paper.txt:L1114-1118`): the same with the leftmost directed paths. -/
theorem lemma_2_15_left (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ p q : ℤ × Bool,
      (∀ n : ℕ, (leftPathPlane ξ n p).isSome) ∧ (∀ n : ℕ, (leftPathPlane ξ n q).isSome) ∧
      ∃ s t : ℕ, ∀ n : ℕ, leftPathPlane ξ (s + n) p = leftPathPlane ξ (t + n) q := by
  sorry
```

## `lemma_2_18`

```lean
/-- Lemma 2.18 (`paper.txt:L1211-1226`): for `r ≥ 1`, conditionally on `E(r)` the image `M(r)` of `Z|[0,τ_r - 1]` under the KMSW
procedure lies in `M_r = ∪_ℓ M_{ℓ,r}` and has the law (2.16): the class `c ∈ M_{n,ℓ,r}` has probability
`c^{s(c)} ∏_{a,b} ω_{a,b}^{f_{a,b}(c)} / C_r` with `s(c) = n`, and `C_r = P[E(r)] ∈ (0, 1)`. -/
theorem lemma_2_18 (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    (0 < W.lawZ (eventR r) ∧ W.lawZ (eventR r) < 1) ∧
    (∀ (ℓ n : ℕ) (c : Mnlr n ℓ r),
      ProbabilityTheory.cond W.lawZ (eventR r)
        {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} =
        W.c ^ n * (weight W.ω c : ℝ≥0∞) / W.lawZ (eventR r)) ∧
    ProbabilityTheory.cond W.lawZ (eventR r)
      {ξ | ¬ ∃ (ℓ n : ℕ) (c : Mnlr n ℓ r) (k : ℕ), tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) c} = 0 := by
  sorry
```

## `lemma_2_19_leftmost`

```lean
/-- Lemma 2.19, leftmost case (`paper.txt:L1272-1285`; AUTO-12: the positive-total-weight premise `C_{ℓ,r} > 0` replaces
"`M_{ℓ,r}` is not empty"): for `XDP ∈ {LDP, SDP}` and `ℓ, r ≥ 1`, for the Boltzmann `Ω`-weighted map `M` (law `lawMLR`) with
the leftmost XDP geodesic `P` from its source to its sink, the submaps `M^L`, `M^R` to the left and right of `P` are
conditionally independent given the length `|P|`: for every `h` and all sets `A`, `B` of values,
`P[M^L ∈ A, M^R ∈ B | |P| = h] = P[M^L ∈ A | |P| = h] · P[M^R ∈ B | |P| = h]`. (AU-M1-anchors F-A: the first conjunct, a.s. `isSome` of `M^L`, `M^R`, `|P|`, states that they are objects, not `none`.) -/
theorem lemma_2_19_leftmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPart? xdp ω.2).isSome ∧ (rightPart? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A ∩ (fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPart? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPart? xdp ω.2) ⁻¹' B) := by
  sorry
```

## `lemma_2_19_rightmost`

```lean
/-- Lemma 2.19, rightmost case (`paper.txt:L1283-1285`: "the same result holds verbatim if `P` is the rightmost XDP geodesic"). (Same a.s. `isSome` conjunct as in the leftmost case, for the rightmost parts.) -/
theorem lemma_2_19_rightmost (W : Weights) (xdp : XDPKind) (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hC : 0 < W.massMLR ℓ r) :
    (∀ᵐ ω ∂(W.lawMLR ℓ r), (leftPartOfRightmost? xdp ω.2).isSome ∧ (rightPartOfRightmost? xdp ω.2).isSome ∧ (geodLen? xdp ω.2).isSome) ∧
    ∀ (h : ℕ) (A B : Set (Option MAll)),
    ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
        ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A ∩
          (fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) =
      ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => leftPartOfRightmost? xdp ω.2) ⁻¹' A) *
        ProbabilityTheory.cond (W.lawMLR ℓ r) ((fun ω : MLR ℓ r => geodLen? xdp ω.2) ⁻¹' {some h})
          ((fun ω : MLR ℓ r => rightPartOfRightmost? xdp ω.2) ⁻¹' B) := by
  sorry
```

## `exists_unique_quadrantLaw`

```lean
/-- Definition 3.1 / (3.3)-(3.4) (`paper.txt:L1427-1446`; non-vacuity of `IsQuadrantLaw`): for every starting height `x ∈ ℤ≥0` there is
exactly one probability measure on the step sequences `ℕ → Step` that is the law of the first coordinate-conditioned walk
`Ẑ` under `P̂_{(x,y)}` (the h-transform (3.3)-(3.4)). -/
theorem exists_unique_quadrantLaw (W : Weights) (x : ℕ) :
    ∃! μ : Measure (ℕ → Step), IsProbabilityMeasure μ ∧ IsQuadrantLaw W x μ := by
  sorry
```

## `prop_3_3`

```lean
/-- Proposition 3.3 (`paper.txt:L1559-1562`): under the law `P̂_{(0,0)}`, almost surely the quadrant map has infinitely many cut
vertices (Definition 3.2). -/
theorem prop_3_3 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) :
    ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite := by
  sorry
```

## `lemma_3_6`

```lean
/-- Lemma 3.6 (`paper.txt:L1599-1603`): under `P̂_{(0,0)}`, almost surely, for each vertex `x` of the quadrant map there is a unique
leftmost XDP geodesic in the quadrant map from `x` to `∞` (`left = true`), and the same holds verbatim for the rightmost
one (`left = false`). -/
theorem lemma_3_6 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p := by
  sorry
```

## `prop_3_7`

```lean
/-- Proposition 3.7 (`paper.txt:L1610-1620`; S3-P11): under `P̂_{(0,0)}`, with `P̂` the unique leftmost (`left = true`; rightmost,
`left = false`) XDP geodesic in the quadrant map from `λ̂_0^- = x_0` to `∞`, the submaps `M̂^L` and `M̂^R` of the quadrant map to
the left and right of `P̂` (including the vertices and edges of `P̂`) are independent.  They are random rooted maps, points
of `LocalMap` (undefined: `none`), both rooted at the tail dart of the first edge of `P̂` (so at the source `λ̂_0^-`) and
carrying the flags of the quadrant map (no missing edges). The first conjunct (AU-M1-anchors F-B): almost surely both sides are defined (`isSome`). -/
theorem prop_3_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ : ℕ → Step => qSideMap left xdp true ζ 0) (fun ζ : ℕ → Step => qSideMap left xdp false ζ 0) μ := by
  sorry
```

## `lemma_3_11`

```lean
/-- Lemma 3.11 (`paper.txt:L1812-1820`; S3-P7: `|ρ| < 1` is (1.3); fluctuation-design OQ1): under `P̂_{(0,0)}` (`IsQuadrantLaw W 0 μ`) the
re-scaled walk `t ↦ n^{-1/2} (L̂(⌊tn⌋)/σ_L, R̂(⌊tn⌋)/σ_R)` converges in law, in the topology of uniform convergence on compact
subsets of `[0, ∞)`, to `(A, ρ A + √(1 - ρ²) B)` with `A` a 3d Bessel process and `B` an independent standard Brownian
motion.  The limit is built on any probability space carrying four independent Brownian motions with continuous paths
(`A = √(W₁² + W₂² + W₃²)` for three of them, `B` the fourth). -/
theorem lemma_3_11 (W : Weights) (μ : Measure (ℕ → Step)) [IsProbabilityMeasure μ] (hμ : IsQuadrantLaw W 0 μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P) (hcont : ∀ i ω, Continuous fun t => B i t ω)
    (hind : iIndepFun (fun i (ω : Ω') (t : ℝ≥0) => B i t ω) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ζ : ℕ → Step) => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (diffusiveWalk W.sigmaL W.sigmaR n ζ) : UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      atTop
      (fun ω : Ω' => (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} (conditionedLimitPath W.rho B ω) :
        UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}))
      (fun _ => μ) P := by
  sorry
```

## `lemma_3_14`

```lean
/-- Lemma 3.14 (`paper.txt:L1932-1938`): under `P̂_{(0,0)}`, the first bead `D` of the quadrant map has, for every finite bead `d`
(a class of `MAll` with a representative `M` that is a bead, `IsBead`, with `n` edges), the law
`P̂_{(0,0)}[D = d] = ν(1, -1)^{#E(d) - #F(d)} ∏_{F ∈ F(d)} ν(1 - r_F, ℓ_F - 1)`, where `F(d)` is the set of non-external faces of
`d`, `#F(d) = ∑_{a,b} f_{a,b}(d)` and a face of type `(a, b)` contributes `ν(1 - b, a - 1) = ν {face (b - 1) (a - 1)}`. -/
theorem lemma_3_14 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (n ℓ r : ℕ) (M : Rep n ℓ r)
    (hM : IsBead M.1) :
    μ {ζ | firstBead ζ = some (⟨n, ℓ, r, Quotient.mk (isoSetoid n ℓ r) M⟩ : MAll)} =
      W.nu {Step.east} ^ (n - ∑ᶠ p : ℕ+ × ℕ+, faceCount M.1 M.2.1.noMissing p.1 p.2) *
        ∏ᶠ p : ℕ+ × ℕ+, W.nu {Step.face ((p.2 : ℕ) - 1) ((p.1 : ℕ) - 1)} ^ faceCount M.1 M.2.1.noMissing p.1 p.2 := by
  sorry
```

## `prop_4_1`

```lean
/-- Proposition 4.1 (`paper.txt:L2172-2176`): for each `n ∈ ℤ`, the maps `(M̂_{n,∞}, λ_n)` and `M̂'_{n,∞}` (built from the walk
`Z|[n,∞)`, i.e. `ζ = shiftSeq ξ n`; `hatMap`, `hatMap'`, with the roots and flags of S4-Q1) are independent; and
`(M̂_{n,∞}, λ_n)` is almost surely defined and has the law of the quadrant map `(M̂, λ̂_0)` (for any `μ` that is the law
`P̂_{(0,0)}`): for every `r` and ball class `c` the probability that its radius-`r` ball is `c` is the same. The added conjunct (AU-M1-anchors F-C): almost surely `hatMap'` is defined as well. -/
theorem prop_4_1 (W : Weights) (n : ℤ) :
    IndepFun (fun ξ : ℤ → Step => hatMap (shiftSeq ξ n)) (fun ξ : ℤ → Step => hatMap' (shiftSeq ξ n)) W.lawZ ∧
    (∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome) ∧
    (∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x) ∧
    ∀ μ : Measure (ℕ → Step), IsQuadrantLaw W 0 μ → ∀ (r : ℕ) (c : BallClass),
      W.lawZ {ξ : ℤ → Step | ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} =
        μ {ζ : ℕ → Step | ∃ x : LocalMap, ballOfHalf ζ = some x ∧ x.ball r = c} := by
  sorry
```

## `lemma_4_7`

```lean
/-- Lemma 4.7 (`paper.txt:L2495-2497`): for `XDP ∈ {LDP, SDP}` and `q ∈ {L, R}` (`left = true` for `L`), the `q`-most XDP geodesic
slices `G^q_k`, `k ∈ ℤ`, of `M_{0,∞}` are independent; the slices `G^q_k`, `k ≥ 1`, all have the same law, and the slices
`G^q_k`, `k ≤ 0`, all have the same law. The first conjunct (AU-M1-anchors F-D): almost surely all slices `G^q_k` are defined (`isSome`). -/
theorem lemma_4_7 (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, (sliceG left xdp (shiftSeq ξ 0) k).isSome) ∧
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) k) W.lawZ ∧
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1)
      W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) k) (fun ξ => sliceG left xdp (shiftSeq ξ 0) 0)
      W.lawZ W.lawZ) := by
  sorry
```

## `lemma_4_12`

```lean
/-- Lemma 4.12 (`paper.txt:L2686-2688`): for `XDP ∈ {LDP, SDP}` and `q ∈ {L, R}`, the slices `G^q_k`, `k ≥ 1`, are i.i.d., the
slices `H^q_k`, `k ≥ 1`, are i.i.d., and the two families `{G^q_k}_{k ≥ 1}` and `{H^q_k}_{k ≥ 1}` are independent. The first conjunct (AU-M1-anchors F-E): almost surely all slices `G^q_k`, `H^q_k`, `k ≥ 1`, are defined. -/
theorem lemma_4_12 (W : Weights) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (sliceG left xdp (shiftSeq ξ 0) (k : ℕ)).isSome ∧ (sliceH left xdp (shiftSeq ξ 0) (k : ℕ)).isSome) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceG left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    (iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ ∧
      ∀ k : ℕ+, IdentDistrib (fun ξ => sliceH left xdp (shiftSeq ξ 0) (k : ℕ))
        (fun ξ => sliceH left xdp (shiftSeq ξ 0) 1) W.lawZ W.lawZ) ∧
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ+) => sliceG left xdp (shiftSeq ξ 0) (k : ℕ))
      (fun (ξ : ℤ → Step) (k : ℕ+) => sliceH left xdp (shiftSeq ξ 0) (k : ℕ)) W.lawZ := by
  sorry
```
