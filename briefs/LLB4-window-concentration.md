# Brief LL-B4 — window-pattern concentration under the cone conditioning (LOC-2) and the total-variation corollary

## Goal

This is packet LL-B4 of `review/plans/local-limit-design.md`. Read §2.4 (Lemma LOC-2 and its corollary), §2.1 (objects)
and §2.5 (how the assembly uses it).

LOC-2 replaces the paper's [DZ10]/[She16]/[Che17] LDP argument for the second statement of Prop 2.11. It is the adopted
AUTO-11 route `prop:2.11#route-hoeffding` in DEPGRAPH.md; read that node and `prop:2.11#walk-local-limit`.

The statement is purely about the walk law. No maps are involved.

## Setting

- The frozen two-sided law `W.lawZ` on `ℤ → Step`, and the frozen cone event `coneEvent n ℓ r`.
- The sealed anchor `prop_2_11_exists`: there is an admissible sequence with `P[E_{n_k}] ≥ c₁ e^{−c₂ n_k^α}` and `α < 1`.
  You may import the SEALED anchor `BipolarBusemann.Frozen.Anchors.prop_2_11_exists`. Better, state LOC-2 for any `n_k`
  with such a lower bound; the assembly instantiates it.
- The increments `ξ_1 … ξ_{n−1}` that `coneEvent n` constrains. The cone map `M_n` is built from `ξ|[1, n−1]`, with edges
  `λ_0..λ_{n−1}`. Check the frozen `Zwalk`/`incr` convention: `Zwalk ξ j = Σ_{i=1}^{j} ξ_i` for `j ≥ 0`.

## Deliverables (names indicative; rule 12)

1. **Unconditioned blocks.** For `w ≥ 1` and `a : Fin w → Step`, consider the block indicators
   `B_t^{(s)} = 1[(ξ_{s + t w + 1}, …, ξ_{s + t w + w}) = a]` for each residue `s < w`. Prove they are i.i.d.
   Bernoulli(`∏ ν{a_i}`) under `W.lawZ`. Then apply the finite-alphabet Hoeffding of DLQG1
   (`DirectedDistances.Probability.FiniteAlphabetHoeffding`, which is on the allowed list; read its API) or Mathlib's
   Hoeffding to the empirical frequency `F^{(s)}`. Combine by a union bound over `s` to get
   `P[|F − ν^w(a)| > δ + 2w/n] ≤ 4w·exp(−2δ²(n/w − 2))`, where `F` is the empirical frequency of `a` among the windows
   inside `[1, n−1]`.
2. **LOC-2.** Let `n_k` be admissible, i.e. satisfying the lower bound with `α < 1`. Then
   `P[|F − ν^w(a)| > δ + 2w/n_k | E_{n_k}] → 0`, and hence `E[F | E_{n_k}] → ν^w(a)`.

   In the form the assembly needs: with `U` uniform on `{0..n−1}` and independent of `ξ` (or, equivalently, the average
   over `j` of the probabilities), `P[window of ξ at U equals a | E_{n_k}] → ν^w(a)`. Here the window at `U` is
   `ξ|[U − K + 1, U + K]`, restricted to windows inside `[1, n−1]`, so `w = 2K`. Boundary windows contribute `O(w/n)`.
3. **TV corollary (Scheffé).** For fixed `w`, `Σ_a |P[win = a | E_{n_k}] − ν^w(a)| → 0`. The limit mass function is a
   probability on the countable set `Step^w`, and pointwise convergence implies `ℓ¹` convergence. Prove the Scheffé step
   generically, for mass functions on a countable type, in `Infrastructure/Probability/`.

## Approach notes

- Hoeffding is for the unconditioned law. Dividing by `P[E_n] ≥ c₁ e^{−c₂ n^α}` works because `α < 1`. This is the only
  place the lower bound is used.
- Keep the conditional probability as `μ[A ∩ E]/μ[E]`, or use `ProbabilityTheory.cond`.
- Before writing Lean, test the indices against `tools/ref/locallimit.py` (§9 of the design), read-only.

## Placement, validation, ownership

- **Placement.** New modules `BipolarBusemann/Internal/LocalLimit/Window*.lean` and generic
  `BipolarBusemann/Infrastructure/Probability/{BlockHoeffding,Scheffe}*.lean`, each ≤ 1500 lines with a module header.
  Import a frozen anchor only if it is SEALED (`prop_2_11_exists` is). Never import a DRAFT_SORRY anchor or any provider.
- **Validation.** `lake build` per module; `#print axioms` in a probe, deleted afterwards; grep for forbidden constructs.
  Hard rules: `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/LocalLimit/Window*.lean`, `Infrastructure/Probability/{BlockHoeffding,Scheffe}*.lean`
  and `.lake/probes/llb4/`. Another worker writes `Internal/KMSW/Thm25*.lean` and `Internal/Anchors/thm_2_5.lean`.

## Stop condition and report

Stop when 1–3 are proved, or after 4 hours. Report: files, signatures, approach, commands and their outputs, and axioms.
