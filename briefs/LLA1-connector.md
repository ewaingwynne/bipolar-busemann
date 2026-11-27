# Brief LL-A1 — period, residue homomorphism and the exact-length connector (Lemma C) for the step set of ν

## Goal

Packet LL-A1 of `review/plans/local-limit-design.md` (read §1.1–§1.3 and the packet table). It provides the deterministic
connector used by the adopted middle-phase route of Lemma A.1 (graph node `lem:A.1#exact-connector`; DEPGRAPH.md shows
its statement fields). The verifiers insisted on these two points:
- the connector has **exactly** the prescribed length `T`, not "some short path plus padding";
- the residue map `ρ` is a well-defined homomorphism.

## Setting

- The frozen `Weights W` with step law `W.nu` on `Step` (`Frozen/Walk/*`).
- `Step.vec : Step → ℤ × ℤ`, with `east = (1,-1)` and `face x y = (-x, y)`.
- `Σ := {s | W.nuMass s ≠ 0}`, the support. W1's `Internal/Walk/StepBasic.lean` (`stepEquiv`, `lintegral_nu`) and
  `StepLaw.lean` (mean zero) may help; import them freely.

## Deliverables (names indicative; rule 12)

1. **Multi-generator Schur.** For a finite family of positive naturals with gcd `p`, every sufficiently large multiple of
   `p` is a non-negative integer combination of them. Mathlib has only two-generator forms; check with
   `lean-search-discovery` first. Generic, so place it in `Infrastructure/`.
2. **Period and residue.** Let `G := AddSubgroup.closure (vec '' Σ)` and `p := gcd{T ≥ 1 | 0 ∈ T·Σ}`, where `T·Σ` is the
   set of sums of exactly `T` elements of `Σ`. Prove:
   - `p ≥ 1`, i.e. a closed walk exists. It follows from mean zero, or from `n₁E + n₂A + n₃B = 0`.
   - Well-definedness: if `g ∈ T·Σ` and `g ∈ T'·Σ`, then `T ≡ T' [MOD p]`.
   - `ρ : G →+ ZMod p` with `ρ g = T mod p` whenever `g ∈ T·Σ`, and every `g ∈ G` lies in some `T·Σ`.

   The design's argument (§1.2) uses that `0` is in the interior of the convex hull of the support. That comes from
   mean zero together with (1.3), `nonDiag`. Prove that interiority, or the integer relation it is used for, from the
   `Weights` fields. If a field is insufficient, stop and report: never add a hypothesis.
3. **Lemma C (connector).** There are a finite `A₀ ⊆ Σ` and constants `C₀` such that, for every `g ∈ G` and every
   `T ≥ C₀ (‖g‖_∞ + 1)` with `(T : ZMod p) = ρ g`, there is a list of exactly `T` elements of `A₀` whose `vec`s sum to `g`.
   Also prove `ρ (-g) = -ρ g` and the corollary in the form the M6 step of the route uses: the residue of the free segment
   plus the connector's residue is `0` when the total length is a multiple of `d`, and `p ∣ d` for the paper's loop
   length `d` from (A.6). If `d` is defined in a later packet, state `p ∣ T` for the length of any closed walk instead.
4. **Non-vacuity.** Apply the results to an explicit `Weights` instance, for example the one AU-W1 built
   (`review/audits/AU-W1-quadrant-law.md` describes it: ω₂,₃ = ω₃,₂ = 1/3, η = 1).

## Testing, placement, validation

- Test numerically first. `review/plans/local-limit-design.md` §9 reports the oracle checks, and `tools/ref/locallimit.py`
  may already compute `p` and `ρ`: read it.
- Generic number theory and sumset lemmas go in `BipolarBusemann/Infrastructure/Arith/*.lean` (new). Step-set specific
  statements go in `BipolarBusemann/Internal/LocalLimit/Connector*.lean` (new). Each file ≤ 1500 lines, with a module
  header. Never import `Frozen/Anchors/*` or `Internal/Anchors/*`.
- Validation: `lake build` per module; `#print axioms` in a probe, then delete it; grep for forbidden constructs. Hard
  rules: `briefs/_hard_rules.md`.

## Ownership

ONLY new files under `BipolarBusemann/Infrastructure/Arith/` and `BipolarBusemann/Internal/LocalLimit/`, plus
`.lake/probes/lla1/`. Another worker writes `BipolarBusemann/Internal/KMSW/PeelQ*.lean`.

## Stop and report

Stop condition: deliverables 1–4 proved, or 4 hours. Report: files, signatures, approach, commands and their outputs,
axioms, and which `Weights` fields each step uses.
