# Brief LL-C12 — mirror symmetry: on `LocalMap`, on the finite classes, on the weights, and on the cone probabilities

## Goal

This brief covers packets LL-C1 and LL-C2 of `review/plans/local-limit-design.md`. Read §3, steps 1, 2 and 4, and the
packet table. Also read `review/plans/thm25-design.md` §8, "Weighted finite mirror symmetry".

These packets supply every input of Lemma 2.14 except the local limit itself. Lemma 2.14 states
`(μ^Ω).map LocalMap.mirror = μ^{Ω*}`; its assembly, packet LL-C3, waits for the local limit (LL-B5).

## Frozen objects (read)

- `Frozen/Local/*`: `LocalMap`, `LocalMap.mirror`, `RFMap`, `RFIso` with `RFIso.mirror`, `RFMapOn.mirror`,
  `BallClass.mirror`, `LocalMap.ball`, `ballCls`, `ballOfPlane`, `Weights.lawMnRooted`, `Weights.IsPlaneLaw`, and the
  topology and measurable-space instances.
- `Frozen/Walk/Weights_dual.lean`: `ω*_{a,b} = ω_{b,a}`.
- `Frozen/Maps/*`: `Mnlr`, `Rep`, `IsMnLR`, `IsBipolar`, `leftLen`, `rightLen`, `faceType`, `faceCount`, `weight`,
  `weightRep`, `Weights.massMn`, `Weights.lawMn`, `Weights.lawMLR`, `Weights.massMLR`.
- DLQG1 (allowed): `DirectedDistances.PlanarMap.MirrorMap`, with `DirectedMapWithMissing.mirror`, `mirror_faceSucc`,
  `mirror_isAcyclic_iff`, …

## You may import

- the SEALED anchors `thm_2_5`, `cor_2_6`, `prop_2_11_exists`, or better their provider chains (`Internal/KMSW/*`,
  `Internal/LocalLimit/*`);
- K2 (`Internal/Maps/FaceShape*`);
- K67 (`Thm25Mark`: `markRep`).

## Deliverables (names indicative; rule 12)

1. **Mirror of bipolar maps (finite).**
   - `IsBipolar M → IsBipolar (mirror M)`.
   - `leftLen (mirror M) = rightLen M` and `rightLen (mirror M) = leftLen M`.
   - `faceType` of the mirror swaps the two components; faces of the mirror are the `edgeInv`-images of the faces.
   - `DIso M M' → DIso (mirror M) (mirror M')`.
   - Hence an equivalence `mirrorClass : Mnlr n ℓ r ≃ Mnlr n r ℓ` that is an involution up to the obvious identification.
2. **Weights.**
   - `weightRep W.dual (mirror M) = weightRep W M`.
   - `massMn W.dual n r ℓ = massMn W n ℓ r`.
   - The laws `lawMn` and `lawMLR` (Def 2.17) map onto each other under `mirrorClass`.
   - `W.dual.c = W.c`, and the dual weights satisfy everything the walk theory needs. This is automatic, since
     `Weights.dual` is a `Weights`.
3. **Cone probabilities.**
   - `W.lawZ (coneEvent n ℓ r) = W.dual.lawZ (coneEvent n r ℓ)`, from Cor 2.6 used twice (`massMn = P[E] / c^{n−1}`) and 2.
   - Corollary: the admissible sequence of `prop_2_11_exists` for `(W, ℓ, r)` is admissible for `(W.dual, r, ℓ)` with the
     same constants.
4. **`LocalMap.mirror`.**
   - It is an involution and a homeomorphism for the local topology: `ball_r ∘ mirror = mirror ∘ ball_r`, because `Reach`
     is invariant under inverting `rot` (`Equiv.Perm.sameCycle_inv`).
   - It is continuous and measurable.
   - For the uniform-edge rooted laws of finite maps, rooted at the tail dart: `(W.lawMnRooted n ℓ r).map mirror` is
     `W.dual.lawMnRooted n r ℓ` (or the frozen equivalent). Mirroring keeps `edgeInv`, `tail` and the root, and inverts
     `rot`.

## Testing, placement and ownership

- **Testing.** Check the frozen definitions' conventions first. In particular, decide whether `LocalMap.mirror` inverts
  `rot` or `faceSucc`, and which dart is the root. The design's exact Python check (§9, 7857 pairs) supports
  deliverable 3.
- **Placement.** New modules `BipolarBusemann/Internal/Mirror/*.lean`, each ≤ 1500 lines with a module header. Never
  import a DRAFT_SORRY anchor or any provider of one. The sealed anchor modules and their provider chains are allowed.
- **Validation.** Run `lake build` on each module. Run `#print axioms` in a probe and delete the probe afterwards. Grep
  for forbidden constructs. Hard rules: `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files under `BipolarBusemann/Internal/Mirror/`, plus `.lake/probes/llc12/`. Another worker
  writes `Internal/Infinite/*`.

## Stop condition and report

Stop when 1–4 are proved, or after 4 hours. Partial landings in the order 1, 2, 3, 4 are useful.

Report the files, the signatures, the approach, the commands and their outputs, the axioms, and the mirror conventions
you found in the frozen definitions.
