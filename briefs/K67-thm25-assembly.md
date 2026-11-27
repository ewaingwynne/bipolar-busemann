# Brief K67 — injectivity, transport and the assembly of `thm_2_5` (the KMSW bijection)

## Goal

Finish packets K6 and K7 of `review/plans/thm25-design.md` (§4 (f), §6, §7 "Final", §5 "start of the surjectivity
induction", risk G2). Then prove the frozen anchor `thm_2_5` (`BipolarBusemann/Frozen/Anchors/thm_2_5.lean`) in its
registered provider:
- module `BipolarBusemann.Internal.Anchors.thm_2_5`;
- export `BipolarBusemann.Internal.thm_2_5`, with exactly the anchor's statement.

```lean
theorem thm_2_5 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c)
```

The orchestrator seals it after an independent audit.

## Existing material (read the signatures; do not edit)

- **K0, K1K3** (`Internal/KMSW/{Inv,Stage,Lengths,KMap,KMapPlanar,…}`): `Good`, `good_runSteps`, `kmap`,
  `kiso s h : KIso s (kmap s h)`, `exists_kiso_runSteps`, and Lemma 2.7 (`lemma_2_7_lengths`, the list form
  `lemma_2_7_lengths_list` that K4a uses, `lemma_2_7_mono`).
- **K2** (`Internal/Maps/FaceShape*`): `rep_outer_shape`, `rep_faceType`, `outer_shape`. The outer face of a `Rep n ℓ r` is
  a forward run of length ℓ from the source followed by a backward run of length r.
- **K4a** (`Q*`): `QMap`, `QIso` (with `refl`/`symm`/`trans`), `IsQ`, `IsQ1`, `IsFinal`, `present`, `kmapQ`, `kmapQ_toCM`,
  `isQ_kmapQ_runSteps`, `isFinal_kmapQ_cone` (IsFinal, |UL| = ℓ, |LR| = r, |E| = n), `count_runSteps`.
- **K4b** (`Glue*`): `QIso.isQ`/`isQ1`/`isFinal`/`present_eq`, `IsStd`, `Adm`, `kmapQ_step`, `isBipolar_of_isFinal`,
  `IsFinal.leftLen_eq`, `IsFinal.rightLen_eq`.
- **K5a** (`Peel*`): `peel`, `peel_iso`, `KState.peel_kmapQ_step`, and `peel_glue`.
- **K5c** (`PeelR*`): `surj_Q1 M h : ∃ w, AdmRun w ∧ Nonempty (QIso (kmapQ (runSteps w) _) M) ∧ w.length + 1 = M.present`,
  and `AdmRun`.
- **Frozen**: `KReps`, `KIso` (relational; `outer` only asks that the marked dart lie on `outerCycle`), `DIso` (`outer`
  compares faces), `isoSetoid`, `Mnlr` (a quotient), `Rep`, `IsMnLR`, `IsBipolar`, `leftLen`, `rightLen`, `ConeWalk`,
  `IsConeWalk`, `partSum`.

## Deliverables (names indicative; rule 12)

1. **Marking a representative (G2).** `markRep (M : Rep n ℓ r) : QMap (Fin (2n))`. Its completed map is `M.1`, it has no
   missing edges, `UL` is the forward outer run from the source, `LR` the reverse of the backward run, and `UR = LL = []`.
   Prove `IsFinal (markRep M)` from `rep_outer_shape`. Prove `markRep` respects isomorphism: a `DIso M M'` gives
   `QIso (markRep M) (markRep M')`, because the lists are determined by the outer face and `tail` (FS(iii)).
2. **KIso versus QIso.** For a reachable state `s = runSteps w` with no missing edges and `M : Rep n ℓ r` with
   `2·|E| = 2n`:
   - `Nonempty (KIso s M.1) ↔ Nonempty (QIso (kmapQ s _) (markRep M))`.
   - Also the composition: two `KIso`s from the same `s` give a `DIso` between the two maps. This lets
     `KReps s c ∧ KReps s c' → c = c'`. Derive `rot` from `faceSucc` and `edgeInv`, and `outer` from the `faceSucc`-orbit of
     the outer dart.
   - The `Fin (2 * s.E.length)` versus `Fin (2 * n)` cast is the only arithmetic here. Use `count_runSteps` or
     `isFinal_kmapQ_cone` for `|E| = n`.
3. **Forward half of `thm_2_5`.** For `w : ConeWalk n ℓ r`, there is `c` with `KReps (runSteps w.1) c`. Build it from
   `isFinal_kmapQ_cone`, `isBipolar_of_isFinal`, `leftLen_eq`/`rightLen_eq`, the cast to `Fin (2n)`, and `kiso`. Uniqueness
   of `c` comes from 2.
4. **Cone prefixes are admissible.** Prove `admissible_of_cone_prefix`: every step of a cone walk is `Adm` for the state
   before it, i.e. `x + 1 ≤ |UL|` for a face step, using `L ≥ 0` and Lemma 2.7(1). Prove also that `LL = []` holds
   throughout.
5. **Injectivity.** If `KReps (runSteps w) c` and `KReps (runSteps w') c` for cone walks `w, w'`, then `w = w'`. Go through
   `QIso (kmapQ (runSteps w)) (kmapQ (runSteps w'))`, which comes from 1 and 2, then induct on the length (equal, since
   `w.length + 1 = n = w'.length + 1`), peeling the last step with `peel_kmapQ_step` and `peel_iso`. Base case: length 0.
6. **Backward existence.** For `c : Mnlr n ℓ r`, pick a representative `M`. `surj_Q1 (markRep M)` gives `w` with
   `kmapQ (runSteps w) ≅ markRep M` and `w.length + 1 = n`. Then read off the cone conditions:
   - `QIso` preserves the four list lengths, so the state has `UR = LL = []`, `|UL| = ℓ` and `|LR| = r`.
   - Lemma 2.7(1) then gives `min L = 0` (so `L ≥ 0` along the walk), `R(end) = min R`, `L(end) = ℓ − 1`, and
     `min R = 1 − r`.
   - Hence `IsConeWalk n ℓ r w` and `KReps (runSteps w) c`.

   Uniqueness is 5.
7. **Provider proof** of `thm_2_5` from 3, 5 and 6. The provider may import only Mathlib, allowed DLQG1 modules,
   `Infrastructure/*`, `Internal/{KMSW,Maps,Walk}/*` and SEALED or definition-only frozen files. It must never import a
   DRAFT_SORRY anchor or another provider.

## Placement, validation, ownership

- **Placement.** New modules `BipolarBusemann/Internal/KMSW/Thm25*.lean`, plus the provider stub
  `Internal/Anchors/thm_2_5.lean`, which is the ONLY existing file you may edit (replace its body). At most 1500 lines per
  file, with module headers.
- **Validation.**
  - `lake build` per module and of the provider.
  - A probe copy of the frozen anchor with body `Internal.thm_2_5 n ℓ r hn hℓ hr` must elaborate.
  - `#print axioms BipolarBusemann.Internal.thm_2_5`.
  - Grep for forbidden constructs.
  - Hard rules: `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files `Internal/KMSW/Thm25*.lean`, `Internal/Anchors/thm_2_5.lean` and `.lake/probes/k67/`.
  Another worker writes `Internal/LocalLimit/Assembly*.lean` and `Internal/Anchors/prop_2_11_exists.lean`.

## Stop condition and report

Stop when 1–7 are proved, or after 4 hours. Partial landings are useful, in the order 1, 2, 3, 4, 5, 6.

Report: files, signatures, approach, commands and their outputs, axioms, and what remains.
