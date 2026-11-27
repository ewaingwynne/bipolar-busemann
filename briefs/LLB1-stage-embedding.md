# Brief LL-B1 — embedding of KMSW stages across starts (`glue_mono`, (M1), (M2)): the infinite-map backbone

## Goal

Packet LL-B1 of `review/plans/local-limit-design.md`. Read §2.2, Lemma DC part (a), and the packet table. Also read
`review/plans/carriers.md` §4 (L334–L370, the "Monotonicity lemma needed" `glue_mono`, (M1) and (M2), with the listing
near L460–L470).

This packet supplies the deterministic backbone that everything about infinite maps rests on:
- the double limits `leftOutPlane`/`rightOutPlane` (β paths);
- Lemma 2.13;
- the ball comparison DC behind Prop 2.11's second statement.

The design rates it the hardest of the infinite-map packets. Plan before you write Lean.

## Objects (frozen; read the definitions)

- `BipolarBusemann/Frozen/Infinite/*`: `stage`, `endId`, `edgeTime`, `lamId`, `Glue`, `HalfPlane`, `Vtx`, `evLim`,
  `evLimBot`, `leftOutHalf`, `leftOutPlane`, `KSub`, `KSubDM`, `stage` docstrings.
- `Frozen/KMSW/*`: `KState`, `step`, `outerCycle`, `phi?`.
- K0 `Internal/KMSW/Stage.lean`: `wf_stage`, `lemma_2_7_lengths`, `lemma_2_7_mono`. Lemma 2.7(2) and (3) are the
  monotonicity of `LL`/`LR` and the decreasing creation ids, which the design cites for "vertices never merge".
- K1K3 `Internal/KMSW/{KMap,KMapPlanar,KMapStep}`: `Good`, `kmap`, the local step data lemmas.

## Deliverables (names indicative; rule 12)

1. **`glue_mono`**, exactly the carriers.md statement. Vertex coincidence at start `a` persists for every earlier start
   `a' ≤ a`: if `endId ξ a (j−a) σ = endId ξ a (j'−a) σ'` then the same holds with `a'`. The converse is not claimed,
   since vertices only get glued as more of the past is added. Check against Remark 2.10 whether the converse holds; if
   it is false, say so.
2. **Stage embedding.** For `a' ≤ a` and `a + k ≤ a' + k'`, the map sending the edge created at time `t` to the edge
   created at time `t` embeds `stage ξ a k` into `stage ξ a' k'`, compatibly with:
   - the edge involution;
   - vertex identity: by 1 for coincidence, and by Lemma 2.7(3) or its analogue for non-merging of distinct vertices, as
     far as it holds;
   - `φ` at every dart whose vertex is *interior* in `stage ξ a k`, i.e. not on the outer cycle `UL ∪ UR ∪ LR ∪ LL`.

   Interior means the rotation around that vertex is complete in `stage ξ a k` and never changes later.
   `KState.step` rewrites `φ` only on the new face and the new outer cycle, so the rotation at an interior vertex is fixed.
3. **(M1).** `leftOutTime ξ a k j σ`, and the rightmost variant, is constant in `k` once the vertex is interior in
   `stage ξ a k`.
4. **(M2).** For `a' ≤ a`, the leftmost and rightmost answers at start `a` and at start `a'` agree once the vertex is
   interior in `stage ξ a k`.
5. **Corollary for the double limits.** `leftOutPlane` and `rightOutPlane` are eventually constant along `a → −∞` on the
   event that the vertex eventually becomes interior. Deriving that event from oscillation is a separate packet (LL-B3);
   here, take interiority as the explicit hypothesis of a lemma with a distinct name.

## Testing, placement, validation, ownership

- **Testing.** Test the statements first on random walks, using `#eval` probes and `tools/ref/kmsw.py`. Carriers.md §4
  reports numerics on 4 seeds; extend them. The numerics cover only 4 walks, so search actively for a counterexample to
  1 and 2 before proving.
- **Placement.** New modules `BipolarBusemann/Internal/Infinite/*.lean` (≤ 1500 lines each, with module headers). Never
  import `Frozen/Anchors/*` DRAFT anchors or `Internal/Anchors/*`.
- **Validation.** Run `lake build` per module, `#print axioms` in a probe (deleted afterwards), and grep for forbidden
  constructs. Hard rules: `briefs/_hard_rules.md`.
- **Ownership.** ONLY new files under `BipolarBusemann/Internal/Infinite/` and `.lake/probes/llb1/`. Another worker writes
  `Internal/KMSW/{Cor26,Lemma218}*.lean`.

## Stop condition and report

Stop when 1–4 are proved (5 if possible), or after 4 hours. If a statement is false, stop and report the
counterexample: that is a design finding, not a failure. Report the files, signatures, approach, commands and outputs,
axioms, and any statement that had to change.
