# AU-G4: audit of `BipolarBusemann.lemma_3_6` (Lemma 3.6) and the repaired `IsInfGeodesic` (v2), `IsQMostGeodesic` (v3)

Auditor: fresh Sonnet. Skill: `lean-statement-audit`. Baseline `2ac4754` (tag `surface-v3`). Seal commit `8f41ab4`.
All checks were run at the elaboration level (`pp.explicit true` with `#print`, `tools/quiver_scan.py`).
The PDF (`source/busemann.pdf`, page 27) was read directly, not only `paper.txt`.

## 1. Pin

| Item | Result |
|---|---|
| Manifest ids | `def.IsInfGeodesic.v2`, `def.IsQMostGeodesic.v3`, `thm.lemma_3_6.v3`; all three state SEALED. |
| ABI (leanprobe abi) | `IsInfGeodesic` 30eb9e2a... ; `IsQMostGeodesic` 1b259cb4... ; `lemma_3_6` 2cce0371... ; all equal the manifest values. |
| File sha256 | `IsInfGeodesic.lean` 6125ba33..., `IsQMostGeodesic.lean` be222457...; both equal the manifest. |
| Frozen-tree change since `2ac4754` | `git diff 2ac4754 HEAD -- BipolarBusemann/Frozen`: one file, `Anchors/lemma_3_6.lean`, `by sorry` replaced by `by exact BipolarBusemann.Internal.lemma_3_6 W μ hμ xdp left`. The manifest diff is `state: DRAFT_SORRY -> SEALED` only. |
| Prefix and suffix hashes (`leanprobe regions`) | 5032d799... and daaf1afc...; both equal the manifest. |

## 2. Source reconstruction (PDF p. 27, Def 3.5 / Lemma 3.6)

- Def 3.5: a directed path p : Z>=1 -> E from x is an XDP geodesic from x to infinity if, for all 1 <= a <= b < infinity, p|[a,b] is the longest (LDP) or shortest (SDP) directed path between its endpoints.
- "p is the leftmost (resp. rightmost) geodesic" means every other geodesic from x lies weakly to the right (resp. left) of p. That is, it is contained in the submap to the right (resp. left) of p **and** to the left (resp. right) of the rightmost (resp. leftmost) directed path from x, including the vertices and edges on these paths.
- Lemma 3.6: almost surely under P_(0,0), for each vertex x of M-hat there is a unique leftmost XDP geodesic from x to infinity. The same holds with leftmost replaced by rightmost.
- The proof is "verbatim as [BG25, Lemma 4.6]". This confirms the sealed statement's quantifier scope: `∀ᵐ ζ`, then `∀ x`, then `∃!`.

## 3. Definition audit (elaborated forms)

### `IsInfGeodesic` (v2)

Elaborated form (`pp.explicit`):

    edgeEnd ζ (p 0) false = some x
    ∧ (∀ i, IsActiveEdge ζ (p i) ∧ edgeEnd ζ (p i) true = edgeEnd ζ (p (i+1)) false)
    ∧ ∀ a b, a ≤ b → ∃ u v, edgeEnd ζ (p a) false = some u ∧ edgeEnd ζ (p b) true = some v ∧
        @XDPKind.dist X (HalfPlane ζ) (instQuiverHalfPlane ζ) u v
          = WithBot.some (Nat.cast (b - a + 1))

- The `Quiver` argument is `instQuiverHalfPlane ζ`, and the carrier is `HalfPlane ζ`. The F7 defect (the order category on ℕ) is gone.
- `instQuiverHalfPlane ζ`: `Hom v w = {e // IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w}`. This is the present directed edges of M_{0,∞}.
- `XDPKind.dist` is `@DirectedDistances.ldp V inst a b` for LDP and `WithBot.some (@sdp V inst a b)` for SDP. Both are at the same quiver instance.
- The second conjunct is a directed path of present edges. The first edge starts at x, and consecutive edges are consecutive. This matches "directed path starting from x", with p n = the paper's p(n+1).
- The third conjunct: dist(start of p_a, end of p_b) = b - a + 1 equals the length of p|[a,b]. So the subpath is longest (LDP) or shortest (SDP), as in Def 3.5 for all a <= b. It is exactly the source (indices shifted by one).

    BODY_MATCH: OK
    PUBLIC_CARRIER: OK  (`ℕ → ℕ` edge ids, `HalfPlane ζ` ≡ ℕ vertex ids; the quiver scan finds no ℕ-order quiver)
    WELL_DEFINEDNESS: N/A_LITERAL
    CHARACTERIZATION: N/A_LITERAL
    CHOICE_INDEPENDENCE: N/A
    DEFINITION_VERDICT: PASS
    DEFINITION_FIDELITY(IsInfGeodesic.v2): PASS (both LDP and SDP)

### `IsQMostGeodesic` (v3)

Elaborated form:

    IsInfGeodesic X ζ x p ∧ ∀ p', IsInfGeodesic X ζ x p' → ∀ i,
      p' i ∈ BetweenEdgesHalf ζ (range p) (if left = true then rightPathEdgesHalf ζ x else leftPathEdgesHalf ζ x) (!left)

- All distance predicates sit inside `IsInfGeodesic`, so the quiver is the right one. The closure members contain no `dist` or `Quiver` use. The scan gives 222 occurrences and 0 suspicious.
- The two `left` values and the barrier:
  - `left = true` (leftmost): region = `BetweenEdgesHalf ζ P (rightPathEdgesHalf ζ x) false`.
    - Here `false` means "right of P" (seed face `faceSideHalf e (!false) = faceSideHalf e true` = right face).
    - The barrier is the rightmost directed path from x. The competitor is therefore right of p and left of the rightmost path, as in Def 3.5.
  - `left = false` (rightmost): region = `BetweenEdgesHalf ζ P (leftPathEdgesHalf ζ x) true`, i.e. left of P and right of the leftmost path. This is the mirror image in Def 3.5.
- `BetweenFacesHalf`:
  - Faces reachable by dual adjacency (`FaceAdjHalf`, symmetric closure) through edges not in P ∪ B, seeded on the correct side of each P-edge not in B. The external face is never entered, because `faceSideHalf = none` there.
  - A stretch where P follows B seeds nothing; P = B gives the empty set. This is the literal Def 3.5 reading, and the AUTO-23 finite check gave 1079/1079.
- `BetweenEdgesHalf`: P ∪ B ∪ edges bounding region faces. "Including the vertices and edges on these paths" holds.
  - Vertices of p' are endpoints of its edges, so an edge-level region suffices.
  - Both bounding paths are included.
- `rightPathHalf` and `leftPathHalf` iterate `rightOutHalf` and `leftOutHalf` through `edgeEnd`. The barrier is the infinite rightmost (resp. leftmost) directed path from x, as in Def 3.5.
- `∀ p'` quantifies over the same carrier `ℕ → ℕ`, and "any other" geodesic includes p itself trivially (p ∈ range P).

    BODY_MATCH: OK
    PUBLIC_CARRIER: OK
    WELL_DEFINEDNESS / CHARACTERIZATION: N/A_LITERAL (the leftmost geodesic is a literal predicate; existence and uniqueness are the content of Lemma 3.6 and are proved)
    DEFINITION_VERDICT: PASS
    DEFINITION_FIDELITY(IsQMostGeodesic.v3): PASS (both LDP and SDP, both `left` values)

### Closure members (all elaborated, no Quiver/`dist` uses except as above)
`BetweenEdgesHalf`, `BetweenFacesHalf`, `FaceAdjHalf`, `faceSideHalf` (eventual limit `evLim` of `faceIdOfDart (stageN ζ k) (2e + [right])`), `rightPathEdgesHalf`, `leftPathEdgesHalf`, `rightPathHalf`, `leftPathHalf` (structural recursion, `Nat.brecOn`), `HalfPlane` (`def HalfPlane _ := ℕ`), `instQuiverHalfPlane`, `XDPKind.dist`: PASS.

Residual semantic assumption, not a failure: the identification "dart 2e+1 ⇒ right face" in `faceSideHalf` rests on the KMSW dart convention. It is validated indirectly. The R5/AUTO-23 finite-case checks (1079/1079) cover the region. Also, the sealed proof shows existence and uniqueness for both `left` values, which would fail if the sides were swapped.

## 4. Anchor: `BipolarBusemann.lemma_3_6`

Elaborated statement:

    ∀ W μ, IsQuadrantLaw W 0 μ → ∀ xdp left,
      ∀ᵐ ζ ∂μ, ∀ x : HalfPlane ζ, ∃! p : ℕ → ℕ, IsQMostGeodesic left xdp ζ x p

An `example` at this independently reconstructed type, with body `lemma_3_6 W μ hμ xdp left`, compiles.

### Five-bin table

| Binder | Expanded to | Bin | Citation |
|---|---|---|---|
| `W : Weights` | structure fields ω, η, η_pos, nonDiag, sum_left, sum_right, moment | STANDING (7 fields) | standing assumptions (1.3)-(1.5), `paper.txt:L185-229`; the `Weights` file was audited separately |
| `μ : Measure (ℕ → Step)` | measure on the pi σ-algebra (`instMeasurableSpaceStep`) | TYPING | carrier of Ẑ's steps |
| `hμ : IsQuadrantLaw W 0 μ` | h-transform cylinder formula (3.3)-(3.4), one predicate, no hidden hypothesis | SOURCE | Def 3.1: law P̂_(0,0) |
| `xdp : XDPKind` | `ldp` or `sdp` | SOURCE | "XDP ∈ {LDP, SDP}" |
| `left : Bool` | leftmost or rightmost | SOURCE | Lemma 3.6, "in addition ... rightmost" |

Counts: SOURCE 3, STANDING 1 binder (7 fields), TYPING 1, RULED 0, EXCESS 0. No instance binders. **EXCESS = 0.**

- `∀ x : HalfPlane ζ` is all vertex ids ℕ. The paper says "every vertex x of M-hat". The statement is at least as strong as the source: any id that is not a vertex would make `IsInfGeodesic` false and so the `∃!` false. The theorem is proved, so every id is a vertex a.s. The statement is therefore not weakened and not vacuous.
- Uniqueness as functions `ℕ → ℕ` (edge ids): a path is determined by its edge sequence, so this is faithful to "unique geodesic".
- The a.s. quantifier is `∀ᵐ ζ ∂μ` outside `∀ x`, matching "almost surely, for each vertex x". This is the strong form, correct for a countable vertex set.
- Probability law: `IsQuadrantLaw W 0 μ` is the starting height (0,0). `exists_unique_quadrantLaw` (sealed) yields a probability measure satisfying it.

    DECLARATION_FIDELITY: PASS

## 5. Inhabitation (non-vacuity)

- `IsQuadrantLaw` has a solution: sealed `exists_unique_quadrantLaw W 0` gives a probability measure.
- `exampleWeights` (`Internal/LocalLimit/ConnectorExample.lean`) gives a real `Weights`.
- Transient probe (deleted), compiled without errors:

      example (xdp) (left) : ∃ ζ p, IsQMostGeodesic left xdp ζ 0 p ∧ IsInfGeodesic xdp ζ 0 p
        := by obtain ⟨μ,⟨hP,hμ⟩,-⟩ := exists_unique_quadrantLaw exampleWeights 0
              obtain ⟨ζ,hζ⟩ := (lemma_3_6 exampleWeights μ hμ xdp left).exists
              obtain ⟨p,hp,-⟩ := hζ (show HalfPlane ζ from (0:ℕ)); exact ⟨ζ,p,hp,hp.1⟩

  So a concrete q-most geodesic is produced for each `xdp` and each `left`. The `∃!` does not hold for a degenerate reason.
- Satisfiability of the definitions on real objects: this probe, plus the provider theorem `exists_infGeodesicHP_prefix` and `exists_unique_qmost_of_barrierLink`.

    INHABITATION: OK

## 6. Seal and axioms

- Only the proof body changed from `2ac4754`. Prefix and suffix hashes match.
- `lake build BipolarBusemann.Frozen.Anchors.lemma_3_6`: "Build completed successfully (19110 jobs)", with only the line-length linter warnings.
- `leanprobe axioms`: `lemma_3_6` depends on [propext, Classical.choice, Quot.sound]. `IsInfGeodesic` and `IsQMostGeodesic` have the same standard three.
- `leanprobe externals`: `status: PROVED`, externals `[]`, closure size 64540.

    SEAL: OK
    AXIOMS: propext, Classical.choice, Quot.sound only (no sorryAx)

## 7. Provider sanity

- `Internal/Anchors/lemma_3_6.lean` (42 lines) is a one-line wrapper over `Quadrant.lemma_3_6_HP`, stated with the frozen `IsQMostGeodesic` (the HP-copies are definitionally equal after R6).
- `lemma_3_6_HP` splits on `left`:
  - `false`: `lemma_3_6_HP_of_localOut ... (fun ζ hg => localOut_false hg xdp)`.
  - `true`: `lemma_3_6_HP_true`.
- `LocalOut` is discharged by the theorems `localOut_true` and `localOut_false` (under `BeadGood ζ`, an a.s. fact). `BarrierLink` comes from `barrierLink_of_localOut`. `RestrictLink` for the beads comes from `beadRestrictLink`. None is assumed.
- Grep over `Internal/Quadrant/{InfGeod,FinGeod,Bead}*.lean`, `Assembly.lean` and `Forward.lean` (7128 lines in `InfGeod*` and `FinGeod*`): no `sorry`, `admit`, `native_decide`, `opaque`, `implemented_by`, `unsafe`, or heartbeat overrides.
- The only `Frozen.Anchors` import in `Internal/Quadrant` is `Assembly.lean` -> `exists_unique_quadrantLaw`, which is sealed. `externals` shows no non-standard axiom anywhere in the 64540-constant closure, so no DRAFT_SORRY anchor or provider is reachable.
- No smuggled hypothesis: the provider type equals the frozen type.

## 8. Findings

None blocking. Minor remarks:
1. `HalfPlane ζ` is a non-reducible `def` and has no `OfNat`; a user writing `(0 : HalfPlane ζ)` gets an error. This is harmless and affects only downstream ergonomics.
2. The residual semantic assumption on the left/right dart convention of `faceSideHalf` (section 3). It is indirectly validated by the sealed theorem and the AUTO-23 finite check.
3. The linter warnings in the frozen anchor are the long line at `lemma_3_6.lean:38`, in the frozen docstring or statement. They are cosmetic and not a frozen-surface issue.

## Verdict

    DEFINITION_FIDELITY(IsInfGeodesic.v2): PASS
    DEFINITION_FIDELITY(IsQMostGeodesic.v3): PASS
    DECLARATION_FIDELITY(lemma_3_6.v3): PASS
    FIVE_BINS: SOURCE 3, STANDING 1 (7 fields), TYPING 1, RULED 0, EXCESS 0
    INHABITATION: OK
    SEAL: OK
    AXIOMS: propext, Classical.choice, Quot.sound
    STATUS: PROVED
