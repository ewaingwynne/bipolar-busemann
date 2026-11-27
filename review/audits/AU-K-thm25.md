# AU-K: audit of sealed anchor `BipolarBusemann.thm_2_5` (Theorem 2.5, KMSW bijection)

Auditor: fresh Sonnet. Skill: lean-statement-audit (sealed theorem). Read-only except this report.

## Pin
- Manifest `thm.thm_2_5.v1`, kind theorem, state SEALED, path `BipolarBusemann/Frozen/Anchors/thm_2_5.lean`,
  export `BipolarBusemann.thm_2_5`, provider `BipolarBusemann.Internal.thm_2_5`, source `paper.txt:L702-708`.
- `python3 -I tools/leanprobe.py abi BipolarBusemann.Frozen.Anchors.thm_2_5 BipolarBusemann.thm_2_5` gives
  abi_sha256 `de13cf78...1637f`, equal to the manifest value.
- No Frozen definition file changed since freeze 8d25a12 (`git diff --stat 8d25a12 HEAD -- BipolarBusemann/Frozen` lists
  only three anchor files, each a proof-body change). So the AU-M1 bindings of the definitions stand. I re-read
  `KReps`, `KIso`, `DIso`, `IsConeWalk`, `IsBipolar`, `IsMnLR`, `Rep`, `isoSetoid`, `dmapSetoid`, `leftLen`,
  `rightLen`, `Step`, `partSum`, `runSteps` in full.

## Source reconstruction
Thm 2.5: for n, l, r >= 1, KMSW restricts to a bijection from walks with increments in I, from (0,0) to (l-1,-r+1), with
n-1 steps, staying in [0,inf) x [-r+1,inf), onto bipolar maps with n edges, left length l, right length r.
Lean: `(forall w, exists! c, KReps (runSteps w) c) and (forall c, exists! w, KReps (runSteps w) c)`. The first clause says
the relation is the graph of a total function; the second says every class has exactly one preimage. Together this is
exactly "function + bijective", with the class of a walk given by `KReps`.

## DECLARATION_FIDELITY: PASS
- `IsConeWalk`: `w.length + 1 = n` (n-1 steps, n >= 1), total `partSum w w.length = (l-1, 1-r)`, and for all j <= length
  `0 <= x_j and 1-r <= y_j`. Start (0,0) is implicit in `partSum` (sum of the first j increments). Matches L702-706.
- `Step` = east | face x y over N, so I = {(1,-1)} u {(-x,y)}, x,y >= 0 (L233-234). The two cases are disjoint.
- `KReps s c := exists M : Rep n l r, [M] = c and Nonempty (KIso s M.1)`. It is relational. It is not vacuous: probe
  inhabits it for concrete walks (below). Uniqueness of c is not a hypothesis: it is the content of `kreps_unique`,
  proved in the provider.
- `KIso`: a bijection of darts `e : Fin N = s.Dart` with edgeInv (xor 1), faceSucc = `phi?` (rot^-1 * edgeInv), missing,
  tail = `presentFwd`, and `outer`: the marked dart of M lands in `s.outerCycle`. Since `e` is a full equivalence there
  are no extra darts in s. `outer` is one-directional but `outerCycle` is a single phi-orbit and e commutes with phi, so
  it identifies the external face as an orbit. rot is recovered from edgeInv and faceSucc. No fallback branch.
- `DIso.outer : forall d, M.IsOuter d <-> M'.IsOuter (e d)`. `IsOuter` is `SameCycle faceSucc M.outer d`, so this compares
  external FACES (orbits), not marked darts. Correct. `rot` commuting makes it orientation preserving; missing and tail
  preserved. `dmapSetoid` proves iseqv (refl/symm/trans).
- `Mnlr n l r = Quotient (isoSetoid n l r)` on `Rep` = {M on Fin(2n) // IsMnLR}. `IsMnLR = IsBipolar and leftLen = l and
  rightLen = r`. `IsBipolar`: no missing edge, planar (connected, Euler char 2), acyclic, unique source and unique sink,
  each on an external-face dart. This is Def 1.1 plus the "source and sink on the external face" convention for finite
  maps (L108-110), with exactly one source and one sink forced for finite maps. n edges = 2n darts. `leftLen` counts
  present tail darts of the external face; `rightLen` the present non-tail ones (Def 2.2: edges with the external face on
  the left or right). Concrete checks: n=1 gives l=r=1 (single edge, both darts external); the 2-edge path gives l=r=2
  and the 2 parallel edges l=r=1 (both realized by the probe). Rigidity (S1-P3) is not needed for the statement: the
  quotient is the set of maps up to iso, which is what the paper means. Orientation-preserving homeomorphism
  corresponds to `rot` commuting (no mirror).
- Step count: `w.length + 1 = n`. The sealed theorem is for n >= 1 (hn); at n = 0 `ConeWalk` is empty and Mnlr 0 is
  not nontrivially used; hn is TYPING (paper: n in Z>=1).
- No finding on convention: left/right is Def 2.2's (left = external face on the left of the edge), matching footnote 8
  and AU-M1; the probe's asymmetric tests would catch a swap only for l != r, which the provider's proof (peeling,
  `markRep` with `Shape ... l r`) also separates; I found no discrepancy.

## Five-bin table, `(n l r : N) (hn : 1 <= n) (hl : 1 <= l) (hr : 1 <= r)`
| binder | bin | citation |
|---|---|---|
| n : N | TYPING | n in Z>=1, L702 |
| l : N | TYPING | l in Z>=1, L702 |
| r : N | TYPING | r in Z>=1, L702 |
| hn : 1 <= n | SOURCE | "for every n in Z>=1", L702 |
| hl : 1 <= l | SOURCE | same |
| hr : 1 <= r | SOURCE | same |
(No implicit or instance binders. The quantifiers over w and c are conclusion binders, not premises.)

Counts: SOURCE 3, STANDING 0, TYPING 3, RULED 0, EXCESS 0. No EXCESS: PASS.
Transient check: `example (n l r) (hn hl hr) : <reconstructed type> := BipolarBusemann.thm_2_5 n l r hn hl hr`
elaborated (probe P.lean, no error).

## Inhabitation: PASS
Probe `.lake/probes/AU-K/P.lean` (deleted), `lake env lean`:
- `w0 : ConeWalk 1 1 1 := <[], ...>`, `w1 : ConeWalk 2 2 2 := <[east], ...>`, `w2 : ConeWalk 2 1 1 := <[face 0 0], ...>`.
- `ex1 : exists c : Mnlr 1 1 1, KReps (runSteps w0.1) c`, `ex2` (n=l=r=2), `ex5` (n=2,l=r=1), obtained by applying
  `thm_2_5` to the concrete walk. `ex4 : exists M : Rep 1 1 1, Nonempty (KIso (runSteps w0.1) M.1)`, i.e. a concrete
  relational witness, so `KReps` and `Mnlr` are non-empty. `#print axioms` of ex2, ex4, ex5: propext, Classical.choice,
  Quot.sound.

## SEAL: PASS
`git diff 8d25a12 737854f -- BipolarBusemann/Frozen/Anchors/thm_2_5.lean`: the only change is `by sorry` ->
`by exact BipolarBusemann.Internal.thm_2_5 n l r hn hl hr`. (The same range also touched two other anchors, in proof
bodies only; not in scope.) Prefix and suffix are unchanged (bytes agree with the ABI hash).

## AXIOMS: PASS
`lake build BipolarBusemann.Frozen.Anchors.thm_2_5`: success (3 s, cached). `leanprobe.py axioms` for
`BipolarBusemann.thm_2_5` and `BipolarBusemann.Internal.thm_2_5`: `["propext","Classical.choice","Quot.sound"]`,
nonstandard `[]`. No sorryAx.

## Provider chain (no smuggling): PASS
- `Internal/Anchors/thm_2_5.lean` is a one-line forward to `Thm25.thm25_main hl hr` with the same type; it imports
  only Frozen definition files and `Internal.KMSW.Thm25Main`.
- grep over `Internal/KMSW` and `Internal/Maps` for sorry/admit/axiom/native_decide/opaque/implemented_by/unsafe/
  maxHeartbeats: no hits. Grep for `Frozen.Anchors` in `Internal/KMSW`, `Internal/Maps`, `Infrastructure`: no hits (no
  draft anchor imported). Non-Anchors Frozen imports are definition files.
- Every `Prop` package (`IsQ`, `IsQ1`, `IsFinal`, `AdmRun`, `Plan`, `PendHyp`, `FaceHyp`, `GlueShape`) is a hypothesis of
  internal lemmas only. `thm25_main` discharges them from actual objects: `KState.isFinal_kmapQ_cone`,
  `KState.isQ_kmapQ_runSteps`, `admRun_of_cone`, `markRep_isFinal`, `surj_Q1`. Since the exported theorem has exactly
  the three source premises and a clean axiom set, no package remains undischarged; a vacuous package could not
  change the type of the frozen statement, which mentions only frozen definitions.
- `markRep_isFinal` uses `markStart_spec` (Classical.choose_spec of `rep_start`), which is built from the proved
  `FaceShape.rep_outer_shape` (face-shape lemma FS (iii)), not from an assumption; `markStart_unique` is proved.
- Injectivity: `inj_cone` uses `DIso`, `qiso_of_kiso`, `qiso_markRep`, and `eq_of_qiso_admRun` (peel by induction).
  Surjectivity: `exists_cone_of_class` via `surj_Q1`, then recovers `IsConeWalk` from boundary lengths.

## Findings
None blocking. Notes only: (1) `KIso.outer` is one-directional, fine as argued; (2) the walk-start (0,0) is encoded by
`partSum` rather than a hypothesis, fine; (3) the sealed statement is stated for n >= 1 through hn though `ConeWalk 0`
is empty anyway.

STATUS: PROVED
