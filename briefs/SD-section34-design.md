# Spike D (design only): §3 geodesics in the quadrant map and the §4 BG25-pattern arguments

You are a design worker. Write no Lean that lands in `BipolarBusemann/`. Probes in `.lake/probes/sd/` are allowed and must be
deleted afterwards. Your output is one design document, `review/plans/section34-design.md`, in the style of
`review/plans/maps-side-design.md` and `review/plans/local-limit-design.md`. Read both first.

## Targets (frozen anchors, DRAFT_SORRY; read their statements in `BipolarBusemann/Frozen/Anchors/`)

- **§3:**
  - `lemma_3_6`: unique leftmost/rightmost XDP geodesic to ∞ in the quadrant map, a.s.
  - `prop_3_7`: the laws of `M̂^L`, `M̂^R`, BG25 §4.3 generalized.
  - `lemma_3_14`: the bead statement.
  - The paper says these are "verbatim as [BG25]"; see S3 and S4.
- **§4:**
  - `prop_4_1`: first statement via reflection; law statement via the B-comb route (AUTO-10).
  - `lemma_4_7`, `lemma_4_12`.
  - `thm_1_6`: Busemann function along `x_k`.
  - `thm_1_7_i` … `thm_1_7_iv`.
  - `prop_1_8_exists_y`, `prop_1_8_exists_z`, `prop_1_8_i` … `prop_1_8_v`, `prop_1_8_law_z`.

`lemma_3_11` is not in scope; it has its own plan in `fluctuation-design.md` Part V.

## Sources

- `source/paper.txt` §3 (L1369–L2030) and §4 (L2031–L3143); `source/busemann.pdf` for formulas.
- [BG25 v2] (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt`) §4–§5. The paper copies these proofs "verbatim"; list
  every BG25 step you rely on and the paper's stated changes.
- Source audits `review/source-audit/S3.md` and `S4.md`, in full.
- Reviewed dependency graph `DEPGRAPH.md`: all nodes reachable from these roots. They give the proof topology you must
  cover, including SOURCE_GAP nodes such as `thm:1.6#common-sequence` and the Prop 3.7 premise at Prop 1.8(v)/Lemma 4.12.
- `review/plans/local-limit-design.md` §4. This is the reflection transport design (LL-T1…LL-T6 and the coupling Ψ); it
  covers Prop 4.1's first statement, Argument 4.9, Lemma 4.10 and the reflected parts of Prop 1.8. Integrate it and do
  not redesign it. State clearly which of your packets depend on which LL-T packets.
- `review/plans/fluctuation-design.md` Part IV (B-comb) and the graph's `prop:4.1#law-route-bcomb` route.
- DLQG1 (read-only pattern): its §4/§5 formalization of BG25 for triangulations, in
  `.lake/packages/DirectedDistances/DirectedDistances/**`. Find the files for BG25 Prop 4.3, Lemmas 4.9 and 4.12–4.15,
  Prop 4.7, Lemmas 5.2 and 5.3, and Thm 1.4, and estimate what can be patterned. Measure the closure of any proposed import
  with `python3 -I tools/closure/clos.py`.

## Proved material available (read signatures)

- Sealed anchors:
  - `exists_unique_quadrantLaw`, `prop_2_11_*`, `thm_2_5`, `cor_2_6`, `lemma_2_18`, `prop_3_3`, `lemma_2_14`.
  - Their provider chains under `Internal/{Walk,LocalLimit,KMSW,Quadrant,Mirror,Infinite}/*`.
- Infrastructure: `Infrastructure/Walk/{Fluct,CondWalk}/*`, which includes Lemma 3.10, Lemma 3.12, regeneration
  (`Phat_inter_Fnn`) and cut times.
- Quadrant layer: `Internal/Quadrant/*`, with `lemma_3_8_forward` (the backward half is still open), `QInv`, `Len`.
- Maps side: `Internal/CutGlue/*`, which is in progress for Lemma 2.19.

## The design must contain

1. Per anchor, the proof as precise steps, with Lean-like intermediate statements named after the graph nodes. Give each
   step's inputs and status (proved, planned elsewhere, or new). In particular:
   - the cut-vertex/bead decomposition of the quadrant map and the regeneration structure (Lemma 3.14, Prop 3.7);
   - the §4 stopping-time and independence arguments: τ_k, θ_k, the slices G_k, H_k, and Lemmas 4.4, 4.5, 4.8;
   - the Busemann limit (Thm 1.6, BG25 Thm 1.4 pattern with the four changes, plus the SOURCE_GAP common sequence);
   - the increment properties (Thm 1.7, Prop 1.8).
2. The probability infrastructure each needs: strong Markov at τ_k, i.i.d. slices, Hewitt–Savage, backward martingale.
   Say which pieces exist (`Infrastructure/Walk/StrongMarkov.lean`, `IIDShift.lean`, DLQG1 `IIDHewittSavage`,
   `CountableMarkovTrajectory`, …).
3. Numeric checks of the riskiest deterministic claims, using `tools/ref/geodesic.py` and `quadrant.py`. Report counts.
4. A packet table of Sonnet-sized packets (600–1500 Lean lines each), with dependencies, size estimates and Fable
   candidates. Add a critical-path analysis, including how the packets interleave with the CG, IN and LL-T chains.
5. Ranked risks, open questions, and any statement you believe is not provable as frozen (with the reason). The anchors
   were author-approved (R4), so a suspected defect is a finding for the author, not something to route around.

## Rules

- Read-only, except `review/plans/section34-design.md` and your probes.
- Do not edit frozen files, the graph, `STATUS.md`, `ERRATA.md` or `PLAN.md`.
- No subagents. No background processes.
- Other workers are writing Lean under `Internal/CutGlue/*`; do not touch those files.

## Final message

A summary covering the packet table, the critical path, the top risks, the numeric checks with their outcomes, and any
statement not provable as frozen.
