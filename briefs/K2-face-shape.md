# Brief K2 — the face-shape lemma FS (Thm 2.5 surjectivity input)

Goal: packet K2 of `review/plans/thm25-design.md` §5 (read it, and §§1–4 for the carrier): for a finite directed map with
missing edges `M : DirectedMapWithMissing (Fin N)` (DLQG1 carrier; the frozen `Rep`/`IsBipolar` in
`BipolarBusemann/Frozen/Maps/` say what a bipolar map is) that is planar (connected, Euler characteristic 2), acyclic on its
present edges, without missing edges, with exactly one source and one sink (both on the external face — the frozen
`IsBipolar`), prove:
(i) every non-pole vertex has exactly two switch corners (the in-block then the out-block around it);
(ii) every face has exactly two extremal corners, so its face cycle (`faceSucc`-orbit) is one forward run followed by one
backward run;
(iii) poles have no switch corners; for the external face the two extremal corners are at the source and the sink, so the
outer cycle is the left boundary path followed by the reverse of the right boundary path;
and the corollaries (1)–(3) of the design used by `peel` (state them as the design does; if a corollary needs the KMSW state
setting, state it for `kmap s h` of K1K3 — `BipolarBusemann/Internal/KMSW/KMap.lean`, `KMapPlanar.lean`).
Proof: the double count over corners in design §5 (Σ_f ext(f) = Σ_v (deg v − sw v), Σ deg = 2E, χ = 2).
Also prove the "start of the surjectivity induction" statement of design §5: for M ∈ `Rep n ℓ r` the outer cycle decomposes
into a forward run of length ℓ and a backward run of length r, and the face types (a, b) of inner faces are
(#backward darts, #forward darts) consistently with the frozen `faceType` (with its no-missing-edges hypothesis).
Placement: new modules under `BipolarBusemann/Internal/Maps/` (≤ 1500 lines each; module headers). Never import
`Frozen/Anchors/*` or `Internal/Anchors/*`. Validation: `lake build` per module; `#print axioms` (probe `.lake/probes/k2/`,
deleted); grep. Hard rules `briefs/_hard_rules.md`. Ownership: ONLY new files in `BipolarBusemann/Internal/Maps/` and
`.lake/probes/k2/`. Another worker writes `graph/packets/`.
Stop condition: FS (i)–(iii) + corollaries proved, or 4 hours (report exact status). Report: files, signatures, approach,
commands + outputs, axioms.
