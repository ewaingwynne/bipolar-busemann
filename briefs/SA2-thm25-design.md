# Brief SA′ — design spike A′: the KMSW bijection for general faces (Thm 2.5), Cor 2.6, Lemmas 2.7, 2.8, 2.18

Goal: a Lean-oriented proof design `review/plans/thm25-design.md` for Thm 2.5 (paper.txt L702–708) in the paper's
convention, with a Python reference implementation of the INVERSE construction, so that M4 can be split into
Sonnet-sized packets. Statements are fixed elsewhere; you design proofs.

Ownership (the only files you may create/edit): `review/plans/thm25-design.md`, a new `tools/ref/kmsw_inverse.py`
(standard library only; import `tools/ref/kmsw.py` read-only — do not edit kmsw.py), untracked probes under
`.lake/probes/spikeA2/` (delete at the end). Hard rules `briefs/_hard_rules.md` apply; no commits, no subagents, no
background processes. Another worker is writing `.lake/probes/surface/`; do not touch it.

Read: `CLAUDE.md`, `review/plans/carriers.md` Rev 2 (§§2–3: the finite carrier `DirectedMapWithMissing (Fin N)`, `DIso`,
`Mnlr`, `KState`, `KIso`/`KReps`, `wf`), `review/audits/AU-carriers.md`, `AU-carriers-2.md`, `review/source-audit/S1.md`
(conventions; Q4: the KMSW19 dictionary), `tools/ref/kmsw.py`, KMSW19 §2 (`source/secondary/kmsw19-arxiv-1511.04068v2/
kmsw19-v2.txt`, Thms 1–2 and proofs: "easternmost downward edge from the active vertex was the last edge adjoined"),
and as a pattern DLQG1's triangle proof (survey `review/M0-survey-maps.md` §2: `KMSWForwardClass`, `bipolarInverseWalk`,
`KMSWPeanoPrefixInduction`; sources under `~/ext-src/dlqg1/DirectedDistances/`).

Design questions:
1. Forward direction: invariants of `KState` along the procedure that give (a) `wf`, (b) the rotation system is a planar
   map (connected, Euler characteristic 2), (c) acyclicity, (d) Lemma 2.7 (1)–(4) (boundary list lengths (2.7),
   monotonicity, sources/sinks), (e) Lemma 2.8, (f) for cone walks: no missing edges, bipolar, source/sink on the outer
   face, boundary lengths (ℓ, r), n edges, face types (y+1, x+1) ↔ steps — i.e. a well-defined map
   `coneClass : ConeWalk n ℓ r → Mnlr n ℓ r`. Give the invariant list and the induction structure.
2. Injectivity: recover the walk from the class (the inverse walk / peeling of the last edge or face, KMSW19 Thm 1 proof),
   in a form that is invariant under `DIso`. 3. Surjectivity: every class in `Mnlr n ℓ r` is hit — the peeling induction on
   n (remove the last-added edge/face of an ARBITRARY bipolar map with boundary (ℓ, r), show the remainder is a bipolar map
   with missing edges of the KMSW shape... or an alternative route, e.g. induction on maps with missing edges matching
   the general (cone-free) procedure). Decide which class of intermediate objects the induction runs over (the paper's
   cone statement alone is not inductive), and write the key lemmas precisely.
4. Implement the inverse in `tools/ref/kmsw_inverse.py` on rotation systems and test exhaustively: inverse∘forward = id on
   all cone walks with n ≤ 8, forward∘inverse ≅ id on all maps produced, and the inverse on the independent rotation-
   system enumeration of kmsw.py (n ≤ 5) — report counts.
5. Cor 2.6 / Lemma 2.18 (weights ↔ step probabilities), and the weighted finite mirror symmetry used by Lemma 2.14
   (C_{n,ℓ,r}(Ω) = C_{n,r,ℓ}(Ω*)) from Thm 2.5 + `mirror`.
Deliverable (≤ 600 lines): packets with Lean-like statements, inputs, proof sketches, size estimates; risks; open questions.
Stop condition: design written with the oracle tests run, or 3 hours of work.
