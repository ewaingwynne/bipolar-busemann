# Brief AU-M1-defs — independent pre-approval audit of the definitions of the statement surface

Goal: a fresh, refute-first audit of every DEFINITION (def, structure, abbrev, instance, inductive) in the candidate
`.lake/probes/surface/Surface.lean` (sha256 c920567252072780d45022e71759541b6a7c86e91eec4a8db4ea0772e766f625; definitions =
everything before the first `theorem`), following `~/.claude/skills/lean-statement-audit/SKILL.md` "definition audit"
(pre-approval mode: pin by hash and names) and the orchestrator skill's "Admit definitions by their mathematics": a
definition must mean the source object on its whole public carrier — no fallback/default branches with invented
behaviour, no valid-locus-only semantics, no arbitrary witness choice (Classical.choose only from a ∃! or from an
eventual-value existence whose value is unique), no over-broad carrier with invented off-source behaviour, no
characterization promised for later. Another auditor is checking the 35 theorems separately; you check the definitions
they rest on.

Ownership: ONLY `review/audits/AU-M1-defs.md` and untracked probes under `.lake/probes/auD/` (delete at the end).
`.lake/probes/surface/` is read-only. Hard rules `briefs/_hard_rules.md` (no commits, no subagents, no background
processes; `timeout` on long commands). Another worker writes `review/audits/AU-M1-anchors.md` and `.lake/probes/auA/`.

Read: the paper (PDF via the Read tool with `pages`; transcript for locators), `ERRATA.md` (R1–R3, AUTO-1..12, S1–S4),
`review/source-audit/S1.md` ("Lean-relevant conventions"), `review/plans/carriers.md` Rev 2, `review/audits/AU-carriers.md`,
`AU-carriers-2.md` (were their fixes applied?), the writers' notes in `.lake/probes/surface/` (`ANCHORS.md` RC list), and
the reference models `tools/ref/kmsw.py`, `quadrant.py`, `geodesic.py`, `kmsw_inverse.py`.

Method: group the ~250 definitions (steps/weights/laws; finite maps, classes, weights; KMSW machine; cone walks/events;
finite geodesics/sides/parts; infinite stages, quivers, Glue/Vtx, evLim, x_k, leftmost/rightmost rules, β paths, y/z;
plane/half-plane sides; local topology RFMap/BallClass/RestrictRel/LocalMap/mirror/extraction/lawMnRooted/IsPlaneLaw;
quadrant map, cut vertices, first bead; ladder process, U, IsQuadrantLaw, A_n/B_n; τ_k, geodesics, θ, slices, M̂, M̂′, M̊;
Busemann predicate; the Part-3 support definitions). For each group give per-definition verdicts ACCEPT /
ACCEPT-WITH-FIX (exact replacement text) / REJECT, re-deriving the meaning yourself; flag every `getD`/`headD`/`toNat`/
`.get!`/`Option.getD`/default branch and decide whether it is unreachable on the paper's objects (then say what invariant
must be proved before sealing) or a genuine junk branch (then REJECT). Exercise the untested layers (F0a/F0b notes: sides,
`IsRestriction`, geodesics, `leftPart?`/`rightPart?`, slices, `hatMap`, `qSideMap`, `ladderT`, `Weights.U`) on at least
one small example each in a probe (copy the candidate into `.lake/probes/auD/` and append `#eval`/`example`s; use `decide`
where possible). Check that `IsQuadrantLaw` transcribes (3.3)/(3.4), `Weights.U` transcribes (3.2), `lawMnRooted`
transcribes "rooted at a uniformly chosen edge", and that the Busemann predicate transcribes Def 1.5 with AUTO-5.

Report (`review/audits/AU-M1-defs.md`): verdict table by group, findings with exact fix text, the list of
"before-sealing" invariants, residual risks. Stop condition: all definitions audited, or 4 hours (then report coverage).
