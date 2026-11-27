# Dependency-graph extraction specification (frozen before extraction)

Writer (single merger and adjudicator): `orchestrator/opus-5.5/session-1b1324ca`.
Workflow: `~/.claude/skills/build-proof-dependency-graph/SKILL.md` and `references/agent-packets.md`.
Node schema: `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.

STATUS: FROZEN 2026-11-26 (after the M2 freeze, commit 8d25a12, tag `surface-v1`; manifest `frozen-anchor-manifest.json`).

## 1. Roots (frozen theorem anchors; IDs in `graph/anchor-table.md`)

`thm:1.6`, `thm:1.7.i`, `thm:1.7.ii`, `thm:1.7.iii`, `thm:1.7.iv`, `prop:1.8.exists_y`, `prop:1.8.exists_z`, `prop:1.8.i`,
`prop:1.8.ii`, `prop:1.8.iii`, `prop:1.8.iv`, `prop:1.8.v`, `prop:1.8.law_z`, `thm:2.5`, `cor:2.6`, `prop:2.11.exists`,
`prop:2.11.limit`, `prop:2.11.limit_properties`, `lem:2.13.boundaries`, `lem:2.13.submap`, `lem:2.14`, `lem:2.15.right`,
`lem:2.15.left`, `lem:2.18`, `lem:2.19.leftmost`, `lem:2.19.rightmost`, `eq:3.3-3.4.wd`, `prop:3.3`, `lem:3.6`, `prop:3.7`,
`lem:3.11`, `lem:3.14`, `prop:4.1`, `lem:4.7`, `lem:4.12`.

Every graph root is one of these; every other node must feed at least one root. A source result feeding no root is
`EXCLUDED` in coverage with the reason "feeds no current root". (Lemma 3.9 has no consumer in the paper's own proofs
(S3-P6); its role is the BG25-Lemma-4.12 route of Lemma 3.12, see §3.)

## 2. Corpus

Primary: `source/paper.txt` (sha256 `fbd4099534a932fe2a9be66c1766799c4baa519cb550ca01bf2256fe7ea526e0`), lines L80–L3479
(the references start at L3480). It is the `pdftotext -layout` transcript of `source/busemann.pdf` — **read formulas in
the PDF** (Read tool with `pages`). Locators: `source/paper.txt#<stable-anchor>@Lx-Ly`.

Secondary (line-addressable; read and cite where the paper says "verbatim as [BG25, …]" or cites a proof):
- [BG25] v2: `source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` (PDF `bg25-v2.pdf` alongside for formulas). Passages:
  L1911–2192 (Lemmas 4.8–4.12, proofs of Prop 4.3 and Lemma 4.6), L2193–2622 (§4.3: Prop 4.7, Lemmas 4.13–4.15),
  L2739–2886 (§5.2: Lemmas 5.2, 5.3, Thm 1.4 proof), L2887–3131 (§5.3: Lemmas 5.4–5.7, Thm 1.7 proof). For BG25 items the
  verbatim-adapted proof steps are nodes of this graph (ID form `bg25:<item>#<slug>` for BG25 lemmas that the paper uses
  without restating, e.g. `bg25:lem4.9`, `bg25:lem4.13`, `bg25:lem5.2`, `bg25:lem5.3`).
- [KMSW19] v2: `source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt` §2.1–2.2 (proof of the bijection = our Thm 2.5).
- [GHS20]: `source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex` (Prop 3.16, Lemma 3.13; template for the
  proof of Prop 2.11 in Appendix A).
Locators for secondary sources: `<path>#<anchor>@Lx-Ly`. Result numbers follow the compiled PDFs (BG25 **v2** numbering;
the paper sometimes uses v1 numbering, ERRATA E-cand-1: "[BG25, Lemma 3.8]" at L2317 = v2 Lemma 3.10).

External results: `external:<KEY>#<result>` with the paper's citation keys; unnamed standard results `external:standard#<name>`.

## 3. Conventions and rulings to track (`ERRATA.md`)

- R1: Lemma 3.11 is a root; it is proved in full. R2: exclusions (§7). R3: PDF authoritative. R4: the frozen surface.
- AUTO-1 … AUTO-14 (read them). In particular: AUTO-3 (walk-built M_{0,∞}; Def 1.4's geometric description is the second
  part of Lemma 2.13), AUTO-5 (Busemann predicate with finiteness; "for every measurable version"), AUTO-6/AUTO-9 (ball-class
  local topology; laws by cylinder probabilities), AUTO-8 (all x_k exist), AUTO-12 (positive total weight), AUTO-13 (M̂′ flags),
  AUTO-14 (a.s.-defined conjuncts; Lemma 2.13's positional identification as explicit conjuncts).
- **Adopted re-routes (AUTO-10, AUTO-11) are additional `KIND: route` nodes beside the source's own route**, never
  replacements: Lemma 3.12 has two routes — `lem:3.12#route-paper` ([BG25, Lemma 4.12] with Lemmas 3.9–3.11) and
  `lem:3.12#route-direct` (`review/plans/fluctuation-design.md` is NOT a source; model the direct route only by its
  top-level inputs as a SOURCE_GAP-free `route` node citing ERRATA AUTO-10); Lemma 3.9 (route via the exact ladder law),
  the law statement of Prop 4.1 (route via the B-comb identity vs [Ber93]), Appendix A's tools (Rosenthal → Marcinkiewicz–
  Zygmund + Doob; [DZ10] → truncated Hoeffding; [Sto67] → pigeonhole + connector), BG25 Lemma 4.9's last step (needs
  Lemma 3.10 for general s, S3-P9).
- Source-audit findings `review/source-audit/S1–S4.md` (P items): where the source asserts a bridge without proof, model it
  as a `step`/`application` node with `NOTE: SOURCE_GAP: <S-ID> …` (e.g. S3-P3 the domination sentence; S2-Q1 "no sink and
  no source"; S3-P9; S4-P3 Lemma 4.13 Property 2; S4-P5/P6 Argument 4.9 transport; S2-P12 the geodesic prefix property in
  Lemma 2.19; S3-P10 Lemma 3.14's omitted arguments). The intermediate statements IS-1…IS-5 of S4 are step nodes in the
  proofs of Prop 4.1 / Argument 4.9 (SOURCE_GAP where the paper does not state them). Typos are read as corrected; mention
  them in NOTE.
- Design documents `review/plans/*.md` are NOT sources and must not be read for topology. The only Lean files you may
  read are the frozen anchor files listed in `graph/anchor-table.md` (statements only).

## 4. Standing assumptions

`STANDING_ASSUMPTIONS: asm:weights`. One assumption node: `asm:weights` = the weights Ω satisfy (1.3)–(1.5) (L208–229),
`KIND: assumption`, `LEAN_STATUS: ASSUMED` (it is the frozen structure `Weights`). Section-wide settings ("all maps are coupled
through the same walk Z", §4 L2039–2071) are local hypothesis packages: record them in each consuming node's
`SOURCE_HYPOTHESES`.

## 5. External-input policy

Cited results and named standard theorems that a proof explicitly invokes are `KIND: external` leaves (`LEAN_STATUS:
EXTERNAL`); proving them in-project is Lean status, not topology. Canonical IDs (add new ones only with prefix `ext:` and
report them):

| ID | Statement source | Content |
|---|---|---|
| `ext:kmsw19-bijection` | `external:KMSW19#thm2` | the KMSW bijection (Thm 2.5 cites it; its proof is in KMSW19 §2 — the Thm 2.5 node may use KMSW19 §2 steps as nodes instead) |
| `ext:bd94-conditioned` | `external:BD94#thm1` | conditioning a random walk to stay non-negative = h-transform |
| `ext:fel71-wiener-hopf` | `external:Fel71#XVIII.5-thm1` | E[H₁] < ∞ for mean-zero finite-variance walks |
| `ext:fel71-renewal` | `external:Fel71#XI.1` | (Blackwell) renewal theorem |
| `ext:fel71-duality` | `external:Fel71#XII.2` | duality lemma (time reversal) |
| `ext:cc08-lemma4.1` | `external:CC08#lem4.1` | Lemma 3.10 |
| `ext:dw20-thm2` | `external:DW20#thm2` | invariance principle for walks conditioned in a cone |
| `ext:dw15` | `external:DW15` | cone exponent / harmonic function facts used in App. B |
| `ext:ber93` | `external:Ber93#thm2.3-2.4` | jumps below the minimum replaced by +1 ⇒ h-transformed law |
| `ext:sto67-llt` | `external:Sto67#cor1` | local limit theorem |
| `ext:ros70` | `external:Ros70` | Rosenthal's inequality |
| `ext:dz10-ldp` | `external:DZ10#cor6.5.10-thm6.5.12` | LDP for empirical measures of Markov chains |
| `ext:ghs20-lem3.13` | `external:GHS20#lem3.13` | the local map is determined by a window of the walk |
| `ext:ghs20-prop3.16` | `external:GHS20#prop3.16` | local limit of uniform bipolar triangulations (template) |
| `ext:strong-markov-walk` | `external:standard#strong-markov` | strong Markov property of the i.i.d. walk at stopping times |
| `ext:hewitt-savage` | `external:standard#hewitt-savage` | Hewitt–Savage 0-1 law (via [BG25]) |
| `ext:wald` | `external:standard#wald` | Wald's identity |
| `ext:bessel3` | `external:standard#bessel3` | the 3-d Bessel process; BM conditioned to stay positive (App. B, [RY99]) |
| `ext:reflection-principle` | `external:standard#reflection` | reflection principle for BM (App. B, [MP10]) |

Routine algebra, Markov/Chebyshev, union bounds and elementary calculus below the step threshold are not nodes.

## 6. Step threshold

Create a `step` / `application` node when omitting it would hide a plausible independent Lean lemma or an independently
failing obligation: a nontrivial estimate; a construction (one step of the KMSW procedure, the inverse/peeling, the infinite
union, the gluing of M_{0,∞} and M_{−∞,0}, cutting/gluing along a geodesic, the bijection Φ, the concatenated walk Ẑ, the
reflection of a map); an injectivity/inverse/bijection claim; a case split (the cases of Def 2.3; the leftmost/rightmost
cases; k ≥ 0 / k ≤ 0); a parameter or witness choice (ℓ, r, m, d of (A.6), n_k, τ_k, T_k, N_k^L, N_k^R, θ_k); an application
of a theorem whose premises must be discharged (every "by Lemma X" with nontrivial premises; every "verbatim as [BG25, …]"
with its listed changes); a limit interchange or passage to the limit (local limits, j → ∞ in Lemma 2.13); a measurability /
σ-algebra / independence claim; a carrier change (walk ↔ map, finite ↔ infinite map, map ↔ its reflection, map ↔ rooted map
class); a probabilistic decomposition (strong Markov at a stopping time, h-transform densities, conditional laws); or a reused
intermediate claim. An asserted but unproved bridge is a `step` with `NOTE: SOURCE_GAP: …`. Alternatives (the source's route
and an adopted re-route) are separate `KIND: route` nodes.

## 7. Exclusions (orchestrator decides; extractors may propose more with reasons)

Pre-marked in `graph/INVENTORY.md` (ruling R2): the §1.1 overview and announcement paragraphs (L80–101, L119–172, L416–436,
L488–507), the LQG heuristics L263–287 (incl. (1.10)'s γ, which no proof uses), Remark 2.4's second paragraph L686–696,
Remark 2.12, the naming remark/expectation L1534–1539, Remark 3.4, Remark 4.0, Remark A.2; figures and captions (their
content is in the text — if a proof genuinely relies on a figure, map it); citations used only for attribution; results
feeding no root. The mechanical inventory misses a few displays split across lines (e.g. (2.5), (2.14)): add them.

## 8. Frozen anchors (copy these fields exactly; never infer or edit)

See `graph/anchor-table.md` (generated from the manifest; 91 graph anchors: the 35 theorem roots of §1 and 56 source-facing
definitions, each with an owning slice). Definition anchors are `KIND: definition` nodes with IDs `def:<Lean name>`. Other
source definitions are ordinary `definition` nodes with `-` in every `FROZEN_*` field.

## 9. Slices (node ownership is exclusive; read-only context may overlap)

| Slice | Lines | Owns |
|---|---|---|
| A | L80–L841 + KMSW19 §2 | §1: Defs 1.1–1.5, (1.1)–(1.9), `asm:weights`, the statements of Thm 1.6, Thm 1.7, Prop 1.8 (roots; their proofs belong to D/E), x_k, β_0^V, y_k, z_k; §2.1: Defs 2.1–2.3, root `thm:2.5` with its proof from KMSW19 §2 (forward, injective, surjective parts as steps), (2.3), root `cor:2.6` with (2.4)–(2.6), Lemmas 2.7, 2.8 with (2.7)–(2.9); the definition anchors of slice A. |
| B | L842–L1368 + App. A L3144–L3345 + GHS20 Prop 3.16/Lemma 3.13 | §2.2: Def 2.9, Remark 2.10 claims ((2.10), half-plane structure, gluing), roots `prop:2.11.*` with their proof (App. A: Lemma A.1, (A.1)–(A.15), the local-limit argument, both routes for the cited tools), conventions L947–969, roots `lem:2.13.*`, (2.12)–(2.13), root `lem:2.14`, roots `lem:2.15.*`; §2.3: Def 2.16, Def 2.17, root `lem:2.18`, roots `lem:2.19.*` with Φ, (2.19)–(2.21). |
| C | L1369–L2030 + App. B L3346–L3479 + BG25 L1911–L2622 | §3: (3.1)–(3.5), root `eq:3.3-3.4.wd`, Def 3.1 and the construction remark L1493–1531 (claims as nodes, S3-P3 SOURCE_GAP), Defs 3.2, 3.5, 3.13, roots `prop:3.3` (via Lemma 3.8, `bg25:lem4.9`, Lemma 3.12 with two routes), `lem:3.6`, `prop:3.7` (via BG25 §4.3 Lemmas 4.13–4.15 with the five changes), Lemmas 3.8–3.10, root `lem:3.11` (App. B), Lemma 3.12, root `lem:3.14`. |
| D | L2031–L2540 + BG25 L2739–L3131 | §4.1: β_n (4.1), M̂_{n,∞}, M̂′_{n,∞}, root `prop:4.1` (statement only; proof in E), Lemma 4.2, τ_k (4.2), Lemma 4.3; §4.2: the proof of Thm 1.6 (`thm:1.6#proof`, via `bg25:lem5.2`, `bg25:lem5.3` and the four changes); §4.3: Lemma 4.4, Lemma 4.5, θ (4.4), Def 4.6, root `lem:4.7`, Lemma 4.8 (4.5), the proofs of Thm 1.7(i)–(iii) and (iv) (`thm:1.7.i#proof` … `thm:1.7.iv#proof`). |
| E | L2541–L3143 | §4.4: the reflected objects, Argument 4.9 (as step nodes, S4-P5/P6, IS-4/IS-5), Lemma 4.10, the proof of Prop 1.8 (`prop:1.8.*#proof`), (4.6), Def 4.11, root `lem:4.12`; §4.5: the proof of Prop 4.1 (`prop:4.1#proof`: first statement via the reflection with IS-1…IS-3′ as steps, Lemma 4.13 with (4.7)–(4.12), the law statement with two routes ([Ber93] + (4.13)–(4.14) duality, and the B-comb route AUTO-10)). |

Proofs of roots in another slice: the root's owner records DEPS on the canonical assembly ID (`thm:1.6#proof` (D),
`thm:1.7.i#proof` … `thm:1.7.iv#proof` (D), `prop:1.8.<part>#proof` (E), `prop:4.1#proof` (E)); the slice owning the proof
text owns the assembly node and the step nodes inside that proof.

Canonical cross-slice IDs: numbered results `thm:N.M`, `lem:N.M`, `prop:N.M`, `cor:N.M`, `def:N.M` (unfrozen definitions) or
`def:<LeanName>` (frozen definition anchors, §8); numbered displays `eq:N.M`, `eq:A.n`, `eq:B.n`; `lem:A.1`; `arg:4.9`; BG25
items `bg25:<item>`; the assembly IDs above; `def:M0inf` (Def 1.4, the walk-built M_{0,∞}), `def:x_k` if not using the anchor.
Unlabeled steps: `<parent>#<slug>`.

## 10. Field rules (from the template)

Every node block uses exactly the schema fields, in template order. Initial Lean fields: `LEAN_STATUS: NOT_STARTED`
(`EXTERNAL` for external nodes, `ASSUMED` for `asm:weights`), `LEAN_REF: -`, `LEAN_NOTE: -`. `TOPOLOGY_STATUS: PROPOSED`,
`REVIEWER: -`. One `EDGE:` line per DEPS/ROUTES entry, citing where the **consumer's** proof uses it; the EDGE text must not
contain `|` except as the field separator (write `abs()` / `norm()`). `DEPS` direction is `NODE -> prerequisite`. External
nodes are owned by the first slice (alphabetically) that cites them; others refer to the canonical ID and do not redefine it
(the orchestrator deduplicates).
