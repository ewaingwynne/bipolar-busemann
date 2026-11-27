# Records the global review must check (orchestrator changes after or beside the slice reviews)

Every record listed here was written or changed by the orchestrator, so no slice reviewer saw it in its final form.
Records added by a slice reviewer's fixes are listed by `tools/mark_reviewed.py` as deferred. They are also
PROPOSED and included here.

## Slice A
- `claim:1.3.xk-directed-path` (new node from fix F8 of reviewer A).

## Slice B
- **AUTO-17 re-route placement for Lemma A.1.** New: `lem:A.1#A5-route-paper`, `lem:A.1#A5-route-truncation`,
  `lem:A.1#truncation-drift`, `lem:A.1#no-excursion`. Changed after the review: `lem:A.1#A5-assembly` (DEPS → ROUTES),
  `lem:A.1#part3-lower` (one route), `eq:A.10` (one route), `ext:sto67-llt` (NOTE), the coverage items `inv:eq:A.10` and
  the one naming `lem:A.1#route-sto67`. Removed: `lem:A.1#route-pigeonhole`, `eq:A.10#route-mz-doob`,
  `ext:marcinkiewicz-zygmund`. Check: the route is statement-preserving for `lem:A.1#A5-assembly`, using the CORPUS record
  review/plans/local-limit-design.md §1.3, L51–L71.
- `cov:ext:doob-lp-maximal` (new item). The external is now consumed only by `lem:3.12#route-direct`.
- `rem:2.10#half-plane-backward`, `inv:eq:2.14` (new records from reviewer B's fixes).

## Slice C
- `lem:3.12#persistence-bound` (new node from fix F33 of reviewer C). This is the persistence bound the AUTO-10 direct route
  needs. Its PROOF_SOURCE is the CORPUS record review/plans/fluctuation-design.md, L121–L152.

## Slice D
- `thm:1.6#common-sequence` (new SOURCE_GAP node from fix F22 of reviewer D). Def 1.5(1) asks for one sequence `{w_j}`
  reached from every `x_k`, and BG25 (1.2) has no such clause.

## Slice E
- `prop:4.1#bcomb-ladder-law` (new re-route-only step from fix F19 of reviewer E): the exact ladder-height law used by
  B-comb. The orchestrator pinned its STATEMENT_SOURCE and PROOF_SOURCE to Lemma F4 of the CORPUS record
  review/plans/fluctuation-design.md (L65–L66 and L65–L72).

## After the global review (for the global verifier)
- New nodes from global fixes F4 and F6: `lem:A.1#truncated-transfer` and `lem:3.12#U-subadditive`.
- Records the global fixes changed: `prop:1.8.v#apply-prop-3.7`, `lem:4.12#independence-sides`, `lem:A.1#pigeonhole-mass`,
  `lem:A.1#A5-route-truncation`, `lem:3.12#route-direct`, `lem:3.12#persistence-bound`, `prop:4.1#bcomb-ladder-law`,
  `ext:doob-lp-maximal`, `lem:3.9#route-ladder-law`, `prop:2.11#maps-local-limit`.
- Orchestrator changes after the global review (AUTO-18): `ext:ghs20-prop3.16` removed; the items `inv:cite:L934:GHS20`
  and `inv:proposition:3.16` are EXCLUDED; the two new nodes added to the dispositions naming
  `lem:A.1#A5-route-truncation` and `lem:3.12#route-direct`.

## After the verifier (for the second verifier)
- New node from verifier fix F3: `lem:A.1#exact-connector`.
- Records the verifier's fixes changed: `lem:A.1#truncation-drift` (F1, stronger drift bound), `lem:A.1#A5-route-truncation`
  (F2), `lem:3.12#route-direct` (F4, adds `lem:3.9`), `prop:4.1#bcomb-ladder-law` (F5, locators only).
- Orchestrator: `lem:A.1#connector-path` and `lem:A.1#loop-padding` removed. Their only consumer was the route, which now
  uses `lem:A.1#exact-connector`. The coverage disposition that named them now names `lem:A.1#exact-connector`.
