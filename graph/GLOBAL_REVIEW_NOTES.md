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
