# Brief R5c — mechanical re-freeze for author ruling R5 (versioned successors)

## Authority

The author ruled R5 (`ERRATA.md`), and AUTO-23 follows from it. Two fresh reviews accepted the candidate:
`review/audits/R5b-review-1.md` and `R5b-review-2.md`.

**For this task only**, this brief grants you write access to:
- the frozen files listed below;
- new frozen files for the new definitions;
- `frozen-anchor-manifest.json`, but only through a tool;
- new tools `tools/manifest_supersede.py` and `tools/packet/*`.

Everything else in hard rule 1 stays read-only. You must not change any byte of a frozen declaration that is not listed
here.

## The project's convention

The lean-orchestrator skill says: "If an approved declaration is wrong, stop. Obtain an author ruling, create a versioned
successor, re-anchor the graph, and invalidate dependent proof/audit status." The successor keeps the Lean names, so that
no theorem statement's text changes. In the manifest:
- each affected entry is replaced by a successor with id `….v2`;
- `contract.version` is "2";
- `author_approval.approval_version` is "2";
- `approval_ref` is "ERRATA.md R5, AUTO-23; review/approvals/M5-surface-amendment.md; review/audits/R5b-review-1.md; review/audits/R5b-review-2.md";
- `approved_at` is 2026-11-27;
- all hashes are recomputed;
- a new field `"supersedes": "<old id>"` records the predecessor, if the checker allows it. If it does not, record the
  supersession in a new top-level list or in ERRATA, and report which you chose.

The existing `tools/manifest_add.py` refuses to overwrite. Write `tools/manifest_supersede.py`, modelled on it, which
replaces exactly the named entries and recomputes their hashes. Make the check tool accept the result unchanged if
possible. If the check tool needs a change, keep it minimal and report the diff.

## Changes

1. **New frozen definitions.** Create one file each, under `BipolarBusemann/Frozen/Quadrant/` or
   `BipolarBusemann/Frozen/Infinite/` as appropriate, with each declaration's text exactly as accepted in
   `.lake/probes/r5/Candidate.lean`, but with the primes removed:
   - `rightPathEdgesHalf`
   - `leftPathEdgesHalf`
   - `BetweenFacesHalf`
   - `BetweenEdgesHalf`

   Each file needs the module header, imports, docstring and `paper.txt` locator.
2. **Replaced bodies.** `IsQMostGeodesic` and `sliceH` get the candidate's text (F1 version), with names unprimed.
   - Fix the `IsQMostGeodesic` docstring: remove the false claim that the barrier clause is implied, and state that it is
     now explicit.
   - Do **not** freeze `sliceH'lit`.
3. **Unchanged dependants.** `qGeodFrom`, `qGeod`, `qGeodY`, `thetaX`, `sliceG` and `qSideMap` keep their bytes. They
   refer to the repaired names, but their definition closures change, so their manifest entries are re-hashed or
   re-versioned as the checker requires.
4. **Anchors.** `lemma_3_6`, `lemma_4_7`, `lemma_4_12` and `prop_3_7` keep the same statement bytes. They become successor
   entries (`.v2`) with refreshed `definition_closure`, ABI and prefix/suffix hashes, and state DRAFT_SORRY.
5. **Locators (M-1/M-2).** Correct the `paper.txt` locators in these docstrings and their manifest `source.range`, using
   the corrected lines from the graph (ERRATA M-1, M-2):

   | Declaration | Old locator | Corrected locator | State |
   |---|---|---|---|
   | `prop_1_8_iii` | L452 | L456–457 | draft |
   | `prop_1_8_iv` | L474 | L480 | draft |
   | `prop_1_8_v` | L476 | L482 | draft |
   | `stage` | L847–856 | L859–861, or L847–861 | definition |
   | `lemma_2_18` | L1211–1226 | L1211–1236 | **SEALED** |
   | `lemma_2_19_rightmost` | L1283–1285 | L1272–1279 | draft |
   | `prop_2_11_limit` | L927–933 | L925–933 | **SEALED** |

   Change only the locator text inside each docstring.
   - The sealed ones stay SEALED, with their proof bodies unchanged. Their successor entries get a recomputed
     `prefix_sha256`, and the ABI must be unchanged; verify this.
   - Changing the `stage` docstring changes its whole-file hash, so every entry whose `definition_closure` contains
     `stage` must be re-hashed. List them.
   - Because a sealed anchor's docstring changes, re-check its seal: the body must still be exactly
     `by exact <implementation>`.
6. **Build and gate.** Run `lake build` on every changed or new frozen module, and on every frozen module that imports
   one. `CHECK_TRACKED=1 tools/check.sh` must end with ALL CHECKS PASSED, in particular ABI OK and EXTERNALS OK for the 9
   sealed theorems.
   - The gate only sees tracked files. New files must be `git add`-ed before it can see them. You may stage your new
     frozen files with `git add -N`, but do not commit.
7. **Byte audit.** Write a script that diffs every frozen file against `HEAD` and classifies each change as one of:
   - new file;
   - body replaced (IsQMostGeodesic, sliceH);
   - docstring locator only;
   - unchanged.

   Report its output. No other change may appear.

## Rules

- Do not commit; the orchestrator commits.
- No subagents. No background processes. Use `timeout`.
- Another worker is writing `BipolarBusemann/Internal/CutGlue/Inverse*`; do not touch it.
- Disk is tight. Prefer `lake build` of only the affected modules, then run the gate once.

## Report

- the files changed, with the byte-audit output;
- every manifest entry replaced (old id → new id);
- the tool diffs;
- the build and gate outputs;
- anything unexpected.
