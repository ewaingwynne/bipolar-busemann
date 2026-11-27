# Proof dependency database: Busemann functions for directed distances in bipolar-oriented planar maps

GRAPH_VERSION: 4
ROOTS: thm:1.6, thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv, prop:1.8.exists_y, prop:1.8.exists_z, prop:1.8.i, prop:1.8.ii, prop:1.8.iii, prop:1.8.iv, prop:1.8.v, prop:1.8.law_z, thm:2.5, cor:2.6, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap, lem:2.14, lem:2.15.right, lem:2.15.left, lem:2.18, lem:2.19.leftmost, lem:2.19.rightmost, eq:3.3-3.4.wd, prop:3.3, lem:3.6, prop:3.7, lem:3.11, lem:3.14, prop:4.1, lem:4.7, lem:4.12
CORPUS: source/paper.txt sha256:fbd4099534a932fe2a9be66c1766799c4baa519cb550ca01bf2256fe7ea526e0; secondary source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt, source/secondary/kmsw19-arxiv-1511.04068v2/kmsw19-v2.txt, source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex (hashes in source/SHA256SUMS); re-route records (PROOF_SOURCE of adopted KIND route nodes and their re-route-only steps, ERRATA AUTO-10, AUTO-11, AUTO-16, AUTO-17) review/plans/fluctuation-design.md sha256:dbb70aa63eb04a38ec119d7ef6a0f470a7394c51517109213ea81992d3a0016a, review/plans/local-limit-design.md sha256:3f5528120458550e97ae1a419869e2fe1cda0d79aaa64cfda983d5b4642e732e
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R4, AUTO-1-AUTO-14, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:weights
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); adopted re-routes are KIND route alternatives beside the source's route; routine facts below the step threshold are not nodes
FROZEN_ANCHORS: thm:1.6, thm:1.7.i, thm:1.7.ii, thm:1.7.iii, thm:1.7.iv, prop:1.8.exists_y, prop:1.8.exists_z, prop:1.8.i, prop:1.8.ii, prop:1.8.iii, prop:1.8.iv, prop:1.8.v, prop:1.8.law_z, thm:2.5, cor:2.6, prop:2.11.exists, prop:2.11.limit, prop:2.11.limit_properties, lem:2.13.boundaries, lem:2.13.submap, lem:2.14, lem:2.15.right, lem:2.15.left, lem:2.18, lem:2.19.leftmost, lem:2.19.rightmost, eq:3.3-3.4.wd, prop:3.3, lem:3.6, prop:3.7, lem:3.11, lem:3.14, prop:4.1, lem:4.7, lem:4.12, def:Step, def:Weights, def:Weights.nu, def:Weights.lawZ, def:Weights.lawN, def:IsBipolar, def:XDPKind.dist, def:Mnlr, def:Weights.lawMn, def:KState.step, def:runSteps, def:KReps, def:ConeWalk, def:coneEvent, def:xk, def:yVtx, def:zVtx, def:IsBusemann, def:BusemannExists, def:BusemannAlong, def:stage, def:HalfPlane, def:Vtx, def:betaL, def:betaR, def:Weights.dual, def:LocalMap, def:LocalMap.mirror, def:Weights.IsPlaneLaw, def:Weights.lawMnRooted, def:IsLeftmostGeodesic, def:IsRightmostGeodesic, def:leftPart_opt, def:rightPart_opt, def:Weights.lawMLR, def:eventR, def:tauR, def:ladderH, def:Weights.U, def:IsQuadrantLaw, def:quadA, def:quadB, def:CutVertex, def:IsQMostGeodesic, def:qSideMap, def:IsBead, def:firstBead, def:conditionedLimitPath, def:diffusiveWalk, def:betaV, def:hatMap, def:hatMap_prime, def:tauK, def:thetaX, def:sliceG, def:sliceH
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:a275b2decb78ddddc946e09f942bd7db7a2b76c4ee3a7509ee3c595940a6812e
WRITER: orchestrator/opus-5.5/session-1b1324ca
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive. `ROUTES` lists alternative `KIND: route`
nodes; one route is sufficient. Lean fields are initialized planning metadata and are not evaluated here. Node schema:
see `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.

