#!/usr/bin/env python3
"""Inverse of the general-face KMSW procedure (peeling the last edge / face), on rotation systems.

Pure Python 3 standard library; imports tools/ref/kmsw.py read-only (the forward procedure).
Run:   python3 -I tools/ref/kmsw_inverse.py selftest [--nmax K] [--qmax K] [--jobs J]

Object peeled (the induction class Q of review/plans/thm25-design.md)
----------------------------------------------------------------------
A marked map  RS = (phi, miss, UL, UR, LR, LL)  in the conventions of kmsw.py: edge e has darts 2e (forward,
tail -> head) and 2e+1; phi = face permutation; missing edges are exactly UR u LL; the external face is the
phi-cycle  fwd(UL) + fwd(UR) + bwd(rev LR) + bwd(rev LL).  Only  phi, miss  and the four lists are used: the
inverse never looks at stage ids, creation labels or the `faces` record.

peel(RS)  recovers the LAST step t and the previous marked map  RS'  with  step(RS', t) = RS  (up to relabelling):
  lam = UL[-1], T = head(lam), s = tail(lam), B-outdeg = number of edges (missing ones included) leaving a vertex.
  (a) deg(T) = 1                 ->  t = east (case 1b):  delete lam and T; UL, LR lose their last edge.
  (b) outdeg(s) = 1              ->  t = east (case 1a):  lam becomes missing:  UL := UL[:-1], UR := [lam] + UR.
  (c) otherwise (outdeg(s) >= 2) ->  t = (-x, y):  F = face of the dart 2*lam+1 has (y+1) backward and (x+1)
      forward darts; its forward run is  m missing LL edges (first) followed by the present edges `consumed`;
      delete lam, the y UR edges of F and the m LL edges of F; UL := UL[:-1] + consumed, UR := UR[y:],
      LL := LL[m:].
"""
import sys
import os
import random
import itertools
import multiprocessing as mp
from collections import Counter, defaultdict

_here = os.path.dirname(os.path.abspath(__file__))
if _here not in sys.path:               # python3 -I removes the script directory from sys.path
    sys.path.insert(0, _here)
import kmsw                              # noqa: E402  (read-only import)
from kmsw import (STEP_E, Stage, PMap, outer_cycle, perm_cycles, run_walk, cone_walks, steps_upto)  # noqa: E402


class PeelError(Exception):
    """The marked map violates the structural facts the peeling relies on (a gap in the induction class)."""


class RS:
    __slots__ = ("phi", "miss", "UL", "UR", "LR", "LL")

    def __init__(self, phi, miss, UL, UR, LR, LL):
        self.phi = list(phi)
        self.miss = list(miss)
        self.UL, self.UR, self.LR, self.LL = tuple(UL), tuple(UR), tuple(LR), tuple(LL)

    # -- constructors ---------------------------------------------------------------------------
    @classmethod
    def from_stage(cls, st):
        return cls(st.phi, [r[2] for r in st.E], st.UL, st.UR, st.LR, st.LL)

    @classmethod
    def init(cls):
        return cls([1, 0], [False], (0,), (), (0,), ())

    @property
    def ne(self):
        return len(self.miss)

    def present(self):
        return sum(1 for m in self.miss if not m)

    # -- invariants ---------------------------------------------------------------------------
    def sigma(self):
        D = len(self.phi)
        inv = [0] * D
        for d, p in enumerate(self.phi):
            inv[p] = d
        return [inv[d] ^ 1 for d in range(D)]

    def vertex_ids(self):
        vid = [0] * len(self.phi)
        for i, c in enumerate(perm_cycles(self.sigma())):
            for d in c:
                vid[d] = i
        return vid

    def pmap(self, active=True):
        D = len(self.phi)
        outer = outer_cycle(self.UL, self.UR, self.LR, self.LL)
        return PMap(list(self.phi), [d % 2 == 0 for d in range(D)], outer,
                    [self.miss[d >> 1] for d in range(D)], 2 * self.UL[-1] if active else -1)

    def canon(self, active=True):
        return self.pmap(active).canonical()

    def check_outer(self):
        exp = outer_cycle(self.UL, self.UR, self.LR, self.LL)
        for i, d in enumerate(exp):
            if self.phi[d] != exp[(i + 1) % len(exp)]:
                raise PeelError("outer cycle is not a phi-cycle")


def _set_cycle(phi, cyc):
    n = len(cyc)
    for i, d in enumerate(cyc):
        phi[d] = cyc[(i + 1) % n]


def _compact(rs, removed_edges, UL, UR, LR, LL, new_outer):
    """New RS on the edges not in removed_edges (relabelled in increasing order); `new_outer` is the new outer cycle
    (darts of old ids) which replaces every cycle through a removed edge / the old outer cycle."""
    keep = [e for e in range(rs.ne) if e not in removed_edges]
    nid = {e: i for i, e in enumerate(keep)}
    phi = list(rs.phi)
    _set_cycle(phi, new_outer)
    nphi = [0] * (2 * len(keep))
    for e in keep:
        for b in (0, 1):
            d = 2 * e + b
            p = phi[d]
            if (p >> 1) in removed_edges:
                raise PeelError("a kept dart has a removed successor (dart %d -> %d)" % (d, p))
            nphi[2 * nid[e] + b] = 2 * nid[p >> 1] + (p & 1)
    mp_ = lambda L: tuple(nid[e] for e in L)
    return RS(nphi, [rs.miss[e] for e in keep], mp_(UL), mp_(UR), mp_(LR), mp_(LL))


def peel(rs):
    """Return (step, previous RS).  Raises PeelError if the structural facts used by the argument fail."""
    if rs.present() < 2:
        raise PeelError("nothing to peel")
    vid = rs.vertex_ids()
    nv = max(vid) + 1
    deg = [0] * nv
    outdeg = [0] * nv
    for d in range(len(rs.phi)):
        deg[vid[d]] += 1
        if d % 2 == 0:
            outdeg[vid[d]] += 1            # all edges (missing too) carry the reference orientation
    lam = rs.UL[-1]
    T, s = vid[2 * lam + 1], vid[2 * lam]
    UL, UR, LR, LL = rs.UL, rs.UR, rs.LR, rs.LL
    if deg[T] == 1:                                                        # (a)  case 1b
        if UR or LR[-1] != lam or len(UL) < 2 or len(LR) < 2:
            raise PeelError("pendant active edge but UR nonempty / lam not last of LR / boundary too short")
        UL2, LR2 = UL[:-1], LR[:-1]
        new_outer = outer_cycle(UL2, UR, LR2, LL)
        return STEP_E, _compact(rs, {lam}, UL2, UR, LR2, LL, new_outer), "1b"
    if outdeg[s] == 1:                                                     # (b)  case 1a
        if len(UL) < 2:
            raise PeelError("case 1a with |UL| = 1")
        r2 = RS(rs.phi, rs.miss, UL[:-1], (lam,) + UR, LR, LL)
        r2.miss[lam] = True
        return STEP_E, r2, "1a"
    # (c) face step
    c = [2 * lam + 1]
    while rs.phi[c[-1]] != 2 * lam + 1:
        c.append(rs.phi[c[-1]])
    q = 0
    while q + 1 < len(c) and c[1 + q] % 2 == 0:
        q += 1
    fwd, bwd = c[1:1 + q], c[1 + q:]
    if q == 0 or any(d % 2 == 0 for d in bwd):
        raise PeelError("face right of lam is not bipolar-shaped: %r" % (c,))
    y = len(bwd)
    if len(UR) < y or [d >> 1 for d in bwd] != [UR[i] for i in range(y - 1, -1, -1)] \
            or any(d % 2 == 0 for d in bwd):
        raise PeelError("left boundary of F is not an initial segment of UR (y=%d)" % y)
    m = 0
    while m < q and rs.miss[fwd[m] >> 1]:
        m += 1
    if [d >> 1 for d in fwd[:m]] != list(LL[:m]) or any(rs.miss[d >> 1] for d in fwd[m:]):
        raise PeelError("missing darts of the right run of F are not an initial segment of LL")
    consumed = tuple(d >> 1 for d in fwd[m:])
    if m > 0 and len(UL) != 1:
        raise PeelError("m > 0 but |UL| > 1")
    x = q - 1
    UL2, UR2, LL2 = UL[:-1] + consumed, UR[y:], LL[m:]
    removed = {lam} | set(UR[:y]) | set(LL[:m])
    new_outer = outer_cycle(UL2, UR2, LR, LL2)
    return (-x, y), _compact(rs, removed, UL2, UR2, LR, LL2, new_outer), "2"


def inverse_walk(rs):
    """Peel down to the initial state; return (walk, list of cases).  Raises PeelError on a gap."""
    steps, cases = [], []
    while rs.present() > 1 or rs.ne > 1:
        st, rs, case = peel(rs)
        steps.append(st)
        cases.append(case)
    if rs.canon() != RS.init().canon():
        raise PeelError("did not end at the initial state")
    steps.reverse()
    cases.reverse()
    return steps, cases


def forward_rs(walk):
    return RS.from_stage(run_walk(walk))


# ---------------------------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------------------------
def test_peel_prefixes(word):
    """For every prefix of `word`: peel(state_j) = (step_j, state_{j-1}) up to isomorphism (incl. missing flags,
    active edge).  Returns (#checked, case counter)."""
    st = Stage.initial(0, True)
    prev = RS.from_stage(st)
    cnt = Counter()
    for s in word:
        st = st.step(s)
        cur = RS.from_stage(st)
        cur.check_outer()
        got, back, case = peel(cur)
        assert got == s, "recovered step %r != %r (word %r)" % (got, s, word)
        assert back.canon() == prev.canon(), "peeled state is not the previous state (word %r)" % (word,)
        cnt[case] += 1
        prev = cur
    return cnt


def _t1_task(args):
    alphabet, N, prefix = args
    cnt = Counter()
    nw = 0

    def rec(st, prev, word):
        nonlocal nw
        if word:
            cur = RS.from_stage(st)
            got, back, case = peel(cur)
            assert got == word[-1], "step mismatch %r vs %r (word %r)" % (got, word[-1], word)
            assert back.canon() == prev.canon(), "peeled != previous (word %r)" % (word,)
            cnt[case] += 1
            nw += 1
        if len(word) == N:
            return
        cur = RS.from_stage(st)
        for s in alphabet:
            rec(st.step(s), cur, word + [s])
    st = Stage.initial(0, True)
    prev = RS.from_stage(st)
    for s in prefix:
        prev = RS.from_stage(st)
        st = st.step(s)
    if prefix:
        # check the prefix node itself plus its subtree
        rec2 = (st, prev, list(prefix))
        cur = RS.from_stage(st)
        got, back, case = peel(cur)
        assert got == prefix[-1] and back.canon() == prev.canon()
        cnt[case] += 1
        nw += 1
        for s in alphabet:
            rec(st.step(s), cur, list(prefix) + [s])
    return nw, cnt


def t1_general(maxc, N, jobs):
    """peel . step = id on every state reachable by a general (not cone) word with <= N steps, coords <= maxc."""
    alphabet = steps_upto(maxc)
    tasks = [(alphabet, N, (s,)) for s in alphabet]
    nw, cnt = 0, Counter()
    with mp.get_context("fork").Pool(jobs) as pool:
        for a, c in pool.imap_unordered(_t1_task, tasks):
            nw += a
            cnt.update(c)
    return nw, cnt


def t2_random(num, seed=5):
    rng = random.Random(seed)
    alphabet = steps_upto(5)
    cnt = Counter()
    steps = 0
    for _ in range(num):
        w = [STEP_E if rng.random() < 0.4 else rng.choice(alphabet) for _ in range(rng.randint(10, 40))]
        cnt.update(test_peel_prefixes(w))
        steps += len(w)
    return steps, cnt


def t3_cone(nmax):
    """inverse_walk(map of cone walk) = the walk, and forward(inverse) = the same map, all cone walks n <= nmax."""
    lines = []
    for n in range(1, nmax + 1):
        tot = 0
        cases = Counter()
        for (l, r), walks in cone_walks(n).items():
            for w in walks:
                rs = forward_rs(w)
                got, cs = inverse_walk(rs)
                assert tuple(got) == tuple(w), "inverse(forward(w)) != w for %r -> %r" % (w, got)
                assert forward_rs(got).canon() == rs.canon()
                cases.update(cs)
                tot += 1
        lines.append((n, tot, dict(cases)))
    return lines


def _normalise(phi, fwd, outer_cycle_darts):
    """Relabel darts so that the forward dart of edge e is 2e.  Returns (phi', outer cycle in new labels)."""
    D = len(phi)
    ren = [0] * D
    for e in range(D // 2):
        a, b = 2 * e, 2 * e + 1
        if fwd[a]:
            ren[a], ren[b] = a, b
        else:
            ren[a], ren[b] = b, a
    nphi = [0] * D
    for d in range(D):
        nphi[ren[d]] = ren[phi[d]]
    return nphi, [ren[d] for d in outer_cycle_darts]


def rs_from_unmarked(phi, fwd, cyc):
    """Marked map (no missing edges) from a bipolar map with outer face cycle `cyc`: UL = forward run, LR = reversed
    backward run (the outer cycle of a bipolar map with source and sink on it is one run of each)."""
    nphi, c = _normalise(phi, fwd, cyc)
    n = len(c)
    flags = [d % 2 == 0 for d in c]
    start = next(i for i in range(n) if flags[i] and not flags[i - 1])
    c = c[start:] + c[:start]
    flags = flags[start:] + flags[:start]
    k = flags.index(False)
    if any(flags[k:]) or not all(flags[:k]):
        raise PeelError("outer face is not one forward run followed by one backward run")
    UL = tuple(d >> 1 for d in c[:k])
    LR = tuple(d >> 1 for d in reversed(c[k:]))
    return RS(nphi, [False] * (len(phi) // 2), UL, (), LR, ())


def _brute_task(args):
    n, first = args
    D = 2 * n
    rest = [d for d in range(D) if d != first]
    out = []
    seen = set()
    for p in itertools.permutations(rest):
        sigma = [0] * D
        sigma[0] = first
        for i, v in enumerate(p):
            sigma[i + 1] = v
        sinv = [0] * D
        for d, s_ in enumerate(sigma):
            sinv[s_] = d
        phi = [sinv[d ^ 1] for d in range(D)]
        if len(perm_cycles(sigma)) - n + len(perm_cycles(phi)) != 2:
            continue
        reach = {0}
        stack = [0]
        while stack:
            d = stack.pop()
            for nb in (d ^ 1, sigma[d]):
                if nb not in reach:
                    reach.add(nb)
                    stack.append(nb)
        if len(reach) != D:
            continue
        for mask in range(2 ** n):
            fwd = [((d % 2 == 0) != bool((mask >> (d >> 1)) & 1)) for d in range(D)]
            base = PMap(phi, fwd, range(D))
            acyc, sources, sinks, _ = base.bipolar_info()
            if not (acyc and len(sources) == 1 and len(sinks) == 1):
                continue
            vid = base.vertex_ids()
            s_, t_ = sources[0], sinks[0]
            for c in base.face_cycles():
                vs = {vid[d] for d in c}
                if s_ in vs and t_ in vs:
                    code = PMap(phi, fwd, c).canonical()
                    if code not in seen:
                        seen.add(code)
                        out.append((phi, fwd, c))
    return out


def t4_brute(n, jobs):
    """Independent enumeration of all bipolar plane maps with n edges (kmsw.py's method, rotation systems): the inverse
    must give a cone walk whose forward map is isomorphic to the given one.  Returns (#maps, #distinct walks)."""
    D = 2 * n
    reps = {}
    with mp.get_context("fork").Pool(jobs) as pool:
        for found in pool.imap_unordered(_brute_task, [(n, f) for f in range(D)]):
            for phi, fwd, c in found:
                reps.setdefault(PMap(phi, fwd, c).canonical(), (phi, fwd, c))
    walks = set()
    for code, (phi, fwd, c) in reps.items():
        rs = rs_from_unmarked(phi, fwd, c)
        w, _ = inverse_walk(rs)
        l, r = len(rs.UL), len(rs.LR)
        # cone walk conditions
        L = R = 0
        mR = 0
        for s in w:
            L += s[0]
            R += s[1]
            assert L >= 0
            mR = min(mR, R)
        assert (L, R) == (l - 1, -r + 1) and R == mR, "inverse walk is not a cone walk for (l,r)"
        back = forward_rs(w)
        assert back.canon(active=False) == rs.canon(active=False), "forward(inverse(M)) is not M"
        walks.add(tuple(w))
    assert len(walks) == len(reps)
    return len(reps), len(walks)


# -- intrinsic enumeration of the class Q (independent of the procedure) ----------------------------------
def q_markings(B, check_p3=True, check_disjoint=True):
    """All markings (T, sp) of the bipolar map B (an RS with no missing edges: B.UL = left path from the source u,
    B.LR = right path) satisfying the intrinsic definition of Q:
      * UL = A[:i] (i >= 1), UR = A[i:];  LL = Bp[:j], LR = Bp[j:] (j <= |Bp| - 1)         (A = left, Bp = right path)
      * the missing edge sets UR, LL are disjoint from each other and from UL, LR
      * (P3)  every vertex of the UR path (T, ..., tp) has exactly one outgoing edge in B, except tp (none);
              every vertex of the LL path (u, ..., sp) has no incoming edge in B other than its LL edge.
    Yields RS objects."""
    A, Bp = B.UL, B.LR
    vid = B.vertex_ids()
    nv = max(vid) + 1
    outd = [0] * nv
    ind = [0] * nv
    for e in range(B.ne):
        outd[vid[2 * e]] += 1
        ind[vid[2 * e + 1]] += 1
    Av = [vid[2 * A[0]]] + [vid[2 * e + 1] for e in A]
    Bv = [vid[2 * Bp[0]]] + [vid[2 * e + 1] for e in Bp]
    for i in range(1, len(A) + 1):
        if check_p3 and not all(outd[Av[k]] == 1 for k in range(i, len(A))):
            continue
        for j in range(0, len(Bp)):
            if check_p3:
                if not all(ind[Bv[k]] == 1 for k in range(1, j + 1)):
                    continue
            UL, UR, LL, LR = A[:i], A[i:], Bp[:j], Bp[j:]
            if check_disjoint:
                miss = set(UR) | set(LL)
                if len(miss) != len(UR) + len(LL) or miss & (set(UL) | set(LR)):
                    continue
            miss = set(UR) | set(LL)
            yield RS(B.phi, [e in miss for e in range(B.ne)], UL, UR, LR, LL), (i, j)


def count_words(N):
    """Number of step words whose final state has exactly N edges (missing ones counted), by DFS on boundary lengths:
    a state is (|E|, |UL|); step east costs 1 edge (|UL| +1 or same net: see below).  Computed with the real Stage."""
    cnt = 0
    stack = [Stage.initial(0, False)]
    while stack:
        st = stack.pop()
        ne = len(st.E)
        if ne == N:
            cnt += 1
        if st.UR or ne < N:                      # east through a missing edge (1a) costs no new edge
            stack.append(st.step(STEP_E))
        if ne >= N:
            continue
        k = len(st.UL)
        for x in range(0, N):
            for y in range(0, N):
                m = x - min(k - 1, x)
                if ne + 1 + m + y <= N:
                    stack.append(st.step((-x, y)))
    return cnt


def t5_q_class(Nmax, check_p3=True, check_disjoint=True, stop_on_fail=True):
    """For N = 2..Nmax: every Q-marking of every bipolar map with N edges peels down to the initial state and forward(inverse)
    reproduces it (with missing flags and active edge); number of markings equals the number of words with N edges."""
    lines = []
    for N in range(1, Nmax + 1):
        # all bipolar maps (with a marked external face) with N edges: the cone maps (complete by the Baxter count)
        maps = []
        for (l, r), walks in cone_walks(N).items():
            for w in walks:
                maps.append(forward_rs(w))
        nq = 0
        fails = Counter()
        example = {}
        cases = Counter()
        seen = set()
        for B in maps:
            for rs, (i, j) in q_markings(B, check_p3, check_disjoint):
                nq += 1
                try:
                    rs.check_outer()
                    if not rs.UL or not rs.LR:
                        raise PeelError("empty UL or LR")
                    w, cs = inverse_walk(rs)
                    back = forward_rs(w)
                    if back.canon() != rs.canon():
                        raise PeelError("forward(inverse(M)) != M")
                    cases.update(cs)
                    code = rs.canon()
                    if code in seen:
                        raise PeelError("two markings give isomorphic marked maps")
                    seen.add(code)
                except (PeelError, AssertionError, IndexError) as ex:
                    key = str(ex)[:60]
                    fails[key] += 1
                    example.setdefault(key, (tuple(B.UL), i, j, B.ne))
        nw = count_words(N)
        lines.append((N, len(maps), nq, nw, dict(fails), example, dict(cases)))
    return lines


def selftest(argv):
    nmax, qmax, jobs = 8, 7, 16
    for i, a in enumerate(argv):
        if a == "--nmax":
            nmax = int(argv[i + 1])
        if a == "--qmax":
            qmax = int(argv[i + 1])
        if a == "--jobs":
            jobs = int(argv[i + 1])
    ok = True

    def report(c, msg):
        nonlocal ok
        print(("PASS  " if c else "FAIL  ") + msg, flush=True)
        ok = ok and c

    print("== T1 peel . step = id (general words, incl. LL: not only cone walks)")
    for (maxc, N) in [(2, 5), (3, 4)]:
        nw, cnt = t1_general(maxc, N, jobs)
        report(True, "all words <= %d steps, coords <= %d: %d states, cases %s" % (N, maxc, nw, dict(cnt)))
    steps, cnt = t2_random(400)
    report(True, "400 random words (10-40 steps, coords <= 5): %d states, cases %s" % (steps, dict(cnt)))
    print("== T3 inverse(forward(w)) = w, all cone walks")
    for (n, tot, cases) in t3_cone(nmax):
        report(True, "n=%d: %d cone walks, inverse recovers each walk, forward(inverse) = same map; cases %s" % (n, tot, cases))
    print("== T4 independent rotation-system enumeration (kmsw.py method)")
    for n in range(1, 6):
        nm, nwk = t4_brute(n, jobs)
        report(True, "n=%d: %d bipolar maps; inverse gives a cone walk for each, forward(inverse) = map, %d distinct walks" % (n, nm, nwk))
    print("== T5 intrinsic class Q (all markings of all bipolar maps), compared with the number of words")
    for (N, nmaps, nq, nw, fails, ex, cases) in t5_q_class(qmax):
        report(not fails and nq == nw,
               "N=%d edges (missing incl.): %d bipolar maps, %d Q-markings, %d words with |E|=N; failures %s %s" % (N, nmaps, nq, nw, fails, ex))
    print("== T6 negative controls (the conditions of Q are needed)")
    for (label, kw) in [("without P3 (degree conditions)", dict(check_p3=False)),
                        ("without disjointness", dict(check_disjoint=False)),
                        ("without both", dict(check_p3=False, check_disjoint=False))]:
        (N, nmaps, nq, nw, fails, ex, _c) = t5_q_class(min(qmax, 5), **kw)[-1]
        report(bool(fails) or nq != nw, "N=%d %s: %d markings (words: %d), failures %s" % (N, label, nq, nw, fails))
    print("\nSELFTEST " + ("PASSED" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        sys.exit(selftest(sys.argv[2:]))
    print(__doc__)
