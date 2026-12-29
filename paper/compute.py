#!/usr/bin/env python3
"""Self-contained hermetic verification script for erdos-szekeres-33.

Recomputes the following in exact integer arithmetic. Some lines rest on
mathematics outside this script. The counts at n = 33 in item 2 evaluate
formulas, with 71 geo4 clauses assumed for each quadruple. The Strong Valtr
search uses Baek's bound as an input. The Euclidean reading of the n = 8
catalog uses the theorem of Goodman and Pollack on stretchability.
  1. Prong 1: Exact 33-point convex-layer signature census (22,765 valid
     compositions across 6 <= r <= 11; 10,121 with all layers >= 3; 6,792 and
     15,026 containing an inner 6-gon; 20,342,705 Dumitru sub-cubes; 3,748,896
     eliminated at w_i = 5), exhaustive 2^6 = 64 completion audit at w_i = 5
     plus Z^2 ++-+ realization, Strong Valtr cluster bounds 18, 28 and 23
     (the case with bound 0 is not tested here),
     and 6 distinct 32-point 7-gon-free Z^2 layer realizations. The visibility
     check covers every pair of layers whose inner layer has m >= 3 points and
     every cyclic window of 1 to m - 2 edges of that whole layer. It does not
     cover the other convex polygons inside the outer layer.
  2. Prong 2: Reduced-AX5 = Full-AX5, compared as clause sets at n = 5 (40
     clauses) and n = 6 (240). By formula, 9,493,440 clauses at n = 33 and Dumitru base CNF sizes, exhaustive n = 5
     (2^10 = 1,024) and n = 6 (2^20 = 1,048,576) bitmask hierarchy audits,
     Tier-0 4-gon-free census for n = 3..9 (ES_T(4) = 9), explicit n = 9 and
     n = 10 geo4-valid 5-gon-free certificates (ES_{geo4}(5) >= 11), complete
     n = 8 extremal 5-gon-free rank-3 signotope and Euclidean planar order-type
     catalog (19,870 signotopes, 77 order types: 16 of (4,4) and 61 of (3,4,1),
     checked against OEIS A063666 at n = 4..6), and 4 distinct 16-point
     6-gon-free Z^2 layer witnesses.
  3. Prong 3: Explicit integer-coordinate general-position witnesses certifying
     pure cup-cap walls W(6,5) (33, 34, 35 pts) and W(7,6) (126 pts),
     Erdos-Tuza-Valtr avoiders E(7,5,6) (25 pts) and E(7,6,7) (31 pts), and
     Erdos-Szekeres avoiders P_16 (16 pts) and P_32 (32 pts), plus closed-form
     historical upper-bound evaluations at k = 6, 7.

Emits all numerical claims via ouropen_emit.Emitter and prints ALL CHECKS PASSED.
"""

# Standard Library
from decimal import Decimal, ROUND_HALF_UP, getcontext
import functools
import itertools
import math
import pathlib
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

# First Party
from ouropen_emit import Emitter

Point = Tuple[int, int]
TripleMap = Dict[Tuple[int, int, int], int]

CONVEX_CYC = frozenset((
    (1, 1, 1, 1),
    (-1, -1, -1, -1),
    (1, 1, -1, -1),
    (-1, -1, 1, 1),
    (-1, 1, 1, -1),
    (1, -1, -1, 1),
))
FORBIDDEN_CYC = frozenset(((1, -1, 1, -1), (-1, 1, -1, 1)))

GEO4_NO5GON_N9_BITS = (
    '+++++++++++++++++++++++++++++++++++++++++++'
    '---------------+++++-----++---+--++++--+-'
)
GEO4_NO5GON_N10_BITS = (
    '++++++++++++++++++++++++++++++++++++++++++++++++++++++'
    '---------------------+++++++--------++-----+-+--++++-++----+-+-+++'
)


def orient2d(p: Point, q: Point, r: Point) -> int:
    """Exact signed doubled area det(q - p, r - p) in Z."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def is_general_position(pts: Sequence[Point]) -> bool:
    """Return True iff all points are distinct and no three are collinear."""
    n = len(pts)
    if len(set(pts)) != n:
        return False
    for i, j, k in itertools.combinations(range(n), 3):
        if orient2d(pts[i], pts[j], pts[k]) == 0:
            return False
    return True


def convex_hull_ccw(pts: Sequence[Point]) -> List[Point]:
    """Return extreme vertices of conv(pts) in CCW order."""
    unique = sorted(set(pts))
    if len(unique) <= 2:
        return list(unique)
    lower: List[Point] = []
    for p in unique:
        while len(lower) >= 2 and orient2d(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: List[Point] = []
    for p in reversed(unique):
        while len(upper) >= 2 and orient2d(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def convex_layers(pts: Sequence[Point]) -> List[List[Point]]:
    """Peel nested convex layers L_1, ..., L_r of pts."""
    rem = list(pts)
    layers: List[List[Point]] = []
    while rem:
        hull = convex_hull_ccw(rem)
        hull_set = set(hull)
        layers.append(hull)
        rem = [p for p in rem if p not in hull_set]
    return layers


def max_convex_gon_dp(pts: Sequence[Point]) -> int:
    """Exact integer quartic radial-order extension DP for max convex subset.

    For each lowest anchor, sort the later points radially and extend every
    pair state (initialized to 3) by every later radial index: C(n, 4)
    extension tests in all.  This is not the cubic Chvatal-Klincsek slope
    sweep.
    """
    n = len(pts)
    if n <= 3:
        return n
    ordered = sorted(pts, key=lambda p: (p[1], p[0]))
    best_len = 3
    for s_idx in range(n - 2):
        anchor = ordered[s_idx]
        above = ordered[s_idx + 1:]

        def cmp_ccw(a: Point, b: Point) -> int:
            det = orient2d(anchor, a, b)
            return -1 if det > 0 else (1 if det < 0 else 0)

        radial = sorted(above, key=functools.cmp_to_key(cmp_ccw))
        m = len(radial)
        dp = [[3 if i < j else 0 for j in range(m)] for i in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                cur = dp[i][j]
                if cur == 0:
                    continue
                for k_idx in range(j + 1, m):
                    if orient2d(radial[i], radial[j], radial[k_idx]) > 0:
                        cand = cur + 1
                        if cand > dp[j][k_idx]:
                            dp[j][k_idx] = cand
                            if cand > best_len:
                                best_len = cand
    return best_len


def max_cup_cap_gon_xmonotone(pts: Sequence[Point]) -> Tuple[int, int, int]:
    """Verify x-distinct general position and return (max_cup, max_cap, max_gon)."""
    xs = sorted(pts, key=lambda p: p[0])
    n = len(xs)
    if len(set(xs)) != n or len({p[0] for p in xs}) != n:
        raise AssertionError('Points must be distinct and x-distinct')
    px = [p[0] for p in xs]
    py = [p[1] for p in xs]
    for i in range(n):
        xi, yi = px[i], py[i]
        for j in range(i + 1, n):
            dx_ij = px[j] - xi
            dy_ij = py[j] - yi
            for k in range(j + 1, n):
                if dx_ij * (py[k] - yi) == dy_ij * (px[k] - xi):
                    raise AssertionError('Collinear triple detected')
    edges = [
        (i, j, px[j] - px[i], py[j] - py[i])
        for i in range(n)
        for j in range(i + 1, n)
    ]

    def cmp_slope(
        e1: Tuple[int, int, int, int],
        e2: Tuple[int, int, int, int],
    ) -> int:
        diff = e1[3] * e2[2] - e2[3] * e1[2]
        return -1 if diff < 0 else (1 if diff > 0 else 0)

    edges_asc = sorted(edges, key=functools.cmp_to_key(cmp_slope))
    cup = [[0] * n for _ in range(n)]
    cap = [[0] * n for _ in range(n)]
    for i, j, _, _ in edges_asc:
        if 2 > cup[i][j]:
            cup[i][j] = 2
        for s in range(i):
            c_si = cup[s][i]
            if c_si and c_si + 1 > cup[s][j]:
                cup[s][j] = c_si + 1
    for i, j, _, _ in reversed(edges_asc):
        if 2 > cap[i][j]:
            cap[i][j] = 2
        for s in range(i):
            c_si = cap[s][i]
            if c_si and c_si + 1 > cap[s][j]:
                cap[s][j] = c_si + 1
    best_cup = 2
    best_cap = 2
    best_gon = min(n, 3)
    for s in range(n):
        for t in range(s + 1, n):
            cu = cup[s][t]
            ca = cap[s][t]
            if cu > best_cup:
                best_cup = cu
            if ca > best_cap:
                best_cap = ca
            if cu + ca - 2 > best_gon:
                best_gon = cu + ca - 2
    return best_cup, best_cap, best_gon


@functools.lru_cache(maxsize=None)
def build_cup_cap_witness(a: int, b: int) -> Tuple[Point, ...]:
    """Construct C(a+b-4, a-2) points in Z^2 avoiding a-cups and b-caps."""
    if a == 2 or b == 2:
        return ((0, 0),)
    left = build_cup_cap_witness(a - 1, b)
    right = build_cup_cap_witness(a, b - 1)
    max_lx = max(p[0] for p in left)
    max_rx = max(p[0] for p in right)
    max_ly = max(p[1] for p in left)
    max_ry = max(p[1] for p in right)
    slope_bound = max(max_ly, max_ry) + 1
    dx = max_lx + 1
    dy = slope_bound * (max_lx + max_rx + 2) + max_ly + 1
    shifted_right = tuple((p[0] + dx, p[1] + dy) for p in right)
    combined = left + shifted_right
    min_x = min(p[0] for p in combined)
    min_y = min(p[1] for p in combined)
    return tuple((p[0] - min_x, p[1] - min_y) for p in combined)


def build_etv_witness(k: int, a: int, b: int) -> List[Point]:
    """Construct sum_{i=k-b}^{a-2} C(k-2, i) points avoiding k-gon, a-cap, b-cup."""
    blocks = [build_cup_cap_witness(k - i, i + 2) for i in range(k - b, a - 1)]
    w_bound = max(max(p[0] for p in blk) for blk in blocks)
    h_bound = max(max(p[1] for p in blk) for blk in blocks)
    step_x = 2 * w_bound + 2
    scale_k = (h_bound + 2) * (3 * w_bound + 4)
    out: List[Point] = []
    for j, blk in enumerate(blocks):
        x_off = j * step_x
        y_off = -scale_k * ((4 ** j) - 1)
        for px, py in blk:
            out.append((px + x_off, py + y_off))
    min_y = min(p[1] for p in out)
    return [(px, py - min_y) for px, py in out]


def build_erdos_szekeres_witness(k: int) -> List[Point]:
    """Construct 2^(k-2) points in Z^2 in general position avoiding k-gons."""
    return build_etv_witness(k, k, k)


def triple_lit(a: int, b: int, c: int, sigma: TripleMap) -> int:
    """Antisymmetric orientation chi(a, b, c) in {+1, -1}."""
    s0, s1, s2 = sorted((a, b, c))
    val = sigma[(s0, s1, s2)]
    if (a, b, c) in ((s0, s1, s2), (s1, s2, s0), (s2, s0, s1)):
        return val
    return -val


def cyc4_pattern(
    a: int, b: int, c: int, d: int, sigma: TripleMap
) -> Tuple[int, int, int, int]:
    """Cyclic 4-tuple (chi(abc), chi(bcd), chi(cda), chi(dab))."""
    return (
        triple_lit(a, b, c, sigma),
        triple_lit(b, c, d, sigma),
        triple_lit(c, d, a, sigma),
        triple_lit(d, a, b, sigma),
    )


def decode_chirotope_bits(n: int, bit_str: str) -> TripleMap:
    """Decode +/- string of length C(n, 3) into a TripleMap."""
    triples = list(itertools.combinations(range(n), 3))
    assert len(bit_str) == len(triples)
    return {t: (1 if ch == '+' else -1) for t, ch in zip(triples, bit_str)}


def enumerate_33pt_layer_universe() -> Dict[str, object]:
    """Compute exact 33-point convex-layer signature and sub-cube counts."""
    by_r: Dict[int, Dict[str, int]] = {}
    tot_valid = 0
    tot_inner6 = 0
    tot_h33_inner6 = 0
    tot_all_ge3 = 0
    tot_subcubes = 0
    tot_w5_killed = 0
    for r in range(6, 12):
        cnt = inner6 = h33_inner6 = all_ge3 = subcubes = w5_killed = 0
        for prefix in itertools.product((3, 4, 5, 6), repeat=r - 1):
            rem = 33 - sum(prefix)
            if 1 <= rem <= 6:
                seq = prefix + (rem,)
                cnt += 1
                has_in6 = any(h == 6 for h in seq[1:])
                if has_in6:
                    inner6 += 1
                if rem >= 3:
                    all_ge3 += 1
                    if has_in6:
                        h33_inner6 += 1
                    sc_all = 1
                    sc_surv = 1
                    for h in seq[1:]:
                        sc_all *= h - 1
                        sc_surv *= 4 if h == 6 else (h - 1)
                    subcubes += sc_all
                    w5_killed += sc_all - sc_surv
        by_r[r] = {
            'valid': cnt,
            'inner6': inner6,
            'h33': all_ge3,
            'h33_inner6': h33_inner6,
            'subcubes': subcubes,
            'w5_killed': w5_killed,
        }
        tot_valid += cnt
        tot_inner6 += inner6
        tot_h33_inner6 += h33_inner6
        tot_all_ge3 += all_ge3
        tot_subcubes += subcubes
        tot_w5_killed += w5_killed
    return {
        'by_r': by_r,
        'tot_valid': tot_valid,
        'tot_all_ge3': tot_all_ge3,
        'tot_inner6': tot_inner6,
        'tot_h33_inner6': tot_h33_inner6,
        'tot_partial_inner6': tot_inner6 - tot_h33_inner6,
        'tot_subcubes': tot_subcubes,
        'tot_w5_killed': tot_w5_killed,
        'tot_surviving': tot_subcubes - tot_w5_killed,
    }


def verify_corollary_w5_64() -> Dict[str, int]:
    """Exhaustive 2^6 = 64 audit of Dumitru's w_i = 5 6-gon wedge."""
    base: TripleMap = {}
    for v1, v2, v3 in itertools.combinations(range(1, 7), 3):
        base[(v1, v2, v3)] = 1
    for x in range(2, 7):
        base[(0, 1, x)] = 1
    for x in range(2, 6):
        base[(0, x, 6)] = 1
    free_triples = [(0, x, y) for x, y in itertools.combinations(range(2, 6), 2)]
    assert len(base) == 29 and len(free_triples) == 6
    geo4_valid = geo4_7free = cc_valid = cc_7free = 0
    for bits in itertools.product((1, -1), repeat=6):
        sig = dict(base)
        for triple, val in zip(free_triples, bits):
            sig[triple] = val
        ok_geo4 = True
        all_conv = True
        for a, b, c, d in itertools.combinations(range(7), 4):
            pat = cyc4_pattern(a, b, c, d, sig)
            if pat in FORBIDDEN_CYC:
                ok_geo4 = False
                break
            if pat not in CONVEX_CYC:
                all_conv = False
        if not ok_geo4:
            continue
        geo4_valid += 1
        if not all_conv:
            geo4_7free += 1
        ok_ax5 = True
        for p1, p2, p3, p4, p5 in itertools.permutations(range(7), 5):
            if p4 <= p3 or p5 <= p3:
                continue
            if (
                triple_lit(p1, p2, p3, sig) == 1
                and triple_lit(p1, p2, p4, sig) == 1
                and triple_lit(p1, p2, p5, sig) == 1
                and triple_lit(p1, p3, p4, sig) == 1
                and triple_lit(p1, p4, p5, sig) == 1
                and triple_lit(p1, p3, p5, sig) != 1
            ):
                ok_ax5 = False
                break
        if ok_ax5:
            cc_valid += 1
            if not all_conv:
                cc_7free += 1
    # Verify Z^2 realization of ++-+ cyclic 4-tuple:
    a, s, t, tp = (0, 0), (10, 0), (5, 5), (2, 1)
    assert orient2d(a, s, t) > 0
    assert orient2d(s, t, tp) > 0
    assert orient2d(t, tp, a) < 0
    assert orient2d(tp, a, s) > 0
    return {
        'fixed': len(base),
        'free': len(free_triples),
        'total': 64,
        'geo4_valid': geo4_valid,
        'geo4_7free': geo4_7free,
        'cc_valid': cc_valid,
        'cc_7free': cc_7free,
    }


def verify_visibility_and_chords(pts: Sequence[Point], forbid_k: int) -> Tuple[int, int]:
    """Verify supporting-chord and far-chain visibility bounds on pts."""
    layers = convex_layers(pts)
    r = len(layers)
    chords = 0
    windows = 0
    for i in range(r - 1):
        outer = layers[i]
        inside = [p for deeper in layers[i + 1:] for p in deeper]
        for u, v in itertools.combinations(inside, 2):
            pos = sum(1 for x in outer if orient2d(u, v, x) > 0)
            neg = sum(1 for x in outer if orient2d(u, v, x) < 0)
            assert pos + neg == len(outer)
            assert 1 <= pos <= forbid_k - 3 and 1 <= neg <= forbid_k - 3
            chords += 1
        for j in range(i + 1, r):
            inner = layers[j]
            m = len(inner)
            if m < 3:
                continue
            vis_arcs = [
                {t for t in range(m) if orient2d(inner[t], inner[(t + 1) % m], x) < 0}
                for x in outer
            ]
            for w in range(1, m - 1):
                cap = forbid_k + w - m - 2
                for start in range(m):
                    win = {(start + d) % m for d in range(w)}
                    hits = sum(1 for vis in vis_arcs if vis.issubset(win))
                    assert hits <= cap
                    windows += 1
    return chords, windows


def audit_ax5_n5_n6() -> Tuple[Dict[str, int], Dict[str, int]]:
    """Exhaustive n=5 (2^10) and n=6 (2^20) bitmask hierarchy audits."""
    def run_for_n(n: int) -> Dict[str, int]:
        triples = list(itertools.combinations(range(n), 3))
        t_idx = {t: idx for idx, t in enumerate(triples)}
        num_vars = len(triples)
        total_assign = 1 << num_vars
        all_ones = (1 << total_assign) - 1
        var_pos: List[int] = []
        for v in range(num_vars):
            half = 1 << v
            period = 1 << (v + 1)
            mask = ((1 << half) - 1) << half
            shift = period
            while shift < total_assign:
                mask |= mask << shift
                shift <<= 1
            var_pos.append(mask)
        var_neg = [all_ones ^ m for m in var_pos]

        def vlit(a: int, b: int, c: int) -> int:
            s0, s1, s2 = sorted((a, b, c))
            v = t_idx[(s0, s1, s2)] + 1
            return v if (a, b, c) in ((s0, s1, s2), (s1, s2, s0), (s2, s0, s1)) else -v

        def lmask(lv: int) -> int:
            return var_pos[lv - 1] if lv > 0 else var_neg[-lv - 1]

        full_c: Set[Tuple[int, ...]] = set()
        red_c: Set[Tuple[int, ...]] = set()
        for p1, p2, p3, p4, p5 in itertools.permutations(range(n), 5):
            cl = tuple(sorted((
                -vlit(p1, p2, p3), -vlit(p1, p2, p4), -vlit(p1, p2, p5),
                -vlit(p1, p3, p4), -vlit(p1, p4, p5), vlit(p1, p3, p5),
            )))
            full_c.add(cl)
            if p4 > p3 and p5 > p3:
                red_c.add(cl)
        assert full_c == red_c

        geo4_m = all_ones
        for a, b, c, d in itertools.combinations(range(n), 4):
            l1, l2, l3, l4 = vlit(a, b, c), vlit(b, c, d), vlit(c, d, a), vlit(d, a, b)
            geo4_m &= lmask(-l1) | lmask(l2) | lmask(-l3) | lmask(l4)
            geo4_m &= lmask(l1) | lmask(-l2) | lmask(l3) | lmask(-l4)

        red_m = all_ones
        for cl in red_c:
            cm = 0
            for lv in cl:
                cm |= lmask(lv)
            red_m &= cm

        # Rank-3 signotope mask: <= 1 sign change on (abc, abd, acd, bcd)
        signo_m = all_ones
        for a, b, c, d in itertools.combinations(range(n), 4):
            s0, s1, s2, s3 = vlit(a, b, c), vlit(a, b, d), vlit(a, c, d), vlit(b, c, d)
            # Forbid 2 or 3 changes among the 16 patterns:
            allowed = 0
            for b0, b1, b2, b3 in itertools.product((1, -1), repeat=4):
                changes = (b0 != b1) + (b1 != b2) + (b2 != b3)
                if changes <= 1:
                    allowed |= (
                        lmask(s0 if b0 == 1 else -s0)
                        & lmask(s1 if b1 == 1 else -s1)
                        & lmask(s2 if b2 == 1 else -s2)
                        & lmask(s3 if b3 == 1 else -s3)
                    )
            signo_m &= allowed

        out = {
            'total': total_assign,
            'clauses': len(red_c),
            'geo4': geo4_m.bit_count(),
            'ax5': red_m.bit_count(),
            'cc': (geo4_m & red_m).bit_count(),
            'ax5_non_cc': red_m.bit_count() - (geo4_m & red_m).bit_count(),
            'signotopes': signo_m.bit_count(),
        }
        if n == 5:
            no4_m = all_ones
            for a, b, c, d in itertools.combinations(range(5), 4):
                l1, l2, l3, l4 = vlit(a, b, c), vlit(b, c, d), vlit(c, d, a), vlit(d, a, b)
                conv_q = 0
                for p in CONVEX_CYC:
                    conv_q |= (
                        lmask(l1 if p[0] == 1 else -l1)
                        & lmask(l2 if p[1] == 1 else -l2)
                        & lmask(l3 if p[2] == 1 else -l3)
                        & lmask(l4 if p[3] == 1 else -l4)
                    )
                no4_m &= all_ones ^ conv_q
            out['tier0_4free'] = no4_m.bit_count()
            out['geo4_4free'] = (geo4_m & no4_m).bit_count()
            out['ax5_4free'] = (red_m & no4_m).bit_count()
        return out

    return run_for_n(5), run_for_n(6)


def count_tier0_4gon_free() -> Dict[int, int]:
    """Exact 4-gon-free alternating triple system counts for n = 3..9."""
    cur: List[TripleMap] = [{(0, 1, 2): 1}]
    counts: Dict[int, int] = {3: 2}
    for n in range(4, 10):
        m = n - 1
        pairs = list(itertools.combinations(range(m), 2))
        pair_idx = {p: idx for idx, p in enumerate(pairs)}
        by_max: List[List[Tuple[Tuple[int, int, int], int, int, int]]] = [
            [] for _ in range(len(pairs))
        ]
        for a, b, c in itertools.combinations(range(m), 3):
            ibc, iac, iab = pair_idx[(b, c)], pair_idx[(a, c)], pair_idx[(a, b)]
            by_max[max(ibc, iac, iab)].append(((a, b, c), ibc, iac, iab))
        nxt_list: List[TripleMap] = []
        for sig in cur:
            vals = [0] * len(pairs)
            by_max_s = [
                [(sig[sabc], ibc, iac, iab) for sabc, ibc, iac, iab in bucket]
                for bucket in by_max
            ]

            def bt(idx: int) -> None:
                if idx == len(pairs):
                    nxt = dict(sig)
                    for p, v in zip(pairs, vals):
                        nxt[(p[0], p[1], m)] = v
                    nxt_list.append(nxt)
                    return
                row = by_max_s[idx]
                for v in (1, -1):
                    vals[idx] = v
                    ok = True
                    for s0, ibc, iac, iab in row:
                        v1, v2, v3 = vals[ibc], vals[iac], vals[iab]
                        if s0 * v1 * v2 * v3 == 1 and not (
                            s0 == v2 and v1 == v3 and s0 != v1
                        ):
                            ok = False
                            break
                    if ok:
                        bt(idx + 1)

            bt(0)
        cur = nxt_list
        counts[n] = 2 * len(cur)
    return counts


def verify_geo4_5free(n: int, bit_str: str) -> int:
    """Verify geo4-validity and 5-gon-freeness, returning convex 4-subset count."""
    sig = decode_chirotope_bits(n, bit_str)
    conv4 = 0
    for a, b, c, d in itertools.combinations(range(n), 4):
        pat = cyc4_pattern(a, b, c, d, sig)
        assert pat not in FORBIDDEN_CYC
        if pat in CONVEX_CYC:
            conv4 += 1
    for sub in itertools.combinations(range(n), 5):
        assert not all(
            cyc4_pattern(*q, sig) in CONVEX_CYC
            for q in itertools.combinations(sub, 4)
        )
    return conv4


def is_convex_signotope_4tuple(s1: int, s2: int, s3: int, s4: int) -> bool:
    """Return True iff index-sorted 4-tuple is a convex 4-gon."""
    return (s1, s2, s3, s4) in (
        (1, 1, 1, 1),
        (-1, -1, -1, -1),
        (1, 1, -1, -1),
        (-1, -1, 1, 1),
    )


def extend_rank3_signotopes(
    sig: TripleMap, m: int, forbid_kgon: Optional[int]
) -> List[TripleMap]:
    """Extend a rank-3 signotope on [m] to [m+1] via bitmask implication DFS."""
    pairs = list(itertools.combinations(range(m), 2))
    num_pairs = len(pairs)
    pair_idx = {pair: idx for idx, pair in enumerate(pairs)}

    must_plus = [1 << idx for idx in range(num_pairs)]
    for a, b, c in itertools.combinations(range(m), 3):
        u, v, w = pair_idx[(a, b)], pair_idx[(a, c)], pair_idx[(b, c)]
        if sig[(a, b, c)] == 1:
            must_plus[v] |= 1 << u
            must_plus[w] |= 1 << v
        else:
            must_plus[u] |= 1 << v
            must_plus[v] |= 1 << w

    for mid in range(num_pairs):
        bit_mid = 1 << mid
        for node in range(num_pairs):
            if must_plus[node] & bit_mid:
                must_plus[node] |= must_plus[mid]

    must_minus = [1 << idx for idx in range(num_pairs)]
    for node in range(num_pairs):
        for dep in range(num_pairs):
            if (must_plus[node] >> dep) & 1:
                must_minus[dep] |= 1 << node

    all_bits = (1 << num_pairs) - 1
    valid_masks: List[int] = []

    def dfs(start: int, plus_m: int, minus_m: int) -> None:
        undecided = all_bits ^ (plus_m | minus_m)
        if undecided == 0:
            valid_masks.append(plus_m)
            return
        idx = start
        while not ((undecided >> idx) & 1):
            idx += 1
        nxt_minus = minus_m | must_minus[idx]
        if (nxt_minus & plus_m) == 0:
            dfs(idx + 1, plus_m, nxt_minus)
        nxt_plus = plus_m | must_plus[idx]
        if (nxt_plus & minus_m) == 0:
            dfs(idx + 1, nxt_plus, minus_m)

    dfs(0, 0, 0)

    prior_quads: List[Tuple[int, int, int, int]] = []
    if forbid_kgon == 5 and m >= 4:
        for a, b, c, d in itertools.combinations(range(m), 4):
            if is_convex_signotope_4tuple(
                sig[(a, b, c)], sig[(a, b, d)], sig[(a, c, d)], sig[(b, c, d)]
            ):
                prior_quads.append((a, b, c, d))

    out: List[TripleMap] = []
    for mask in valid_masks:
        if forbid_kgon == 5:
            hit_5gon = False
            for a, b, c, d in prior_quads:
                ok4 = True
                for x, y, z in ((a, b, c), (a, b, d), (a, c, d), (b, c, d)):
                    s2 = 1 if ((mask >> pair_idx[(x, y)]) & 1) else -1
                    s3 = 1 if ((mask >> pair_idx[(x, z)]) & 1) else -1
                    s4 = 1 if ((mask >> pair_idx[(y, z)]) & 1) else -1
                    if not is_convex_signotope_4tuple(sig[(x, y, z)], s2, s3, s4):
                        ok4 = False
                        break
                if ok4:
                    hit_5gon = True
                    break
            if hit_5gon:
                continue
        nxt = dict(sig)
        for idx, (i, j) in enumerate(pairs):
            nxt[(i, j, m)] = 1 if ((mask >> idx) & 1) else -1
        out.append(nxt)
    return out


@functools.lru_cache(maxsize=None)
def _canon_tables(n: int):
    triples = list(itertools.combinations(range(n), 3))
    t_map = {t: idx for idx, t in enumerate(triples)}
    table = [[[(0, 0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if b == a:
                continue
            for c in range(n):
                if c in (a, b):
                    continue
                s0, s1, s2 = sorted((a, b, c))
                idx = t_map[(s0, s1, s2)]
                sgn = 1 if (a, b, c) in ((s0, s1, s2), (s1, s2, s0), (s2, s0, s1)) else -1
                table[a][b][c] = (idx, sgn)
    quad_specs = []
    for q in itertools.combinations(range(n), 4):
        checks = []
        for pos in range(4):
            x = q[pos]
            u, v, w = [q[z] for z in range(4) if z != pos]
            i1, s1 = table[u][v][x]
            i2, s2 = table[v][w][x]
            i3, s3 = table[w][u][x]
            checks.append((x, i1, s1, i2, s2, i3, s3))
        quad_specs.append((q[0], q[1], q[2], q[3], tuple(checks)))
    adj_rows = []
    for v in range(n):
        v_list = []
        for u in range(n):
            if u == v:
                continue
            v_list.append(tuple(table[v][u][w] for w in range(n) if w not in (v, u)))
        adj_rows.append(v_list)
    return triples, table, quad_specs, adj_rows


def canonical_order_type(sig: TripleMap, n: int) -> Tuple[int, ...]:
    """Canonical unlabeled Euclidean planar order-type vector under S_n x {+-1}."""
    triples, table, quad_specs, adj_rows = _canon_tables(n)
    vals = [sig[t] for t in triples]
    int_cnt = [0] * n
    conv_cnt = [0] * n
    for a, b, c, d, checks in quad_specs:
        ip = -1
        for x, i1, s1, i2, s2, i3, s3 in checks:
            v1 = s1 * vals[i1]
            if v1 == s2 * vals[i2] and v1 == s3 * vals[i3]:
                ip = x
                break
        if ip == -1:
            conv_cnt[a] += 1
            conv_cnt[b] += 1
            conv_cnt[c] += 1
            conv_cnt[d] += 1
        else:
            int_cnt[ip] += 1

    def canon_oriented(sign_mul: int) -> int:
        v_keys = []
        for v in range(n):
            degs = []
            for row_vu in adj_rows[v]:
                cnt_pos = 0
                for idx, sgn in row_vu:
                    if sign_mul * sgn * vals[idx] == 1:
                        cnt_pos += 1
                degs.append(cnt_pos)
            degs.sort()
            v_keys.append((int_cnt[v], conv_cnt[v], tuple(degs)))
        groups: Dict[object, List[int]] = {}
        for v, key in enumerate(v_keys):
            groups.setdefault(key, []).append(v)
        perms_by_grp = [list(itertools.permutations(groups[k])) for k in sorted(groups)]
        best: Optional[int] = None
        for choice in itertools.product(*perms_by_grp):
            perm = [v for grp in choice for v in grp]
            packed = 0
            for i, j, k in triples:
                idx, sgn = table[perm[i]][perm[j]][perm[k]]
                packed = (packed << 1) | (1 if sign_mul * sgn * vals[idx] == 1 else 0)
            if best is None or packed < best:
                best = packed
        assert best is not None
        return best

    win = min(canon_oriented(1), canon_oriented(-1))
    nt = len(triples)
    return tuple(1 if ((win >> (nt - 1 - idx)) & 1) else -1 for idx in range(nt))


def chirotope_convex_layers(sig: TripleMap, n: int) -> Tuple[int, ...]:
    """Peel convex-layer sizes directly from a CC-system chirotope."""
    rem = list(range(n))
    sizes: List[int] = []
    while rem:
        if len(rem) <= 2:
            sizes.append(len(rem))
            break
        hull = []
        for v in rem:
            for u in rem:
                if u == v:
                    continue
                if len({triple_lit(v, u, w, sig) for w in rem if w not in (u, v)}) == 1:
                    hull.append(v)
                    break
        sizes.append(len(hull))
        rem = [x for x in rem if x not in hull]
    return tuple(sizes)


def classify_8pt_catalog() -> Dict[str, object]:
    """Verify OEIS A063666(4..6) and classify all 8-pt 5-gon-free signotopes."""
    cur_all: List[TripleMap] = [{(0, 1, 2): 1}]
    a063666: Dict[int, int] = {}
    for n in range(4, 7):
        nxt_all: List[TripleMap] = []
        for s in cur_all:
            nxt_all.extend(extend_rank3_signotopes(s, n - 1, None))
        cur_all = nxt_all
        a063666[n] = len({canonical_order_type(s, n) for s in cur_all})

    cur5: List[TripleMap] = [{(0, 1, 2): 1}]
    for n in range(4, 9):
        nxt5: List[TripleMap] = []
        for s in cur5:
            nxt5.extend(extend_rank3_signotopes(s, n - 1, 5))
        cur5 = nxt5

    by_canon: Dict[Tuple[int, ...], int] = {}
    for s in cur5:
        cv = canonical_order_type(s, 8)
        by_canon[cv] = by_canon.get(cv, 0) + 2

    triples8 = list(itertools.combinations(range(8), 3))
    ot_layers: Dict[Tuple[int, ...], int] = {}
    sig_layers: Dict[Tuple[int, ...], int] = {}
    for cv, mult in by_canon.items():
        lsig = chirotope_convex_layers(dict(zip(triples8, cv)), 8)
        ot_layers[lsig] = ot_layers.get(lsig, 0) + 1
        sig_layers[lsig] = sig_layers.get(lsig, 0) + mult
    return {
        'a063666': a063666,
        'signotopes_total': 2 * len(cur5),
        'order_types_total': len(by_canon),
        'ot_layers': ot_layers,
        'sig_layers': sig_layers,
    }


def main() -> int:
    getcontext().prec = 28
    em = Emitter()

    # 1. Prong 1: 33-point convex-layer census & Dumitru sub-cubes
    u33 = enumerate_33pt_layer_universe()
    by_r = u33['by_r']
    assert isinstance(by_r, dict)
    assert u33['tot_valid'] == 22765
    assert u33['tot_all_ge3'] == 10121
    assert u33['tot_h33_inner6'] == 6792
    assert u33['tot_partial_inner6'] == 8234
    assert u33['tot_inner6'] == 15026
    assert u33['tot_subcubes'] == 20342705
    assert u33['tot_w5_killed'] == 3748896

    em.emit('sig_total', u33['tot_valid'])
    em.emit('sig_h33', u33['tot_all_ge3'])
    em.emit('sig_inner6_total', u33['tot_inner6'])
    em.emit('sig_inner6_h33', u33['tot_h33_inner6'])
    em.emit('sig_inner6_partial', u33['tot_partial_inner6'])
    em.emit('subcubes_total', u33['tot_subcubes'])
    em.emit('subcubes_w5_killed', u33['tot_w5_killed'])
    em.emit('subcubes_surviving', u33['tot_surviving'])
    w5_pct = (
        Decimal(u33['tot_w5_killed']) * Decimal(100) / Decimal(u33['tot_subcubes'])
    ).quantize(Decimal('0.01'), rounding=ROUND_HALF_UP)
    em.emit('subcubes_w5_pct', str(w5_pct), tex=f'{w5_pct}\\%')

    for r in range(6, 12):
        row = by_r[r]
        em.emit(f'r{r}_valid', row['valid'])
        em.emit(f'r{r}_h33', row['h33'])
        em.emit(f'r{r}_inner6', row['inner6'])
        em.emit(f'r{r}_h33_inner6', row['h33_inner6'])
        em.emit(f'r{r}_subcubes', row['subcubes'])
        em.emit(f'r{r}_w5_killed', row['w5_killed'])

    # Corollary 1.3: 2^6 = 64 completions at w_i = 5
    cor13 = verify_corollary_w5_64()
    assert (cor13['geo4_valid'], cor13['geo4_7free'], cor13['cc_valid'], cor13['cc_7free']) == (40, 39, 1, 0)
    em.emit('w5_fixed', cor13['fixed'])
    em.emit('w5_free', cor13['free'])
    em.emit('w5_total', cor13['total'])
    em.emit('w5_geo4_valid', cor13['geo4_valid'])
    em.emit('w5_geo4_7free', cor13['geo4_7free'])
    em.emit('w5_cc_valid', cor13['cc_valid'])
    em.emit('w5_cc_7free', cor13['cc_7free'])

    # Theorem 1.4: Strong Valtr clusters (derived by exhaustive outward-chain partition search)
    cap_cupcap = {1: 1, 2: math.comb(6, 5), 3: math.comb(7, 5)}
    cap_baek = {1: 1, 2: math.comb(6, 5), 3: math.comb(6, 2) + 1}
    valtr_m3_all2 = max(
        cap_cupcap[c1] + cap_cupcap[c2] + cap_cupcap[c3]
        for c1 in range(2, 5)
        for c2 in range(2, 5)
        for c3 in range(2, 5)
        if c1 + c2 + c3 <= 6
    )
    valtr_m3_sing_cc = max(
        cap_cupcap[1] + cap_cupcap[c2] + cap_cupcap[c3]
        for c2 in range(2, 5)
        for c3 in range(2, 5)
        if 1 + c2 + c3 <= 6
    )
    valtr_m3_sing_baek = max(
        cap_baek[1] + cap_baek[c2] + cap_baek[c3]
        for c2 in range(2, 5)
        for c3 in range(2, 5)
        if 1 + c2 + c3 <= 6
    )
    assert (valtr_m3_all2, valtr_m3_sing_cc, valtr_m3_sing_baek) == (18, 28, 23)
    em.emit('valtr_m3_all2', valtr_m3_all2)
    em.emit('valtr_m3_sing_cc', valtr_m3_sing_cc)
    em.emit('valtr_m3_sing_baek', valtr_m3_sing_baek)

    # Six 32-point Z^2 layer witnesses & visibility verification
    p32 = build_erdos_szekeres_witness(7)
    p31 = p32[1:]
    reps32 = [
        p32[0], (-8, 68825614), (36, 68825614),
        (-19, 56311868), (-19, 62568741), (80, 56311868),
    ]
    sigs32 = set()
    total_chords_32 = 0
    total_windows_32 = 0
    for rep in reps32:
        pts = p31 + [rep]
        assert is_general_position(pts) and max_convex_gon_dp(pts) == 6
        sig = tuple(len(L) for L in convex_layers(pts))
        sigs32.add(sig)
        ch, win = verify_visibility_and_chords(pts, 7)
        total_chords_32 += ch
        total_windows_32 += win
    assert sigs32 == {
        (6, 6, 6, 5, 6, 3),
        (5, 6, 6, 6, 6, 3),
        (4, 6, 6, 6, 6, 4),
        (5, 6, 6, 5, 6, 3, 1),
        (4, 6, 6, 5, 5, 4, 2),
        (3, 6, 6, 5, 6, 5, 1),
    }
    em.emit('witness32_count', len(sigs32))
    em.emit('witness32_chords_checked', total_chords_32)
    em.emit('witness32_windows_checked', total_windows_32)

    # Four 16-point Z^2 layer witnesses
    p16 = build_erdos_szekeres_witness(6)
    p15 = p16[1:]
    reps16 = [p16[0], (-5, 721662), (3, 984082), (31, 984082)]
    sigs16 = set()
    for rep in reps16:
        pts = p15 + [rep]
        assert is_general_position(pts) and max_convex_gon_dp(pts) == 5
        sigs16.add(tuple(len(L) for L in convex_layers(pts)))
    assert sigs16 == {
        (5, 5, 3, 3),
        (4, 5, 4, 3),
        (4, 5, 3, 3, 1),
        (3, 5, 4, 3, 1),
    }
    em.emit('witness16_count', len(sigs16))

    # 2. Prong 2: Reduced AX5 = Full AX5, n=5 & n=6 hierarchy, Tier-0 & geo4 separations
    ax5_n5, ax5_n6 = audit_ax5_n5_n6()
    assert ax5_n5 == {
        'total': 1024, 'clauses': 40, 'geo4': 544, 'ax5': 384, 'cc': 264,
        'ax5_non_cc': 120, 'signotopes': 62, 'tier0_4free': 80,
        'geo4_4free': 0, 'ax5_4free': 0,
    }
    assert ax5_n6 == {
        'total': 1048576, 'clauses': 240, 'geo4': 173128, 'ax5': 23808,
        'cc': 11904, 'ax5_non_cc': 11904, 'signotopes': 908,
    }
    em.emit('n5_total', ax5_n5['total'])
    em.emit('n5_clauses', ax5_n5['clauses'])
    em.emit('n5_geo4', ax5_n5['geo4'])
    em.emit('n5_ax5', ax5_n5['ax5'])
    em.emit('n5_cc', ax5_n5['cc'])
    em.emit('n5_ax5_non_cc', ax5_n5['ax5_non_cc'])
    em.emit('n5_signo', ax5_n5['signotopes'])
    em.emit('n5_tier0_4free', ax5_n5['tier0_4free'])
    em.emit('n5_geo4_4free', ax5_n5['geo4_4free'])
    em.emit('n5_ax5_4free', ax5_n5['ax5_4free'])

    em.emit('n6_total', ax5_n6['total'])
    em.emit('n6_clauses', ax5_n6['clauses'])
    em.emit('n6_geo4', ax5_n6['geo4'])
    em.emit('n6_ax5', ax5_n6['ax5'])
    em.emit('n6_cc', ax5_n6['cc'])
    em.emit('n6_signo', ax5_n6['signotopes'])

    # Dumitru n=33 base CNF counts
    n33_triples = math.comb(33, 3)
    n33_quads = math.comb(33, 4)
    n33_ax5_clauses = math.perm(33, 5) // 3
    n33_geo4_clauses = 71 * n33_quads
    n33_7gon_clauses = math.comb(33, 7)
    n33_base_clauses = n33_ax5_clauses + n33_geo4_clauses + n33_7gon_clauses
    assert (n33_triples, n33_ax5_clauses, n33_base_clauses) == (5456, 9493440, 16670808)
    em.emit('n33_triples', n33_triples)
    em.emit('n33_ax5_clauses', n33_ax5_clauses)
    em.emit('n33_geo4_clauses', n33_geo4_clauses)
    em.emit('n33_7gon_clauses', n33_7gon_clauses)
    em.emit('n33_base_clauses', n33_base_clauses)

    # Tier-0 ES_T(4) = 9
    t0 = count_tier0_4gon_free()
    assert t0 == {3: 2, 4: 10, 5: 80, 6: 240, 7: 480, 8: 480, 9: 0}
    em.emit('tier0_n4', t0[4])
    em.emit('tier0_n5', t0[5])
    em.emit('tier0_n6', t0[6])
    em.emit('tier0_n7', t0[7])
    em.emit('tier0_n8', t0[8])
    em.emit('tier0_n9', t0[9])

    # geo4-only 5-gon-free certificates at n=9, 10
    conv4_n9 = verify_geo4_5free(9, GEO4_NO5GON_N9_BITS)
    conv4_n10 = verify_geo4_5free(10, GEO4_NO5GON_N10_BITS)
    assert (conv4_n9, conv4_n10) == (50, 82)
    em.emit('geo4_n9_bits', len(GEO4_NO5GON_N9_BITS))
    em.emit('geo4_n10_bits', len(GEO4_NO5GON_N10_BITS))
    em.emit('geo4_n9_conv4', conv4_n9)
    em.emit('geo4_n10_conv4', conv4_n10)

    # Complete n = 8 extremal catalog (Proposition 16 external compute-scale)
    cat8 = classify_8pt_catalog()
    assert cat8['a063666'] == {4: 2, 5: 3, 6: 16}
    assert cat8['signotopes_total'] == 19870
    assert cat8['order_types_total'] == 77
    assert cat8['ot_layers'] == {(4, 4): 16, (3, 4, 1): 61}
    assert cat8['sig_layers'] == {(4, 4): 5502, (3, 4, 1): 14368}
    em.emit('a063666_n4', cat8['a063666'][4])
    em.emit('a063666_n5', cat8['a063666'][5])
    em.emit('a063666_n6', cat8['a063666'][6])
    em.emit('n8_5free_signo', cat8['signotopes_total'])
    em.emit('n8_5free_ot', cat8['order_types_total'])
    em.emit('n8_ot_44', cat8['ot_layers'][(4, 4)])
    em.emit('n8_ot_341', cat8['ot_layers'][(3, 4, 1)])
    em.emit('n8_sig_44', cat8['sig_layers'][(4, 4)])
    em.emit('n8_sig_341', cat8['sig_layers'][(3, 4, 1)])

    # 3. Prong 3: Cup-cap walls and ETV / ES lower bounds
    e_756 = build_etv_witness(7, 5, 6)
    cu, ca, go = max_cup_cap_gon_xmonotone(e_756)
    assert (len(e_756), cu, ca, go) == (25, 5, 4, 6)
    em.emit('etv_756_n', len(e_756))
    em.emit('etv_756_force', len(e_756) + 1)

    e_767 = build_etv_witness(7, 6, 7)
    cu, ca, go = max_cup_cap_gon_xmonotone(e_767)
    assert (len(e_767), cu, ca, go) == (31, 6, 5, 6)
    em.emit('etv_767_n', len(e_767))
    em.emit('etv_767_force', len(e_767) + 1)

    w_65 = list(build_cup_cap_witness(6, 5))
    assert len(w_65) == 35
    for sz in (33, 34, 35):
        cu, ca, go = max_cup_cap_gon_xmonotone(w_65[:sz])
        assert (cu, ca, go) == (5, 4, 7)
    em.emit('wall_w65_n', len(w_65))
    em.emit('wall_w65_force', len(w_65) + 1)

    w_76 = list(build_cup_cap_witness(7, 6))
    cu, ca, go = max_cup_cap_gon_xmonotone(w_76)
    assert (len(w_76), cu, ca, go) == (126, 6, 5, 9)
    em.emit('wall_w76_n', len(w_76))
    em.emit('wall_w76_onepole', len(w_76) + 1)
    # 128 counts both poles; the pure cup-cap threshold is len(w_76) + 1 = 127.
    em.emit('wall_w76_force', len(w_76) + 2)
    em.emit('wall_w76_maxgon', go)

    # Historical ES(7) published upper bounds from exact binomial formulas
    em.emit('es7_ub_1935', math.comb(10, 5) + 1)
    em.emit('es7_ub_1998_cg', math.comb(10, 5))
    em.emit('es7_ub_1998_kp', math.comb(10, 5) - 14 + 7)
    em.emit('es7_ub_1998_tv', math.comb(9, 5) + 2)
    em.emit('es7_ub_2005_tv', math.comb(9, 5) + 1)
    em.emit('es7_ub_2016_mv', math.comb(9, 5) - math.comb(6, 4) + 2)
    em.emit('es6_ub_1935', math.comb(8, 4) + 1)
    em.emit('es6_ub_2016_mv', math.comb(7, 4) - math.comb(4, 3) + 2)

    em.save()
    print('ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
