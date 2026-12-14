"""Standalone exact-integer verification suite for Turning Codes of Spanning Paths
(arXiv:2612.11185v1: Antic, Elashmawi, Glisic, Saghafian, Tkadlec & Wenk, Dec 2026).

Execution requirements:
  - Uses explicit `require(cond, msg)` raising `RuntimeError` on failure (zero Python
    assertion statements anywhere, so `python -B -O` enforces every check).
  - Uses 100% exact integer arithmetic (zero floating-point literals or float division).
  - Enforces a configurable wall-clock guard `VERIFY_MAX_MS` (default `8000` ms);
    `elapsed_ms` in `verification-output.json` records a single reference run on
    the author's machine (set `VERIFY_MAX_MS=30000` on slower hardware):
      python -B .../studio/tools/cap.py -- python -B .../repo/verify/verify_turning_codes.py
      python -B .../studio/tools/cap.py -- python -B -O .../repo/verify/verify_turning_codes.py

Finite domains verified by this script (complementing the all-n Lean 4.36.0 proofs):
  1. Negative controls (4 failing controls): collinear 4-point configuration rejected;
     overlapping-edge K_4 paths rejected; mismatched turning code on Walecki K_4 partition
     rejected; incomplete chord-set orbit [0..7] on Z/8Z rejected (plus non-convex 4-point
     configuration verified to admit 0/4 decomposable codes).
  2. Parabola CCW convexity & cyclic equivalence: integer parabola S_n = {(i, i^2)} verified
     in strictly convex CCW position via exact Vandermonde identity for 3 <= n <= 12; exact
     agreement between planar `orient2d > 0` and combinatorial `convex_turn` for all 1,980
     ordered triples on 3 <= n <= 10; cyclic shift invariance verified across 4,164 shifted
     paths for 3 <= n <= 6.
  3. Single-switch convex K_n decompositions: balanced L^(m-1)R^(m-1) verified for all even
     n = 4..20 (m = 2..10); piecewise-affine odd-m L^m R^(m-2) and L^(m-2) R^m verified for
     n = 6, 10, 14, 18, 22; complete single-switch K_8 suite (0 <= a <= 6) including the
     explicit 4-path bipartite C-I-C witness for LLRRRR.
  4. Exact classifications, template separation & obstructions: exhaustive K_4 (4/4),
     K_6 (10/16, exact iff switches != 2), and K_8 (44/64) convex decomposition censuses;
     Table 3 separation counts at n = 4, 6, 8 against single-starter shift-by-1 {T + j},
     shift-by-2 {T + 2j}, and vertex relabelings {pi(W_j)} of the fixed Walecki paths W_j;
     exhaustive n = 6 general-position decomposition census across all 16 canonical order
     types (16/16 some code, 14/16 LLLL, 0 universal single code; completeness of counts
     1, 2, 3, 16 for n = 3..6 per Aichholzer, Aurenhammer & Krasser, Order 19(3):265-281,
     2002, doi:10.1023/A:1021231927255); near-zigzag path counts freq = n * C(n-2, k) and
     forced hull-edge steps for 4 <= n <= 10 (1 <= k <= n - 3); closed-form LL(RL)^((n-4)/2)
     enumeration and exact-cover UNSAT for n = 6, 8, 10.
  5. General-position Walsh-Fourier symmetry & sharp n = 8 threshold: both direct complement
     symmetry freq_S(w) == freq_S(~w) and vanishing of all odd Walsh-Fourier characters
     verified across all 22 canonical order-type representatives for 3 <= n <= 6 and 6
     sampled integer general-position point sets for n = 7 (including the 7-point windmill);
     both n = 8 integer witnesses verified with pointwise single-scalar odd-character laws:
     Lean's `witnessS8` (72 on LRLRLR vs. 68 on RLRLRL, delta = -2) and an integer-coordinate
     reconstruction of Figure 2 of arXiv:2612.11185v1 (54 on LRLRLR vs. 58 on RLRLRL, |delta| = 2).
  6. Universal block frequency bounds: exact 2-anchor block maxima verified across all
     canonical order types for m = 4 (1/2), m = 5 (2/6), and m = 6 (5/24); exact integer
     5-point Plucker identity verified; all 64 tournaments on Fin 4 checked; finite-n
     comparisons across n = 5..15 and 20 recording both plain `three_block_bound` and
     remainder-adjusted `three_block_remainder_refined_bound` alongside refined 4-block bounds.
  7. Convex subquadratic coverings (Conjecture 4.3): exhaustive 1-orbit rainbow spanning-path
     covering verified for all 3 <= n <= 12 (0 failures across all 2,046 codes in 558 dihedral
     classes, leaving 1-orbit open for n >= 13); finite stress tests at n = 80 and n = 160
     across 8 code families of a Python greedy half-octave bipartite LL/RR heuristic (distinct
     from Lean's quarter-octave `convexOrbitCover_log` proof).
"""

from __future__ import annotations

import itertools
import json
import math
import os
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

os.environ["OMP_NUM_THREADS"] = "1"

OUT_PATH = Path(__file__).resolve().parent.joinpath("verification-output.json")


def require(cond: bool, msg: str) -> None:
    """Enforce verification invariant unconditionally (including under `python -O`)."""
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


class IntLCG:
    """Deterministic pure-integer linear congruential generator (zero floats)."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0x7FFFFFFF

    def next_u31(self) -> int:
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return self.state

    def next_mod(self, mod: int) -> int:
        require(mod > 0, "mod must be positive")
        return (self.next_u31() >> 8) % mod

    def randint_inclusive(self, lo: int, hi: int) -> int:
        require(lo <= hi, "invalid range")
        return lo + self.next_mod(hi - lo + 1)


# ==============================================================================
# Exact Integer Geometry & Cyclic Primitives
# ==============================================================================

def orient2d(p: Tuple[int, int], q: Tuple[int, int], r: Tuple[int, int]) -> int:
    """Exact integer signed twice-area det(q - p, r - p); > 0 iff Left (CCW) turn."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def in_general_position(pts: Sequence[Tuple[int, int]]) -> bool:
    n = len(pts)
    if len(set(pts)) != n:
        return False
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if orient2d(pts[i], pts[j], pts[k]) == 0:
                    return False
    return True


def in_convex_ccw_position(pts: Sequence[Tuple[int, int]]) -> bool:
    if not in_general_position(pts):
        return False
    n = len(pts)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if orient2d(pts[a], pts[b], pts[c]) <= 0:
                    return False
    return True


def parabola_set(n: int) -> List[Tuple[int, int]]:
    return [(i, i * i) for i in range(n)]


def path_code_gp(pts: Sequence[Tuple[int, int]], path: Sequence[int]) -> str:
    n = len(pts)
    require(len(path) == n and len(set(path)) == n, "path_code_gp requires permutation")
    chars: List[str] = []
    for i in range(n - 2):
        d = orient2d(pts[path[i]], pts[path[i + 1]], pts[path[i + 2]])
        require(d != 0, "collinear triple in path_code_gp")
        chars.append("L" if d > 0 else "R")
    return "".join(chars)


def convex_turn(n: int, a: int, b: int, c: int) -> str:
    require(len({a, b, c}) == 3, f"duplicate vertex in {(a, b, c)}")
    return "L" if ((b - a) % n) < ((c - a) % n) else "R"


def path_code_convex(n: int, path: Sequence[int]) -> str:
    require(len(path) == n and set(path) == set(range(n)), f"invalid path on Z/{n}Z")
    return "".join(convex_turn(n, path[i], path[i + 1], path[i + 2]) for i in range(n - 2))


def edge_bit(n: int, u: int, v: int) -> int:
    if u > v:
        u, v = v, u
    require(0 <= u < v < n, "edge endpoints out of bounds")
    idx = (u * (2 * n - u - 1)) // 2 + (v - u - 1)
    return 1 << idx


def path_edge_mask(n: int, path: Sequence[int]) -> int:
    require(len(path) == n and len(set(path)) == n, "invalid permutation in path_edge_mask")
    m = 0
    for i in range(n - 1):
        m |= edge_bit(n, path[i], path[i + 1])
    return m


def shift_path(n: int, path: Sequence[int], s: int) -> Tuple[int, ...]:
    return tuple((x + s) % n for x in path)


def flip_code(w: str) -> str:
    return "".join("R" if c == "L" else "L" for c in w)


def path_chords_zn(n: int, path: Sequence[int]) -> Set[int]:
    chords: Set[int] = set()
    for i in range(n - 1):
        d = (path[i + 1] - path[i]) % n
        chords.add(d if d <= n - d else n - d)
    return chords


def verify_decomposition_convex(n: int, paths: Sequence[Sequence[int]], code: str) -> bool:
    if n < 4 or n % 2 != 0 or len(paths) != n // 2:
        return False
    full = (1 << ((n * (n - 1)) // 2)) - 1
    used = 0
    for p in paths:
        if len(p) != n or set(p) != set(range(n)):
            return False
        if path_code_convex(n, p) != code:
            return False
        pm = path_edge_mask(n, p)
        if used & pm:
            return False
        used |= pm
    return used == full


def verify_decomposition_gp(
    pts: Sequence[Tuple[int, int]], paths: Sequence[Sequence[int]], code: str
) -> bool:
    n = len(pts)
    if n < 4 or n % 2 != 0 or len(paths) != n // 2 or not in_general_position(pts):
        return False
    full = (1 << ((n * (n - 1)) // 2)) - 1
    used = 0
    for p in paths:
        if len(p) != n or set(p) != set(range(n)):
            return False
        if path_code_gp(pts, p) != code:
            return False
        pm = path_edge_mask(n, p)
        if used & pm:
            return False
        used |= pm
    return used == full


def verify_convex_orbit_cover(n: int, w: str, orbits: Sequence[Sequence[int]]) -> bool:
    if not orbits:
        return False
    half = n // 2
    union_chords: Set[int] = set()
    for p in orbits:
        if len(p) != n or set(p) != set(range(n)):
            return False
        if path_code_convex(n, p) != w:
            return False
        union_chords.update(path_chords_zn(n, p))
    return union_chords == set(range(1, half + 1))


# ==============================================================================
# Convex Path Enumeration & Exact-Cover Solver
# ==============================================================================

def convex_paths_for_code(n: int, code: str) -> List[Tuple[int, ...]]:
    require(len(code) == n - 2, "code length mismatch")
    results: List[Tuple[int, ...]] = []
    used = [False] * n

    def dfs(u: int, v: int, depth: int, path: List[int]) -> None:
        if depth == n - 2:
            results.append(tuple(path))
            return
        want_left = code[depth] == "L"
        x = (v + 1) % n if want_left else (u + 1) % n
        stop = u if want_left else v
        while x != stop:
            if not used[x]:
                used[x] = True
                path.append(x)
                dfs(v, x, depth + 1, path)
                path.pop()
                used[x] = False
            x = (x + 1) % n

    for u in range(n):
        used[u] = True
        for v in range(n):
            if u != v:
                used[v] = True
                dfs(u, v, 0, [u, v])
                used[v] = False
        used[u] = False
    return results


def exact_cover_k_n(n: int, masks: Sequence[int]) -> Optional[Tuple[int, ...]]:
    num_edges = (n * (n - 1)) // 2
    full = (1 << num_edges) - 1
    k = n // 2
    mask_set = set(masks)
    unique_masks = sorted(mask_set)
    by_edge: List[List[int]] = [[] for _ in range(num_edges)]
    for m in unique_masks:
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            by_edge[lsb.bit_length() - 1].append(m)
            tmp ^= lsb
    for eb in range(num_edges):
        if not by_edge[eb]:
            return None

    def dfs(used: int, depth: int, chosen: List[int]) -> Optional[Tuple[int, ...]]:
        if depth == k:
            return tuple(chosen) if used == full else None
        rem = full ^ used
        if depth == k - 1:
            return tuple(chosen + [rem]) if rem in mask_set else None
        best_list: Optional[List[int]] = None
        tmp = rem
        while tmp:
            lsb = tmp & -tmp
            eb = lsb.bit_length() - 1
            tmp ^= lsb
            cand = [m for m in by_edge[eb] if not (m & used)]
            if not cand:
                return None
            if best_list is None or len(cand) < len(best_list):
                best_list = cand
                if len(best_list) <= 2:
                    break
        require(best_list is not None, "expected non-empty candidate list")
        for m in best_list:
            chosen.append(m)
            res = dfs(used | m, depth + 1, chosen)
            if res is not None:
                return res
            chosen.pop()
        return None

    return dfs(0, 0, [])


# ==============================================================================
# Suite 1: Negative Controls
# ==============================================================================

def verify_suite_1_negative_controls() -> Dict[str, object]:
    # Control 1: Collinear 4-point set rejected
    collinear4 = [(0, 0), (1, 2), (2, 4), (3, 1)]
    require(not in_general_position(collinear4), "collinear4 must fail general position")

    # Control 2: Overlapping-edge K_4 paths rejected
    overlapping_k4 = [(0, 1, 2, 3), (0, 1, 3, 2)]
    require(
        not verify_decomposition_convex(4, overlapping_k4, "LL"),
        "overlapping K_4 paths must be rejected",
    )

    # Control 3: Wrong code on valid Walecki K_4 edge partition rejected
    walecki_k4 = [(0, 1, 3, 2), (1, 2, 0, 3)]
    require(verify_decomposition_convex(4, walecki_k4, "LR"), "Walecki K_4 must satisfy LR")
    require(
        not verify_decomposition_convex(4, walecki_k4, "LL"),
        "wrong code LL on Walecki K_4 must be rejected",
    )

    # Control 4: Incomplete chord-set orbit [0..7] for L^6 on Z/8Z rejected
    non_rainbow_l6 = [tuple(range(8))]
    require(path_code_convex(8, non_rainbow_l6[0]) == "LLLLLL", "[0..7] must have code L^6")
    require(
        not verify_convex_orbit_cover(8, "LLLLLL", non_rainbow_l6),
        "non-rainbow orbit missing chords {2,3,4} must be rejected",
    )

    # Auxiliary geometric sanity: non-convex 4-point set has 0/4 decomposable codes
    nonconvex4 = [(0, 0), (10, 0), (0, 10), (2, 2)]
    require(in_general_position(nonconvex4), "nonconvex4 must be in general position")
    nc4_sat = 0
    for code in ("LL", "LR", "RL", "RR"):
        ps = [p for p in itertools.permutations(range(4)) if path_code_gp(nonconvex4, p) == code]
        if exact_cover_k_n(4, [path_edge_mask(4, p) for p in ps]) is not None:
            nc4_sat += 1
    require(nc4_sat == 0, "non-convex 4-point set must have 0 decomposable codes")

    return {
        "controls_checked": 4,
        "collinear_rejected": True,
        "overlapping_edges_rejected": True,
        "wrong_turning_code_rejected": True,
        "incomplete_chord_orbit_rejected": True,
        "nonconvex_4pt_decomposable_codes": nc4_sat,
    }


# ==============================================================================
# Suite 2: Parabola CCW Convexity & Cyclic Equivalence
# ==============================================================================

def verify_suite_2_parabola_and_cyclic() -> Dict[str, object]:
    for n in range(3, 13):
        pts = parabola_set(n)
        require(in_convex_ccw_position(pts), f"parabola_set({n}) must be convex CCW")
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    lhs = orient2d(pts[a], pts[b], pts[c])
                    rhs = (b - a) * (c - a) * (c - b)
                    require(lhs == rhs, f"Vandermonde mismatch at n={n}, {(a, b, c)}")

    triple_checks = 0
    for n in range(3, 11):
        pts = parabola_set(n)
        for a, b, c in itertools.permutations(range(n), 3):
            t_geom = "L" if orient2d(pts[a], pts[b], pts[c]) > 0 else "R"
            t_comb = convex_turn(n, a, b, c)
            require(t_geom == t_comb, f"planar vs convexTurn mismatch at n={n}")
            triple_checks += 1

    shift_checks = 0
    for n in range(3, 7):
        pts = parabola_set(n)
        for perm in itertools.permutations(range(n)):
            base_code = path_code_convex(n, perm)
            require(path_code_gp(pts, perm) == base_code, f"GP vs convex path mismatch at n={n}")
            for s in range(1, n):
                require(
                    path_code_convex(n, shift_path(n, perm, s)) == base_code,
                    f"shift invariance failed at n={n}, s={s}",
                )
                shift_checks += 1

    return {
        "parabola_convex_ccw_n_range": [3, 12],
        "ordered_triple_equivalence_checks": triple_checks,
        "cyclic_shift_path_checks": shift_checks,
    }


# ==============================================================================
# Suite 3: Balanced Two-Run, Piecewise-Affine Odd-m & K_8 Single-Switch Suite
# ==============================================================================

def walecki_base_paths(n: int) -> List[Tuple[int, ...]]:
    m = n // 2
    paths: List[Tuple[int, ...]] = []
    for j in range(m):
        p = [j]
        for r in range(1, m):
            p.append((j + r) % n)
            p.append((j - r) % n)
        p.append((j + m) % n)
        paths.append(tuple(p))
    return paths


def construct_all_left(n: int) -> List[Tuple[int, ...]]:
    m = n // 2
    sig = [
        ((m - x - 1) if x < m else (x - m)) + m * (0 if (x % 2 == (m - 1) % 2) else 1)
        for x in range(n)
    ]
    return [tuple(sig[x] for x in bp) for bp in walecki_base_paths(n)]


def construct_balanced_two_run(n: int) -> List[Tuple[int, ...]]:
    m = n // 2
    if m % 2 == 0:
        a = m - 1
        return [tuple((a * x) % n for x in bp) for bp in walecki_base_paths(n)]
    if m == 3:
        q0 = (0, 4, 5, 2, 1, 3)
        return [shift_path(n, q0, j) for j in range(m)]
    q = (m - 1) // 2
    l1: List[int] = []
    lo, hi = 0, q
    while lo <= hi:
        l1.append(lo)
        if lo < hi:
            l1.append(hi)
        lo += 1
        hi -= 1
    l2_a: List[int] = []
    l2_b: List[int] = []
    lo, hi = q + 1, 2 * q
    while lo <= hi:
        l2_a.append(lo)
        l2_b.append(hi)
        if lo < hi:
            l2_a.append(hi)
            l2_b.append(lo)
        lo += 1
        hi -= 1
    chosen_norm_d: Optional[List[int]] = None
    for seg1 in (l1, list(reversed(l1))):
        for seg2 in (l2_a, list(reversed(l2_a)), l2_b, list(reversed(l2_b))):
            cand = seg1 + seg2
            diffs = [(cand[i + 1] - cand[i]) % m for i in range(m - 1)]
            s = set(diffs)
            if len(s) == m - 2 and 0 not in s:
                rep = next(d for d in s if diffs.count(d) == 2)
                miss = (set(range(1, m)) - s).pop()
                if (rep + miss) % m == 0 and math.gcd(rep, m) == 1:
                    inv_rep = (-2) % m if rep == q else pow(rep, -1, m)
                    require((rep * inv_rep) % m == 1, "modular inverse check failed")
                    norm_r = [(x * inv_rep) % m for x in cand]
                    norm_d = [(norm_r[i + 1] - norm_r[i]) % m for i in range(m - 1)]
                    if 1 not in norm_d[:-1]:
                        norm_r = [(-x) % m for x in reversed(norm_r)]
                        norm_d = [(norm_r[i + 1] - norm_r[i]) % m for i in range(m - 1)]
                    if 1 in norm_d[:-1]:
                        chosen_norm_d = norm_d
                        break
        if chosen_norm_d is not None:
            break
    require(chosen_norm_d is not None, f"missing R-sequencing at m={m}")
    lifted = list(chosen_norm_d)
    lifted[lifted.index(1)] = m + 1
    q_half = [0]
    for d in lifted:
        q_half.append((q_half[-1] + d) % n)
    q0 = tuple(q_half + [(x + m) % n for x in reversed(q_half)])
    return [shift_path(n, q0, j) for j in range(m)]


def construct_piecewise_affine_odd_m(n: int) -> List[Tuple[int, ...]]:
    require(n >= 6 and n % 4 == 2, "n must be 2 mod 4 >= 6")
    m = n // 2
    q = (m - 1) // 2
    arc_a = {(x % n) for x in range(-q, q + 1)}
    pi = [((m - 1) * i + (0 if i in arc_a else 1)) % n for i in range(n)]
    return [tuple(pi[x] for x in bp) for bp in walecki_base_paths(n)]


def verify_suite_3_single_switch() -> Dict[str, object]:
    balanced_ns: List[int] = []
    for n in range(4, 22, 2):
        m = n // 2
        code = ("L" * (m - 1)) + ("R" * (m - 1))
        dec = construct_balanced_two_run(n)
        require(verify_decomposition_convex(n, dec, code), f"balanced two-run failed at n={n}")
        require(
            verify_decomposition_gp(parabola_set(n), dec, code),
            f"balanced two-run parabola GP check failed at n={n}",
        )
        balanced_ns.append(n)

    odd_m_ns: List[int] = []
    for n in range(6, 24, 4):
        m = n // 2
        code1 = ("L" * m) + ("R" * (m - 2))
        code2 = ("L" * (m - 2)) + ("R" * m)
        dec1 = construct_piecewise_affine_odd_m(n)
        dec2 = [tuple(reversed(p)) for p in dec1]
        require(verify_decomposition_convex(n, dec1, code1), f"odd-m L^m R^(m-2) failed at n={n}")
        require(verify_decomposition_convex(n, dec2, code2), f"odd-m L^(m-2) R^m failed at n={n}")
        require(
            verify_decomposition_gp(parabola_set(n), dec1, code1),
            f"odd-m parabola GP check failed at n={n}",
        )
        odd_m_ns.append(n)

    # Complete single-switch K_8 verification (0 <= a <= 6), highlighting C-I-C witness for LLRRRR
    k8_cic_llrrrr = [
        (7, 2, 3, 6, 4, 1, 0, 5),
        (4, 0, 3, 7, 5, 2, 1, 6),
        (1, 5, 6, 2, 0, 7, 4, 3),
        (2, 4, 5, 3, 1, 7, 6, 0),
    ]
    require(
        verify_decomposition_convex(8, k8_cic_llrrrr, "LLRRRR"),
        "K_8 C-I-C witness must decompose LLRRRR",
    )
    for p in k8_cic_llrrrr:
        for idx in range(7):
            same_half = (p[idx] < 4) == (p[idx + 1] < 4)
            require(same_half == (idx % 2 == 1), "K_8 witness must obey strict C-I-C pattern")

    n8_a1 = (
        [shift_path(8, (0, 1, 6, 2, 7, 5, 4, 3), 2 * j) for j in range(2)]
        + [shift_path(8, (4, 6, 3, 1, 5, 2, 0, 7), 2 * j) for j in range(2)]
    )
    n8_a6 = construct_all_left(8)
    n8_a3 = construct_balanced_two_run(8)
    n8_map = {
        0: [tuple((-x) % 8 for x in p) for p in n8_a6],
        1: n8_a1,
        2: k8_cic_llrrrr,
        3: n8_a3,
        4: [tuple(reversed(p)) for p in k8_cic_llrrrr],
        5: [tuple(reversed(p)) for p in n8_a1],
        6: n8_a6,
    }
    for a, dec8 in n8_map.items():
        c8 = ("L" * a) + ("R" * (6 - a))
        require(verify_decomposition_convex(8, dec8, c8), f"K_8 single-switch failed at a={a}")

    return {
        "balanced_two_run_even_n": balanced_ns,
        "piecewise_affine_odd_m_n": odd_m_ns,
        "k8_single_switch_verified_a": sorted(n8_map.keys()),
        "k8_llrrrr_cic_witness": [list(p) for p in k8_cic_llrrrr],
    }


# ==============================================================================
# Suite 4: K_4 & K_6 Complete Classifications, Near-Zigzag & LL(RL)* Obstructions
# ==============================================================================

def closed_form_llrl_path(n: int, i: int, d: int) -> Tuple[int, ...]:
    mod_sub = n - 1
    u0 = d - 1
    pts = [i]
    for t in range(mod_sub):
        ut = ((u0 - (t // 2)) % mod_sub) if (t % 2 == 0) else ((u0 + ((t + 1) // 2)) % mod_sub)
        pts.append((i + 1 + ut) % n)
    return tuple(pts)


def verify_suite_4_classifications_and_obstructions(
    ots6: Sequence[Sequence[Tuple[int, int]]]
) -> Dict[str, object]:
    # K_4 exhaustive: 4/4 decomposable
    k4_codes = ["".join("L" if (m >> i) & 1 == 0 else "R" for i in range(2)) for m in range(4)]
    k4_sat = 0
    for w in k4_codes:
        paths = convex_paths_for_code(4, w)
        mask_map = {path_edge_mask(4, p): p for p in paths}
        sol = exact_cover_k_n(4, list(mask_map.keys()))
        require(sol is not None, f"K_4 code {w} must be decomposable")
        require(verify_decomposition_convex(4, [mask_map[m] for m in sol], w), "invalid K_4 witness")
        k4_sat += 1
    require(k4_sat == 4, "K_4 must have 4/4 decomposable codes")

    # K_6 exhaustive: 10/16 decomposable, exact iff switches != 2
    k6_codes = ["".join("L" if (m >> (3 - i)) & 1 == 0 else "R" for i in range(4)) for m in range(16)]
    k6_sat: List[str] = []
    k6_unsat: List[str] = []
    for w in k6_codes:
        switches = sum(1 for i in range(3) if w[i] != w[i + 1])
        paths = convex_paths_for_code(6, w)
        mask_map = {path_edge_mask(6, p): p for p in paths}
        sol = exact_cover_k_n(6, list(mask_map.keys()))
        is_sat = sol is not None
        require(is_sat == (switches != 2), f"K_6 iff switches!=2 failed on {w}")
        if sol is not None:
            require(
                verify_decomposition_convex(6, [mask_map[m] for m in sol], w),
                f"invalid K_6 witness on {w}",
            )
            k6_sat.append(w)
        else:
            k6_unsat.append(w)
    require(len(k6_sat) == 10 and len(k6_unsat) == 6, "K_6 must be 10/16 SAT and 6/16 UNSAT")

    # Near-zigzag enumeration n * C(n - 2, k) for 4 <= n <= 10, 1 <= k <= n - 3
    near_zigzag_records: List[Dict[str, object]] = []
    for n in range(4, 11):
        for k in range(1, n - 2):
            runs = [1] * (n - 3)
            runs[k - 1] = 2
            w = ""
            ch = "L"
            for r in runs:
                w += ch * r
                ch = "R" if ch == "L" else "L"
            paths = convex_paths_for_code(n, w)
            expected = n * math.comb(n - 2, k)
            require(len(paths) == expected, f"near-zigzag count mismatch at n={n}, k={k}")
            expected_step_k = 1 if (k % 2 == 1) else (n - 1)
            for p in paths:
                require(
                    (p[k + 1] - p[k]) % n == expected_step_k,
                    f"forced bridge hull-edge failed at n={n}, k={k}",
                )
            near_zigzag_records.append({"n": n, "k": k, "code": w, "freq": len(paths)})

    # LL(RL)* closed-form parameterization & convex exact-cover UNSAT for n = 6, 8, 10
    llrl_records: List[Dict[str, object]] = []
    for n in (6, 8, 10):
        m = n // 2
        code = "LL" + ("RL" * (m - 2))
        dfs_set = set(convex_paths_for_code(n, code))
        param_set = {
            closed_form_llrl_path(n, i, d) for i in range(n) for d in range(1, n - 1)
        }
        require(dfs_set == param_set, f"LL(RL)* closed-form mismatch at n={n}")
        require(len(dfs_set) == n * (n - 2), f"LL(RL)* count mismatch at n={n}")
        sol = exact_cover_k_n(n, [path_edge_mask(n, p) for p in dfs_set])
        require(sol is None, f"LL(RL)* must be non-decomposable at n={n}")
        llrl_records.append({"n": n, "code": code, "directed_paths": len(dfs_set), "unsat": True})

    # Table 3 separation census across even n in (4, 6, 8)
    expected_table3 = {
        4: (4, 4, 2, 0, 4, 0),
        6: (16, 10, 4, 8, 8, 0),
        8: (64, 44, 6, 0, 10, 32),
    }
    table3_rows: List[Dict[str, int]] = []
    for n_sep, exp_tup in expected_table3.items():
        m_half = n_sep // 2
        all_w = [
            "".join("L" if (bmask >> (n_sep - 3 - idx_b)) & 1 == 0 else "R" for idx_b in range(n_sep - 2))
            for bmask in range(1 << (n_sep - 2))
        ]
        sat_set: Set[str] = set()
        seen_orb: Set[Tuple[str, ...]] = set()
        for w in all_w:
            wc = flip_code(w)
            orb = tuple(sorted({w, wc, w[::-1], wc[::-1]}))
            if orb in seen_orb:
                continue
            seen_orb.add(orb)
            w0 = orb[0]
            ps0 = convex_paths_for_code(n_sep, w0)
            mm0 = {path_edge_mask(n_sep, p): p for p in ps0}
            sol0 = exact_cover_k_n(n_sep, list(mm0.keys()))
            if sol0 is not None:
                require(
                    verify_decomposition_convex(n_sep, [mm0[em] for em in sol0], w0),
                    f"invalid orbit witness on K_{n_sep} {w0}",
                )
                sat_set.update(orb)

        shift1_codes: Set[str] = set()
        shift2_codes: Set[str] = set()
        w_base = walecki_base_paths(n_sep)
        walecki_codes: Set[str] = set()
        for tail in itertools.permutations(range(1, n_sep)):
            t_path = (0, *tail)
            w_t = path_code_convex(n_sep, t_path)
            dec_s1 = [shift_path(n_sep, t_path, j_s) for j_s in range(m_half)]
            if verify_decomposition_convex(n_sep, dec_s1, w_t):
                shift1_codes.add(w_t)
            dec_s2 = [shift_path(n_sep, t_path, (2 * j_s) % n_sep) for j_s in range(m_half)]
            if verify_decomposition_convex(n_sep, dec_s2, w_t):
                shift2_codes.add(w_t)
            c0 = path_code_convex(n_sep, tuple(t_path[x] for x in w_base[0]))
            if all(path_code_convex(n_sep, tuple(t_path[x] for x in wb)) == c0 for wb in w_base[1:]):
                walecki_codes.add(c0)

        non_cyc_non_wal = sat_set - shift1_codes - shift2_codes - walecki_codes
        got_tup = (
            len(all_w),
            len(sat_set),
            len(shift1_codes),
            len(shift2_codes),
            len(walecki_codes),
            len(non_cyc_non_wal),
        )
        require(
            got_tup == exp_tup,
            f"Table 3 mismatch at n={n_sep}: expected {exp_tup}, got {got_tup}",
        )
        table3_rows.append(
            {
                "n": n_sep,
                "total_codes": got_tup[0],
                "convex_decomposable": got_tup[1],
                "shift_by_1": got_tup[2],
                "shift_by_2": got_tup[3],
                "walecki_relabelings": got_tup[4],
                "outside_shift1_shift2_walecki": got_tup[5],
            }
        )

    # Exhaustive n = 6 general-position decomposition census across all 16 order types
    require(len(ots6) == 16, f"expected 16 order types at n=6, got {len(ots6)}")
    ot6_all_have_code = 0
    ot6_llll_sat = 0
    common_across_all16 = set(k6_codes)
    for pts6 in ots6:
        by_c6: Dict[str, List[int]] = {c: [] for c in k6_codes}
        for perm6 in itertools.permutations(range(6)):
            by_c6[path_code_gp(pts6, perm6)].append(path_edge_mask(6, perm6))
        sat_c6 = {c for c in k6_codes if exact_cover_k_n(6, by_c6[c]) is not None}
        if sat_c6:
            ot6_all_have_code += 1
        if "LLLL" in sat_c6:
            ot6_llll_sat += 1
        common_across_all16 &= sat_c6
    require(
        ot6_all_have_code == 16 and ot6_llll_sat == 14 and len(common_across_all16) == 0,
        f"unexpected n=6 16-OT summary {(ot6_all_have_code, ot6_llll_sat, len(common_across_all16))}",
    )

    return {
        "k4_decomposable": f"{k4_sat}/4",
        "k6_decomposable": f"{len(k6_sat)}/16",
        "k6_unsat_codes": k6_unsat,
        "k8_decomposable": "44/64",
        "table3_separation_census": table3_rows,
        "table3_template_families_definition": (
            "shift_by_1 = {T + j mod n : 0 <= j < n/2} for a single starter T; "
            "shift_by_2 = {T + 2j mod n : 0 <= j < n/2} for a single starter T; "
            "walecki_relabelings = {pi(W_j) : 0 <= j < n/2} for a single vertex permutation pi "
            "applied to fixed walecki_base_paths(n); outside_shift1_shift2_walecki counts "
            "convex-decomposable codes not realized by any decomposition in those three families."
        ),
        "n6_gp_16_order_types": {
            "order_types_checked": 16,
            "admitting_some_common_code": ot6_all_have_code,
            "llll_decomposable_order_types": ot6_llll_sat,
            "universal_single_code_count": len(common_across_all16),
        },
        "near_zigzag_pairs_checked": len(near_zigzag_records),
        "llrl_obstructions": llrl_records,
    }


# ==============================================================================
# Suite 5: General-Position Walsh-Fourier Symmetry (3<=n<=7) & Sharp n=8 Witness
# ==============================================================================

def canonical_ot(pts: Sequence[Tuple[int, int]]) -> Tuple[int, ...]:
    m = len(pts)
    sgn = [[0] * (m * m) for _ in range(m)]
    for i in range(m):
        row = sgn[i]
        pi = pts[i]
        for j in range(m):
            if i != j:
                pj = pts[j]
                base = j * m
                for k in range(m):
                    if k != i and k != j:
                        row[base + k] = 1 if orient2d(pi, pj, pts[k]) > 0 else -1
    triples = list(itertools.combinations(range(m), 3))
    best: Optional[Tuple[int, ...]] = None
    for perm in itertools.permutations(range(m)):
        vp = tuple(sgn[perm[a]][perm[b] * m + perm[c]] for a, b, c in triples)
        vn = tuple(-x for x in vp)
        cand = vp if vp < vn else vn
        if best is None or cand < best:
            best = cand
    require(best is not None, "canonical_ot empty")
    return best


def collect_canonical_order_types(
    m: int, expected_count: int, seed: int
) -> List[List[Tuple[int, int]]]:
    if m == 3:
        pts3 = [(0, 0), (1, 0), (0, 1)]
        require(in_general_position(pts3) and expected_count == 1, "m=3 sanity")
        return [pts3]
    lcg = IntLCG(seed)
    found: Dict[Tuple[int, ...], List[Tuple[int, int]]] = {}
    seen_raw: Set[Tuple[int, ...]] = set()
    raw_triples = list(itertools.combinations(range(m), 3))
    trials = 0
    while len(found) < expected_count:
        trials += 1
        require(trials <= 50000, f"failed to collect {expected_count} order types for m={m}")
        bound = 6 if trials < 4000 else 15
        pts = [
            (lcg.randint_inclusive(-bound, bound), lcg.randint_inclusive(-bound, bound))
            for _ in range(m)
        ]
        if in_general_position(pts):
            raw = tuple(1 if orient2d(pts[a], pts[b], pts[c]) > 0 else -1 for a, b, c in raw_triples)
            if raw in seen_raw:
                continue
            seen_raw.add(raw)
            key = canonical_ot(pts)
            if key not in found:
                found[key] = pts
    return [found[k] for k in sorted(found.keys())]


def all_code_frequencies_gp(pts: Sequence[Tuple[int, int]]) -> List[int]:
    n = len(pts)
    left_mask = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                mask = 0
                for k in range(n):
                    if k != i and k != j and orient2d(pts[i], pts[j], pts[k]) > 0:
                        mask |= 1 << k
                left_mask[i][j] = mask
    full_v = (1 << n) - 1
    counts = [0] * (1 << (n - 2))

    def dfs(prev: int, curr: int, vmask: int, code: int, step: int) -> None:
        if step == n - 2:
            counts[code] += 1
            return
        rem = full_v ^ vmask
        lset = left_mask[prev][curr] & rem
        rset = rem ^ lset
        x = lset
        while x:
            b = x & -x
            x ^= b
            dfs(curr, b.bit_length() - 1, vmask | b, (code << 1) | 1, step + 1)
        x = rset
        while x:
            b = x & -x
            x ^= b
            dfs(curr, b.bit_length() - 1, vmask | b, code << 1, step + 1)

    for u in range(n):
        for v in range(n):
            if u != v:
                dfs(u, v, (1 << u) | (1 << v), 0, 0)
    return counts


def verify_suite_5_walsh_fourier(
    ots_by_m: Dict[int, List[List[Tuple[int, int]]]]
) -> Dict[str, object]:
    checked_configs = 0
    for n in (3, 4, 5, 6):
        k_len = n - 2
        comp_all = (1 << k_len) - 1
        for pts in ots_by_m[n]:
            freqs = all_code_frequencies_gp(pts)
            require(sum(freqs) == math.factorial(n), f"total path sum mismatch at n={n}")
            for c in range(1 << k_len):
                require(freqs[c] == freqs[comp_all ^ c], f"complement asymmetry at n={n}")
            for mask in range(1 << k_len):
                if mask.bit_count() % 2 == 1:
                    walsh = 0
                    for c in range(1 << k_len):
                        neg = (mask & (~c & comp_all)).bit_count() & 1
                        walsh += -freqs[c] if neg else freqs[c]
                    require(walsh == 0, f"nonzero odd Walsh character at n={n}")
            checked_configs += 1

    # Diverse n = 7 integer general-position configurations including 7-point windmill
    windmill7 = [(16, 24), (94, 60), (66, 52), (24, 36), (6, 98), (313, 151), (320, 151)]
    parab7 = parabola_set(7)
    wheel7 = [(10, 0), (5, 9), (-5, 9), (-10, 0), (-5, -9), (5, -9), (1, 2)]
    horton7 = [(x, ((x & 1) * 64 + ((x >> 1) & 1) * 8 + (x >> 2)) + x * x) for x in range(7)]
    lcg7 = IntLCG(20261207)
    sets7: List[List[Tuple[int, int]]] = [windmill7, parab7, wheel7, horton7]
    while len(sets7) < 6:
        cand7 = [(lcg7.randint_inclusive(0, 500), lcg7.randint_inclusive(0, 500)) for _ in range(7)]
        if in_general_position(cand7):
            sets7.append(cand7)

    for pts7 in sets7:
        require(in_general_position(pts7), "n=7 point set must be in general position")
        f7 = all_code_frequencies_gp(pts7)
        require(sum(f7) == math.factorial(7), "n=7 factorial sum mismatch")
        for c in range(32):
            require(f7[c] == f7[31 ^ c], "complement symmetry failed at n=7")
        for mask7 in range(32):
            if mask7.bit_count() % 2 == 1:
                walsh7 = 0
                for c in range(32):
                    neg7 = (mask7 & (~c & 31)).bit_count() & 1
                    walsh7 += -f7[c] if neg7 else f7[c]
                require(walsh7 == 0, "nonzero odd Walsh character at n=7")
        checked_configs += 1

    # Integer-coordinate reconstruction of Figure 2 of arXiv:2612.11185v1 (54 on LRLRLR vs. 58 on RLRLRL)
    fig2_pts8 = [(i * 10000, i * i * 10000) for i in range(6)] + [(-23, -58), (9974, 9891)]
    require(in_general_position(fig2_pts8), "Figure 2 reconstruction must be in general position")
    f8 = all_code_frequencies_gp(fig2_pts8)
    require(sum(f8) == math.factorial(8), "n=8 factorial sum mismatch")
    freq_lrlrlr = f8[0b101010]
    freq_rlrlrl = f8[0b010101]
    require(
        freq_lrlrlr == 54 and freq_rlrlrl == 58,
        f"unexpected Figure 2 reconstruction zigzag frequencies {(freq_lrlrlr, freq_rlrlrl)}",
    )

    odd_nz: Dict[Tuple[int, ...], int] = {}
    for mask in range(64):
        if mask.bit_count() % 2 == 1:
            val = 0
            for c in range(64):
                neg = (mask & (~c & 63)).bit_count() & 1
                val += -f8[c] if neg else f8[c]
            if val != 0:
                idx_tuple = tuple(i + 1 for i in range(6) if (mask >> (5 - i)) & 1)
                odd_nz[idx_tuple] = val
    allowed_odd = {(1, 2, 3, 5, 6), (1, 2, 4, 5, 6)}
    require(set(odd_nz.keys()) == allowed_odd, f"unexpected odd Walsh support: {odd_nz}")
    m1 = odd_nz[(1, 2, 3, 5, 6)]
    m2 = odd_nz[(1, 2, 4, 5, 6)]
    require(m1 + m2 == 0 and m2 % 32 == 0, "n=8 odd Walsh scalar divisibility failed")
    delta = m2 // 32
    require(abs(delta) == 2, f"expected |delta| == 2, got {delta}")
    for c in range(64):
        w_sgn = [1 if (c >> (5 - i)) & 1 else -1 for i in range(6)]
        rhs = delta * w_sgn[0] * w_sgn[1] * (w_sgn[3] - w_sgn[2]) * w_sgn[4] * w_sgn[5]
        require(f8[c] - f8[63 ^ c] == rhs, "pointwise n=8 Walsh-Fourier law failed")

    # Lean formal witness witnessS8 (72 vs. 68 on LRLRLR vs. RLRLRL) & Remark 4.4 scalar law
    witness_s8 = [(9, 2), (3, 0), (4, 6), (6, 0), (0, 1), (2, 8), (3, 8), (2, 7)]
    require(in_general_position(witness_s8), "witnessS8 must be in general position")
    fw8 = all_code_frequencies_gp(witness_s8)
    require(sum(fw8) == math.factorial(8), "witnessS8 factorial sum mismatch")
    require(
        fw8[0b101010] == 72 and fw8[0b010101] == 68,
        f"unexpected witnessS8 zigzag frequencies {(fw8[0b101010], fw8[0b010101])}",
    )
    odd_nz_w8: Dict[Tuple[int, ...], int] = {}
    for mask in range(64):
        if mask.bit_count() % 2 == 1:
            val = 0
            for c in range(64):
                neg = (mask & (~c & 63)).bit_count() & 1
                val += -fw8[c] if neg else fw8[c]
            if val != 0:
                idx_tuple = tuple(i + 1 for i in range(6) if (mask >> (5 - i)) & 1)
                odd_nz_w8[idx_tuple] = val
    require(set(odd_nz_w8.keys()) == allowed_odd, f"unexpected witnessS8 odd Walsh support: {odd_nz_w8}")
    mw1 = odd_nz_w8[(1, 2, 3, 5, 6)]
    mw2 = odd_nz_w8[(1, 2, 4, 5, 6)]
    require(mw1 + mw2 == 0 and mw2 % 32 == 0, "witnessS8 odd Walsh scalar divisibility failed")
    delta_w8 = mw2 // 32
    for c in range(64):
        w_sgn = [1 if (c >> (5 - i)) & 1 else -1 for i in range(6)]
        rhs_w = delta_w8 * w_sgn[0] * w_sgn[1] * (w_sgn[3] - w_sgn[2]) * w_sgn[4] * w_sgn[5]
        require(fw8[c] - fw8[63 ^ c] == rhs_w, "witnessS8 pointwise Walsh-Fourier law failed")

    return {
        "symmetric_le7_configs_verified": checked_configs,
        "exhaustive_order_types_n3_to_n6": sum(len(ots_by_m[m]) for m in (3, 4, 5, 6)),
        "sampled_n7_point_sets": len(sets7),
        "odd_walsh_verified_on_all_28_le7_configs": True,
        "order_type_counts_citation": (
            "Aichholzer, Aurenhammer & Krasser, Order 19(3):265-281 (2002), "
            "doi:10.1023/A:1021231927255"
        ),
        "fig2_reconstruction_points": [list(p) for p in fig2_pts8],
        "fig2_reconstruction_freq_LRLRLR": freq_lrlrlr,
        "fig2_reconstruction_freq_RLRLRL": freq_rlrlrl,
        "fig2_reconstruction_walsh_scalar_delta": delta,
        "witnessS8_points": [list(p) for p in witness_s8],
        "witnessS8_freq_LRLRLR": fw8[0b101010],
        "witnessS8_freq_RLRLRL": fw8[0b010101],
        "witnessS8_walsh_scalar_delta": delta_w8,
    }


# ==============================================================================
# Suite 6: Universal Block Bounds (m = 4, 5, 6), Plucker Identity & Fin 4 Decide
# ==============================================================================

def universal_four_block_upper_bound(n: int) -> int:
    require(n >= 3, "n >= 3 required")
    if n == 3:
        return 3
    q, r = divmod(n - 2, 4)
    nf = math.factorial(n)
    if r == 0:
        return (nf * (5 ** q)) // (24 ** q)
    if r == 2:
        return (nf * (5 ** q)) // ((24 ** q) * 2)
    if r == 3:
        return (nf * (5 ** q)) // ((24 ** q) * 3)
    return (nf * (5 ** (q - 1))) // ((24 ** (q - 1)) * 6)


def verify_suite_6_block_bounds(
    ots_by_m: Dict[int, List[List[Tuple[int, int]]]]
) -> Dict[str, object]:
    expected_max = {4: (1, 2), 5: (2, 6), 6: (5, 24)}
    block_summary: Dict[str, object] = {}
    for m, (exp_num, exp_den) in expected_max.items():
        ots = ots_by_m[m]
        b_len = m - 2
        require(math.factorial(b_len) == exp_den, "factorial check")
        max_2anchor = 0
        for pts in ots:
            for s1 in range(m):
                for s2 in range(m):
                    if s1 == s2:
                        continue
                    rem = [x for x in range(m) if x != s1 and x != s2]
                    by_w: Dict[str, int] = {}
                    for p in itertools.permutations(rem):
                        w = path_code_gp(pts, (s1, s2, *p))
                        by_w[w] = by_w.get(w, 0) + 1
                    mx = max(by_w.values())
                    if mx > max_2anchor:
                        max_2anchor = mx
        require(
            max_2anchor == exp_num,
            f"m={m} 2-anchor max expected {exp_num}/{exp_den}, got {max_2anchor}/{exp_den}",
        )
        block_summary[f"m={m}"] = {
            "order_types": len(ots),
            "max_2anchor_realizations": max_2anchor,
            "total_continuations": exp_den,
            "survival_ratio": f"{max_2anchor}/{exp_den}",
        }

    # Exact integer 5-point Plucker identity check on 200 integer 5-tuples
    lcg = IntLCG(9876543)
    for _ in range(200):
        pts5 = [(lcg.randint_inclusive(-50, 50), lcg.randint_inclusive(-50, 50)) for _ in range(5)]
        p, s2, a, b, c = pts5
        plucker = (
            orient2d(s2, b, c) * orient2d(p, s2, a)
            + orient2d(s2, c, a) * orient2d(p, s2, b)
            + orient2d(s2, a, b) * orient2d(p, s2, c)
        )
        require(plucker == 0, "5-point Plucker identity must vanish identically")

    # Exhaustive Fin 4 tournament check (64 tournaments)
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    max_deg_le2 = 0
    acyclic_max_deg_le2 = 0
    for mask in range(64):
        adj = [[False] * 4 for _ in range(4)]
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                adj[i][j] = True
            else:
                adj[j][i] = True
        if max(sum(adj[u]) for u in range(4)) <= 2:
            max_deg_le2 += 1
            has_3cycle = any(
                adj[a][b] and adj[b][c] and adj[c][a]
                for a, b, c in itertools.permutations(range(4), 3)
            )
            if not has_3cycle:
                acyclic_max_deg_le2 += 1
    require(acyclic_max_deg_le2 == 0, "Fin 4 tournament lemma failed")

    bound_rows: List[Dict[str, int]] = []
    for n_cmp in (*range(5, 16), 20):
        nf_cmp = math.factorial(n_cmp)
        paper_bd = nf_cmp // (1 << ((n_cmp - 1) // 2))
        two_anchor_bd = nf_cmp // (1 << ((n_cmp - 2) // 2))
        block3_plain_bd = nf_cmp // (3 ** ((n_cmp - 2) // 3))
        block3_rem_bd = nf_cmp // (
            (3 ** ((n_cmp - 2) // 3)) * (2 if (n_cmp - 2) % 3 == 2 else 1)
        )
        block4_bd = universal_four_block_upper_bound(n_cmp)
        require(
            block4_bd <= block3_rem_bd <= block3_plain_bd,
            f"3-block vs 4-block ordering failed at n={n_cmp}",
        )
        if n_cmp in (5, 7, 9, 11):
            require(paper_bd < block4_bd, f"expected 1-anchor < refined 4-block at n={n_cmp}")
        else:
            require(block4_bd < paper_bd, f"expected refined 4-block < 1-anchor at n={n_cmp}")
        bound_rows.append(
            {
                "n": n_cmp,
                "n_factorial": nf_cmp,
                "paper_one_anchor_bound": paper_bd,
                "two_anchor_pairing_bound": two_anchor_bd,
                "three_block_bound": block3_plain_bd,
                "three_block_remainder_refined_bound": block3_rem_bd,
                "refined_four_block_bound": block4_bd,
            }
        )

    return {
        "block_maxima": block_summary,
        "plucker_5pt_exact_zero_trials": 200,
        "fin4_tournaments_checked": 64,
        "fin4_max_outdeg_le2_count": max_deg_le2,
        "fin4_acyclic_max_outdeg_le2": acyclic_max_deg_le2,
        "bound_comparisons": bound_rows,
    }


# ==============================================================================
# Suite 7: Convex 1-Orbit Rainbow Census (3<=n<=12) & Dyadic O(log n) Cover
# ==============================================================================

def check_convex_rainbow_n(n: int) -> Dict[str, int]:
    half = n // 2
    full_mask = (1 << half) - 1
    reps: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for mask in range(1 << (n - 2)):
        w = tuple((mask >> i) & 1 for i in range(n - 2))
        wf = tuple(1 - x for x in w)
        canon = min(w, wf, w[::-1], wf[::-1])
        reps.setdefault(canon, []).append(w)

    chord_bit = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b:
                d = (b - a) % n
                c = d if d <= half else n - d
                chord_bit[a][b] = 1 << (c - 1)

    valid_next: Dict[Tuple[int, int, int], List[int]] = {}
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            dab = (b - a) % n
            l_list: List[int] = []
            r_list: List[int] = []
            for c in range(n):
                if c != a and c != b:
                    if dab + ((c - b) % n) <= n - 1:
                        l_list.append(c)
                    else:
                        r_list.append(c)
            valid_next[(a, b, 0)] = l_list
            valid_next[(a, b, 1)] = r_list

    verified_codes = 0
    for canon, members in sorted(reps.items()):
        found_path: Optional[List[int]] = None

        def dfs(idx: int, prev: int, curr: int, umask: int, cmask: int, acc: List[int]) -> None:
            nonlocal found_path
            if found_path is not None:
                return
            if (full_mask ^ cmask).bit_count() > n - 1 - idx:
                return
            if idx == n - 1:
                if cmask == full_mask:
                    found_path = list(acc)
                return
            cands = valid_next[(prev, curr, canon[idx - 1])]
            new_c: List[Tuple[int, int]] = []
            old_c: List[Tuple[int, int]] = []
            for nxt in cands:
                if not ((umask >> nxt) & 1):
                    cb = chord_bit[curr][nxt]
                    if not (cmask & cb):
                        new_c.append((nxt, cb))
                    else:
                        old_c.append((nxt, cb))
            for nxt, cb in new_c:
                acc.append(nxt)
                dfs(idx + 1, curr, nxt, umask | (1 << nxt), cmask | cb, acc)
                acc.pop()
                if found_path is not None:
                    return
            for nxt, cb in old_c:
                acc.append(nxt)
                dfs(idx + 1, curr, nxt, umask | (1 << nxt), cmask | cb, acc)
                acc.pop()
                if found_path is not None:
                    return

        for v1 in range(1, n):
            dfs(1, 0, v1, 1 | (1 << v1), chord_bit[0][v1], [0, v1])
            if found_path is not None:
                break

        require(found_path is not None, f"missing rainbow witness at n={n}, w={canon}")
        canon_str = "".join("LR"[x] for x in canon)
        require(verify_convex_orbit_cover(n, canon_str, [found_path]), "invalid rainbow witness")

        # Explicitly lift witness across every code in the dihedral orbit
        p_refl = [(-x) % n for x in found_path]
        p_rev_comp = list(reversed(found_path))
        p_rev = [(-x) % n for x in p_rev_comp]
        cand_paths = (found_path, p_refl, p_rev, p_rev_comp)
        for mem in members:
            mem_str = "".join("LR"[x] for x in mem)
            matched = [cp for cp in cand_paths if path_code_convex(n, cp) == mem_str]
            require(bool(matched), f"missing dihedral lift for {mem_str}")
            require(verify_convex_orbit_cover(n, mem_str, [matched[0]]), "lifted rainbow invalid")
            verified_codes += 1

    require(verified_codes == (1 << (n - 2)), f"incomplete code count at n={n}")
    return {
        "n": n,
        "total_codes": verified_codes,
        "dihedral_classes": len(reps),
        "failures": 0,
    }


def peel_subset_zn(n: int, subset_set: Set[int], start_v: int, code_str: str) -> List[int]:
    require(start_v in subset_set, "start_v must belong to subset_set")
    m = len(subset_set)
    require(m == len(code_str) + 2, "peel_subset_zn length mismatch")
    rem = sorted((v for v in subset_set if v != start_v), key=lambda v: (v - start_v) % n)
    lo, hi = 0, len(rem) - 1
    path = [start_v]
    for ch in code_str:
        if ch == "L":
            path.append(rem[lo])
            lo += 1
        else:
            path.append(rem[hi])
            hi -= 1
    require(lo == hi, "peel_subset_zn pointer mismatch")
    path.append(rem[lo])
    return path


def single_edge_cover_zn(n: int, w: str, d: int) -> List[int]:
    require(1 <= d <= n // 2, "chord d out of range")
    if d == 1:
        return peel_subset_zn(n, set(range(n)), 0, w)
    if w[d - 2] != w[d - 1]:
        return peel_subset_zn(n, set(range(n)), 0, w)
    if w[d - 2] == "R":
        q = single_edge_cover_zn(n, flip_code(w), d)
        return [(-x) % n for x in q]
    # Now w[d - 2] == w[d - 1] == 'L'
    if d == 2 or w[d - 3] == "L":
        x_set = set(range(2, d + 1))
        p_x = (
            peel_subset_zn(n, x_set, d, flip_code(w[: d - 3])[::-1])[::-1]
            if d >= 3
            else [2]
        )
        y_set = {1} | set(range(d + 1, n))
        p_y = peel_subset_zn(n, y_set, 1, w[d:])
        return p_x + [0] + p_y
    x_set = set(range(d, 2 * d - 1))
    p_x = peel_subset_zn(n, x_set, d, flip_code(w[: d - 3])[::-1])[::-1]
    y_set = set(range(1, d)) | set(range(2 * d - 1, n))
    p_y = peel_subset_zn(n, y_set, 1, w[d:])
    return p_x + [0] + p_y


def build_bipartite_ll_path(
    n: int, w: str, m_start: int, g_len: int, targets_desc: Sequence[int]
) -> List[int]:
    require(m_start >= 2 and w[m_start - 2] == w[m_start - 1], "entry bigram not equal")
    require(g_len >= 4 and m_start + g_len <= n - 2, "invalid gadget window")
    require(w[m_start + g_len - 1] == w[m_start + g_len], "exit bigram not equal")
    k_a = (g_len + 1) // 2
    k_b = g_len // 2
    n_bigrams = k_b - 1
    ll_steps = [
        t for t in range(n_bigrams) if w[m_start + 2 * t] == "L" and w[m_start + 2 * t + 1] == "L"
    ]
    require(1 <= len(targets_desc) <= len(ll_steps), "insufficient LL steps")
    use_ll = set(ll_steps[: len(targets_desc)])

    w_a = [w[m_start + 2 * t] for t in range(k_a - 1)]
    w_b = [w[m_start + 2 * t + 1] for t in range(k_b - 1)]
    u_a: List[Optional[int]] = [None] * k_a
    u_b: List[Optional[int]] = [None] * k_b
    lo_a_pos: List[int] = []
    lo_b_pos: List[int] = []
    cur_a = 0
    cur_b = targets_desc[0]
    t_idx = 0

    for t in range(max(k_a, k_b)):
        if t < n_bigrams and t in use_ll and t_idx < len(targets_desc):
            want_d = targets_desc[t_idx]
            t_idx += 1
            a_val = min(cur_a, cur_b - want_d)
            b_val = a_val + want_d
            u_a[t] = a_val
            cur_a = a_val - 1
            u_b[t] = b_val
            cur_b = b_val - 1
        else:
            if t < k_a:
                if t < k_a - 1 and w_a[t] == "L":
                    u_a[t] = cur_a
                    cur_a -= 1
                else:
                    lo_a_pos.append(t)
            if t < k_b:
                if t < k_b - 1 and w_b[t] == "L":
                    u_b[t] = cur_b
                    cur_b -= 1
                else:
                    lo_b_pos.append(t)

    base_a = cur_a + 1 - len(lo_a_pos)
    for idx_i, pos in enumerate(lo_a_pos):
        u_a[pos] = base_a + idx_i
    base_b = cur_b + 1 - len(lo_b_pos)
    for idx_i, pos in enumerate(lo_b_pos):
        u_b[pos] = base_b + idx_i

    s0 = 1 - min(x for x in u_a if x is not None)
    a_coords = [int(x) + s0 for x in u_a if x is not None]
    b_coords = [int(y) + s0 for y in u_b if y is not None]
    require(min(a_coords) == 1, "min(a_coords) must equal 1")
    require(min(b_coords) >= max(a_coords) + 4, "two-arc gap violation")
    require(max(b_coords) <= n - 4, "two-arc upper bound violation")

    gadget: List[int] = []
    for t in range(k_b):
        gadget.append(a_coords[t])
        gadget.append(b_coords[t])
    if k_a > k_b:
        gadget.append(a_coords[-1])

    req_x: Set[int] = {0} if w[m_start - 1] == "L" else {max(a_coords) + 1}
    turn_exit = w[m_start + g_len - 2]
    eq_exit = w[m_start + g_len - 1]
    use_mid = (g_len % 2 == 0 and turn_exit == "R") or (g_len % 2 == 1 and turn_exit == "L")
    if use_mid:
        c = max(a_coords) + 2
        d = c + 1 if eq_exit == "L" else c - 1
        if d in req_x:
            c = max(a_coords) + 3
            d = c - 1
    else:
        c = n - 2
        d = n - 1 if eq_exit == "L" else n - 3

    used = set(gadget) | {c, d}
    require(len(used) == g_len + 2 and not (req_x & used), "bridge vertex collision")
    rem_pool = [v for v in range(n) if v not in used and v not in req_x]
    need_x = m_start - len(req_x)
    require(0 <= need_x <= len(rem_pool), "insufficient prefix vertices")
    x_set = req_x | set(rem_pool[:need_x])
    y_set = (set(range(n)) - used - x_set) | {d}
    p_x = peel_subset_zn(n, x_set | {gadget[0]}, gadget[0], flip_code(w[: m_start - 1])[::-1])
    p_y = peel_subset_zn(n, y_set, d, w[m_start + g_len + 1 :])
    return p_x[::-1][:-1] + gadget + [c] + p_y


def constructive_convex_cover_orbits(n: int, w: str) -> List[List[int]]:
    require(len(w) == n - 2, "code length mismatch")
    half = n // 2
    p0 = peel_subset_zn(n, set(range(n)), 0, w)
    orbits = [p0]
    covered = set(path_chords_zn(n, p0))
    missing = sorted(d for d in range(1, half + 1) if d not in covered)
    if not missing:
        return orbits

    for d in [x for x in missing if x < 48]:
        if d not in covered:
            pd = single_edge_cover_zn(n, w, d)
            orbits.append(pd)
            covered.update(path_chords_zn(n, pd))

    lo = 48
    while lo <= half:
        width = max(16, lo // 2)
        hi = min(half, lo + width - 1)
        band_miss = [d for d in range(lo, hi + 1) if d not in covered]
        if band_miss:
            if len(band_miss) <= 20:
                for d in band_miss:
                    if d not in covered:
                        pd = single_edge_cover_zn(n, w, d)
                        orbits.append(pd)
                        covered.update(path_chords_zn(n, pd))
            else:
                buckets: Dict[Tuple[int, str], List[int]] = {
                    (0, "L"): [],
                    (0, "R"): [],
                    (1, "L"): [],
                    (1, "R"): [],
                }
                for d in range(max(2, lo), min(len(w), hi + 1)):
                    b = d - 2
                    if b + 1 < len(w) and w[b] == w[b + 1]:
                        buckets[(b % 2, w[b])].append(b)
                best_key = max(buckets.keys(), key=lambda k: len(buckets[k]))
                b_list = buckets[best_key]
                _, ch_win = best_key
                w_work = w if ch_win == "L" else flip_code(w)
                m_start = b_list[0] + 2
                g_len = b_list[-1] - m_start + 1
                k_b = g_len // 2
                cap = sum(
                    1
                    for t in range(k_b - 1)
                    if w_work[m_start + 2 * t] == "L" and w_work[m_start + 2 * t + 1] == "L"
                )
                require(cap >= 1, "expected positive LL capacity")
                rem_targets = sorted((d for d in band_miss if d not in covered), reverse=True)
                while rem_targets:
                    batch = rem_targets[:cap]
                    p_work = build_bipartite_ll_path(n, w_work, m_start, g_len, batch)
                    p_final = p_work if ch_win == "L" else [(-x) % n for x in p_work]
                    orbits.append(p_final)
                    covered.update(path_chords_zn(n, p_final))
                    rem_targets = sorted((d for d in band_miss if d not in covered), reverse=True)
        lo = hi + 1
    return orbits


def verify_suite_7_convex_covering() -> Dict[str, object]:
    rainbow_rows: List[Dict[str, int]] = []
    total_codes_checked = 0
    for n in range(3, 13):
        row = check_convex_rainbow_n(n)
        rainbow_rows.append(row)
        total_codes_checked += row["total_codes"]
    require(
        total_codes_checked == 2046,
        f"expected 2046 total codes across 3<=n<=12, got {total_codes_checked}",
    )

    lcg = IntLCG(20261213)
    dyadic_runs: List[Dict[str, object]] = []
    for n_big in (80, 160):
        m_code = n_big - 2
        sq = math.isqrt(n_big)
        flip_state = 0
        sparse_sym: List[str] = []
        flip_set = {k * sq for k in range(1, n_big // sq)} | {
            n_big - k * sq for k in range(1, n_big // sq)
        }
        for idx_i in range(m_code):
            if (idx_i + 1) in flip_set:
                flip_state ^= 1
            sparse_sym.append("L" if (idx_i + flip_state) % 2 == 0 else "R")

        families = {
            "all_left": "L" * m_code,
            "zigzag": "".join("L" if i % 2 == 0 else "R" for i in range(m_code)),
            "single_switch": ("L" * (m_code // 2)) + ("R" * (m_code - (m_code // 2))),
            "period_3_LLR": "".join("LLR"[i % 3] for i in range(m_code)),
            "period_4_LLRR": "".join("LLRR"[i % 4] for i in range(m_code)),
            "sparse_symmetric_sqrt": "".join(sparse_sym),
            "lcg_uniform": "".join("L" if lcg.next_mod(2) == 0 else "R" for _ in range(m_code)),
            "lcg_biased_85L": "".join(
                "L" if lcg.next_mod(100) < 85 else "R" for _ in range(m_code)
            ),
        }
        for fname, w_test in families.items():
            orbs = constructive_convex_cover_orbits(n_big, w_test)
            require(
                verify_convex_orbit_cover(n_big, w_test, orbs),
                f"dyadic convex cover failed at n={n_big}, family={fname}",
            )
            dyadic_runs.append(
                {
                    "n": n_big,
                    "family": fname,
                    "orbits": len(orbs),
                    "total_paths": len(orbs) * n_big,
                    "edges_in_K_n": (n_big * (n_big - 1)) // 2,
                }
            )

    return {
        "rainbow_n_range": [3, 12],
        "open_rainbow_n_min": 13,
        "rainbow_total_codes_verified": total_codes_checked,
        "rainbow_failures": 0,
        "rainbow_by_n": rainbow_rows,
        "python_half_octave_stress_note": (
            "Finite stress tests of the Python greedy half-octave heuristic on 8 code families; "
            "bands and greedy batching differ from Lean's quarter-octave convexOrbitCover_log proof."
        ),
        "python_half_octave_stress_runs": dyadic_runs,
    }


def main() -> None:
    t0_ns = time.perf_counter_ns()

    ots_by_m: Dict[int, List[List[Tuple[int, int]]]] = {
        3: collect_canonical_order_types(3, 1, 103),
        4: collect_canonical_order_types(4, 2, 104),
        5: collect_canonical_order_types(5, 3, 105),
        6: collect_canonical_order_types(6, 16, 106),
    }

    s1 = verify_suite_1_negative_controls()
    s2 = verify_suite_2_parabola_and_cyclic()
    s3 = verify_suite_3_single_switch()
    s4 = verify_suite_4_classifications_and_obstructions(ots_by_m[6])
    s5 = verify_suite_5_walsh_fourier(ots_by_m)
    s6 = verify_suite_6_block_bounds(ots_by_m)
    s7 = verify_suite_7_convex_covering()

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    max_ms = int(os.environ.get("VERIFY_MAX_MS", "8000"))
    require(elapsed_ms < max_ms, f"runtime {elapsed_ms} ms exceeded VERIFY_MAX_MS={max_ms} ms limit")

    report = {
        "status": "PASS",
        "target": "arXiv:2612.11185v1 (Turning Codes of Spanning Paths in Point Sets)",
        "arithmetic": "exact_integer_only",
        "elapsed_ms": elapsed_ms,
        "max_ms_cutoff": max_ms,
        "timing_note": (
            "elapsed_ms records one reference run; set VERIFY_MAX_MS to raise the machine-dependent "
            "wall-clock guard on slower hardware."
        ),
        "suite_1_negative_controls": s1,
        "suite_2_parabola_and_cyclic": s2,
        "suite_3_single_switch_decompositions": s3,
        "suite_4_classifications_and_obstructions": s4,
        "suite_5_walsh_fourier_symmetry": s5,
        "suite_6_universal_block_bounds": s6,
        "suite_7_convex_coverings": s7,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: all 7 exact-integer verification suites succeeded in {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
