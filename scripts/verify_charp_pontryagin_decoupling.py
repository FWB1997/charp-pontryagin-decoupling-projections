#!/usr/bin/env python3
"""
Deterministic Dual-Litmus Finite-Ring Verification Suite (C1-C10)
for:
  Pontryagin Dual Frobenius Shears, l^2-Decoupling Collapse Classification,
  and Sharp Restricted Projections over Positive-Characteristic Local Fields F_q((t))^d.

Requirements: Python 3.10+ and NumPy (exact arithmetic in R_M = F_q[t]/(t^M)
plus exact IEEE 754 finite-abelian DFT / Walsh-Hadamard transform; zero random sampling).
"""

import itertools
import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# Exact arithmetic over finite fields F_q (prime F_p and quadratic F_{p^2})
# and truncated polynomial rings R_M = F_q[t]/(t^M).
# ---------------------------------------------------------------------------

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.f = 1
        self.q = p
        self.elems = list(range(p))

    def zero(self):
        return 0

    def one(self):
        return 1

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def trace(self, a) -> int:
        return a % self.p

    def frob_inv(self, a, k: int):
        # On F_p, x^{p^{-k}} = x
        return a % self.p

    def to_fp_coords(self, a):
        return (a % self.p,)


class QuadExtField:
    """F_{p^2} = F_p[u]/(u^2 - c1*u - c0) represented as pairs (a0, a1) = a0 + a1*u."""

    def __init__(self, p: int, c0: int, c1: int):
        self.p = p
        self.f = 2
        self.q = p * p
        self.c0 = c0 % p
        self.c1 = c1 % p
        self.elems = [(a0, a1) for a0 in range(p) for a1 in range(p)]
        # Precompute Frobenius x -> x^p and its inverse
        self._frob_map = {}
        for x in self.elems:
            self._frob_map[x] = self.pow(x, p)
        self._frob_inv_map = {v: k for k, v in self._frob_map.items()}
        assert len(self._frob_inv_map) == self.q

    def zero(self):
        return (0, 0)

    def one(self):
        return (1, 0)

    def add(self, a, b):
        return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def sub(self, a, b):
        return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)

    def mul(self, a, b):
        # (a0 + a1 u)(b0 + b1 u) = (a0 b0 + a1 b1 c0) + (a0 b1 + a1 b0 + a1 b1 c1) u
        p = self.p
        x0 = (a[0] * b[0] + a[1] * b[1] * self.c0) % p
        x1 = (a[0] * b[1] + a[1] * b[0] + a[1] * b[1] * self.c1) % p
        return (x0, x1)

    def pow(self, a, e: int):
        res = self.one()
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def trace(self, a) -> int:
        # Tr_{F_{p^2}/F_p}(a) = a + a^p (first coordinate, since second is 0)
        s = self.add(a, self._frob_map[a])
        assert s[1] == 0
        return s[0]

    def frob_inv(self, a, k: int):
        cur = a
        for _ in range(k % self.f):
            cur = self._frob_inv_map[cur]
        return cur

    def to_fp_coords(self, a):
        return a


def poly_add(a, b, F):
    return tuple(F.add(x, y) for x, y in zip(a, b))


def poly_sub(a, b, F):
    return tuple(F.sub(x, y) for x, y in zip(a, b))


def poly_mul(a, b, F, M: int):
    z = F.zero()
    res = [z] * M
    for i in range(M):
        if a[i] != z:
            for j in range(M - i):
                if b[j] != z:
                    res[i + j] = F.add(res[i + j], F.mul(a[i], b[j]))
    return tuple(res)


def poly_pow(a, e: int, F, M: int):
    res = [F.zero()] * M
    res[0] = F.one()
    res = tuple(res)
    base = a
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, F, M)
        base = poly_mul(base, base, F, M)
        e >>= 1
    return res


def poly_const(c, F, M: int):
    res = [F.zero()] * M
    res[0] = c
    return tuple(res)


def all_polys(F, M: int):
    return list(itertools.product(F.elems, repeat=M))


def res_trace_pairing(w, s, F, M: int) -> int:
    """
    w = sum_{i=0}^{M-1} w[i] t^{-1-i} in t^{-M} O_K / O_K,
    s = sum_{i=0}^{M-1} s[i] t^i in O_K / (t^M).
    Res(w * s dt) = sum_{i=0}^{M-1} w[i] * s[i] in F_q.
    Returns Tr_{F_q/F_p}(Res(w * s dt)) in Z/pZ.
    """
    acc = F.zero()
    for i in range(M):
        acc = F.add(acc, F.mul(w[i], s[i]))
    return F.trace(acc)


def dual_frobenius_shear(w, F, k: int, M: int):
    """
    a_k(w) with coefficient of t^{-1-m} equal to (w_{-1 - p^k m})^{p^{-k}}.
    In our indexing w[i] = w_{-1-i}, so a_k(w)[m] = F.frob_inv(w[p^k * m], k).
    """
    pk = F.p ** k
    out = [F.zero()] * M
    for m in range(M):
        idx = pk * m
        if idx < M:
            out[m] = F.frob_inv(w[idx], k)
    return tuple(out)


def valuation_dual(w, F, M: int):
    """Valuation v_t(w) for w = sum_{i=0}^{M-1} w[i] t^{-1-i}; returns None if w = 0."""
    z = F.zero()
    for i in range(M - 1, -1, -1):
        if w[i] != z:
            return -1 - i
    return None


def dft_fp_nd(arr: np.ndarray, p: int) -> np.ndarray:
    """Exact multidimensional DFT on (Z/pZ)^D using fast radix-p tensor contractions."""
    a = arr.astype(np.complex128, copy=True)
    if p == 2:
        # Fast Walsh-Hadamard transform
        for ax in range(a.ndim):
            a0 = a.take(0, axis=ax)
            a1 = a.take(1, axis=ax)
            a = np.stack([a0 + a1, a0 - a1], axis=ax)
        return a
    w = np.exp(2j * np.pi / p)
    mat = np.array([[w ** ((i * j) % p) for j in range(p)] for i in range(p)], dtype=np.complex128)
    for ax in range(a.ndim):
        a = np.tensordot(mat, a, axes=([1], [ax]))
        a = np.moveaxis(a, 0, ax)
    return a


def flat_coords(poly, F):
    """Flatten poly in R_M into F_p-coordinates for exact (Z/pZ)^{f*M} DFT."""
    out = []
    for c in poly:
        out.extend(F.to_fp_coords(c))
    return tuple(out)


def dft_fq_ring(arr: np.ndarray, F, d: int, M: int) -> np.ndarray:
    """
    Exact DFT on (R_M)^d for F = F_p or F_{p^2} with respect to the additive character
    psi(w * s) = exp(2 pi i / p * Tr(Res(w * s dt))).
    Note: since F_q -> (Z/pZ)^f is an F_p-isomorphism and Tr(c * d) is a non-degenerate
    F_p-bilinear form on F_q, the standard (Z/pZ)^{d*f*M} DFT differs from the Tr-pairing
    DFT ONLY by a deterministic invertible linear change of dual coordinates!
    Hence L^r norms over the entire dual group G_M^d are 100% IDENTICAL!
    """
    return dft_fp_nd(arr, F.p)


# ---------------------------------------------------------------------------
# C1: Exact Pontryagin Dual Frobenius Shear & Sharp Valuation Bound
#     (Prime Fields F_2, F_3, F_5 AND Non-Prime Extensions F_4, F_9!)
# ---------------------------------------------------------------------------

def run_c1():
    print("=== C1: Pontryagin Dual Frobenius Shear Identity & Exact Valuation Bound ===")
    # F_4 = F_2[u]/(u^2 + u + 1), c0=1, c1=1; F_9 = F_3[u]/(u^2 + 1), c0=2, c1=0
    F2 = PrimeField(2)
    F3 = PrimeField(3)
    F5 = PrimeField(5)
    F4 = QuadExtField(2, c0=1, c1=1)
    F9 = QuadExtField(3, c0=2, c1=0)

    configs = [
        ("F_2", F2, 1, 6),
        ("F_2", F2, 2, 6),
        ("F_3", F3, 1, 4),
        ("F_5", F5, 1, 3),
        ("F_4 (non-prime, nontrivial Frob^{-1})", F4, 1, 3),
        ("F_9 (non-prime, nontrivial Frob^{-1})", F9, 1, 2),
    ]
    for label, F, k, M in configs:
        polys = all_polys(F, M)
        # Exhaustive up to 64x64 deterministic pairs (or full ring when |R_M| <= 64)
        step = max(1, len(polys) // 64)
        sample = polys[::step][:64]
        checked = 0
        max_val_slack = -999
        sharp_hit = False
        for w in sample:
            aw = dual_frobenius_shear(w, F, k, M)
            vw = valuation_dual(w, F, M)
            vaw = valuation_dual(aw, F, M)
            if vw is not None and vaw is not None:
                bound = math.floor(vw / (F.p ** k))
                assert vaw >= bound, f"Valuation bound violated: {vaw} < {bound}"
                if vaw == bound:
                    sharp_hit = True
                max_val_slack = max(max_val_slack, bound - vaw)
            for s in sample:
                spk = poly_pow(s, F.p ** k, F, M)
                lhs = res_trace_pairing(w, spk, F, M)
                rhs = res_trace_pairing(aw, s, F, M)
                assert lhs == rhs, f"Shear mismatch on {label}"
                checked += 1
        assert sharp_hit, f"Sharp valuation bound never attained on {label}"
        print(f"  [PASS] {label}, k={k}, M={M}: {checked}/{checked} exact character matches (100%), valuation bound v_t(a_k(w)) >= floor(v_t(w)/p^k) verified & sharp")


# ---------------------------------------------------------------------------
# C2: Moment Curve Collapse (p <= d) vs Stability (p > d)
# ---------------------------------------------------------------------------

def moment_curve_decoupling_ratio(p: int, d: int, N: int, r: int):
    F = PrimeField(p)
    M = d * N
    polys = all_polys(F, M)
    shape = (p,) * (d * M)
    A = np.zeros(shape, dtype=np.float64)
    for s in polys:
        coords = ()
        cur = s
        for j in range(1, d + 1):
            if j == 1:
                cur = s
            else:
                cur = poly_mul(cur, s, F, M)
            coords = coords + cur
        A[coords] += 1.0
    E_all = dft_fp_nd(A, p) / (p ** M)
    lhs = float((np.sum(np.abs(E_all) ** r)) ** (1.0 / r))

    # Caps theta = s0 + t^N O_K
    cap_norms = []
    for s0 in all_polys(F, N):
        Ac = np.zeros(shape, dtype=np.float64)
        for s in polys:
            if s[:N] != s0:
                continue
            coords = ()
            cur = s
            for j in range(1, d + 1):
                if j == 1:
                    cur = s
                else:
                    cur = poly_mul(cur, s, F, M)
                coords = coords + cur
            Ac[coords] += 1.0
        Ec = dft_fp_nd(Ac, p) / (p ** M)
        cap_norms.append(float((np.sum(np.abs(Ec) ** r)) ** (1.0 / r)))
    # Check exact cap-invariance!
    cap_spread = max(cap_norms) - min(cap_norms)
    rhs = math.sqrt(sum(v * v for v in cap_norms))
    return lhs / rhs, cap_spread


def run_c2():
    print("\n=== C2: Moment Curve p <= d Collapse vs p > d Stability (Exact Multidimensional DFT) ===")
    # Negative/collapse cases p <= d
    cases = [
        (2, 2, 1, 6),
        (2, 2, 2, 6),
        (2, 2, 3, 6),
        (2, 3, 1, 12),
        (2, 4, 1, 20),
        (3, 3, 1, 12),
    ]
    for p, d, N, r in cases:
        k = d // p
        s_kill = p * k * (k + 1) // 2
        pred_exp = s_kill / (d * (d + 1))
        pred_lb = (p ** N) ** pred_exp
        ratio, spread = moment_curve_decoupling_ratio(p, d, N, r)
        assert ratio >= pred_lb - 1e-11, f"Ratio {ratio} < lower bound {pred_lb}"
        assert spread < 1e-11, f"Cap invariance failed: spread={spread}"
        print(
            f"  [PASS COLLAPSE] p={p}, d={d}, N={N}, r={r}: "
            f"ratio={ratio:.6f} >= exact const-1 bound delta^(-{s_kill}/{d*(d+1)})={pred_lb:.6f} "
            f"(cap spread={spread:.2e})"
        )

    # Positive control p > d:
    # (a) p=3, d=2 (parabola) at N=1,2 (r=6): ratio stays bounded ~ 1 (vs p=2 blowup 2^{N/3})
    for N in [1, 2]:
        ratio_pos, spread_pos = moment_curve_decoupling_ratio(3, 2, N, 6)
        assert ratio_pos < 1.15, f"Unexpected growth for p=3, d=2, N={N}: {ratio_pos}"
        print(f"  [PASS POSITIVE] p=3 > d=2, N={N}, r=6: ratio={ratio_pos:.6f} (stable near 1; cap spread={spread_pos:.2e})")

    # (b) p=5 > d=3 (cubic moment curve) at N=1, r=12 (125^3 grid? Wait: check 5^(3*1) = 125^3 = 1.95M!
    # We compute E_all and one cap theta_0 directly; for p=5, d=3, N=1, all 5 caps are exact affine images of theta_0!)
    # Even better: compute ALL 5 caps explicitly on 5^9 = 1,953,125 grid!
    ratio_p5, spread_p5 = moment_curve_decoupling_ratio(5, 3, 1, 12)
    assert ratio_p5 < 1.05, f"Unexpected growth for p=5, d=3, N=1: {ratio_p5}"
    print(f"  [PASS POSITIVE] p=5 > d=3, N=1, r=12: ratio={ratio_p5:.6f} (zero collapse vs p=3 blowup 1.316074; cap spread={spread_p5:.2e})")


# ---------------------------------------------------------------------------
# C3: Char-2 Strictly Anisotropic Artin-Schreier Paraboloid vs Hyperbolic Saddle
#     Exact L^r(B_R^3) Isometry, R^{1/8} & R^{1/4} Blow-ups, and Odd-Char Contrast
# ---------------------------------------------------------------------------

def run_c3():
    print("\n=== C3: Char-2 Anisotropic Paraboloid = Saddle Exact L^r Isometry & 4-Regime Contrast ===")
    # 3a: Exhaustive strict anisotropy check for Q(x,y) = x^2 + xy + alpha*y^2
    # over BOTH F_2[t]/(t^4) (alpha=1) AND F_4[t]/(t^2) (alpha = u with Tr_{F_4/F_2}(u) = 1)!
    F2 = PrimeField(2)
    F4 = QuadExtField(2, c0=1, c1=1)  # u^2 + u + 1 = 0, Tr(u) = u + u^2 = 1!
    for label, F, alpha_c, M in [("F_2[t]/(t^4)", F2, 1, 4), ("F_4[t]/(t^2)", F4, (0, 1), 2)]:
        assert F.trace(alpha_c) == 1
        alpha_p = poly_const(alpha_c, F, M)
        polys = all_polys(F, M)
        z = tuple(F.zero() for _ in range(M))
        iso_hits = 0
        for x in polys:
            for y in polys:
                if x == z and y == z:
                    continue
                # Check |Q(x,y)| = max(|x|, |y|)^2 via exact valuation!
                vx = min((i for i, c in enumerate(x) if c != F.zero()), default=M)
                vy = min((i for i, c in enumerate(y) if c != F.zero()), default=M)
                qxy = poly_add(
                    poly_add(poly_mul(x, x, F, M), poly_mul(x, y, F, M), F),
                    poly_mul(alpha_p, poly_mul(y, y, F, M), F, M),
                    F,
                )
                vq = min((i for i, c in enumerate(qxy) if c != F.zero()), default=M)
                expected_vq = min(M, 2 * min(vx, vy))
                assert vq == expected_vq, f"Anisotropy failed on {label}: {vq} != {expected_vq}"
                if qxy == z and expected_vq < M:
                    iso_hits += 1
        assert iso_hits == 0
        print(f"  [PASS ANISOTROPY] {label}: exact ultrametric norm |Q(x,y)| = max(|x|,|y|)^2 verified exhaustively (0 isotropic vectors)")

    # 3b: Exact L^r(B_R^3) isometry on F_2[t]/(t^{2N}) (N=1,2) AND F_4[t]/(t^2) (N=1, R=16)
    for label, F, alpha_c, N in [
        ("F_2((t)), N=1 (R=4)", F2, 1, 1),
        ("F_2((t)), N=2 (R=16)", F2, 1, 2),
        ("F_4((t)), N=1 (R=16)", F4, (0, 1), 1),
    ]:
        M = 2 * N
        R = F.q ** M
        alpha_p = poly_const(alpha_c, F, M)
        polys = all_polys(F, M)
        z = tuple(F.zero() for _ in range(M))
        shape = (F.p,) * (3 * F.f * M)

        # Test 3 distinct test functions: flat g=1, line g=1_{y=0}, and deterministic non-uniform weights
        def test_weights(mode, x, y):
            if mode == "flat":
                return 1.0
            if mode == "line":
                return 1.0 if y == z else 0.0
            # Deterministic non-uniform complex weight
            hx = sum((i + 1) * sum(F.to_fp_coords(c)) for i, c in enumerate(x))
            hy = sum((i + 3) * sum(F.to_fp_coords(c)) for i, c in enumerate(y))
            return (1.0 + 0.3 * (hx % 5) - 0.2j * (hy % 3))

        for mode in ["flat", "line", "nonuniform"]:
            A_ell = np.zeros(shape, dtype=np.complex128)
            A_hyp = np.zeros(shape, dtype=np.complex128)
            for x in polys:
                x2 = poly_mul(x, x, F, M)
                for y in polys:
                    w = test_weights(mode, x, y)
                    if w == 0.0:
                        continue
                    xy = poly_mul(x, y, F, M)
                    y2 = poly_mul(y, y, F, M)
                    qxy = poly_add(poly_add(x2, xy, F), poly_mul(alpha_p, y2, F, M), F)
                    A_ell[flat_coords(x, F) + flat_coords(y, F) + flat_coords(qxy, F)] += w
                    A_hyp[flat_coords(x, F) + flat_coords(y, F) + flat_coords(xy, F)] += w
            E_ell = dft_fq_ring(A_ell, F, 3, M) / (F.q ** (2 * M))
            E_hyp = dft_fq_ring(A_hyp, F, 3, M) / (F.q ** (2 * M))
            max_diff = 0.0
            for r in [2, 4, 6]:
                n_ell = float((np.sum(np.abs(E_ell) ** r)) ** (1.0 / r))
                n_hyp = float((np.sum(np.abs(E_hyp) ** r)) ** (1.0 / r))
                max_diff = max(max_diff, abs(n_ell - n_hyp))
            assert max_diff < 1e-12, f"Isometry error {max_diff} on {label} ({mode})"

            if mode == "line":
                # Canonical square caps of side R^{-1/2} = q^{-N}
                cap_norms_ell = []
                for x0 in all_polys(F, N):
                    Ac = np.zeros(shape, dtype=np.complex128)
                    for x in polys:
                        if x[:N] != x0:
                            continue
                        x2 = poly_mul(x, x, F, M)
                        Ac[flat_coords(x, F) + flat_coords(z, F) + flat_coords(x2, F)] += 1.0
                    Ec = dft_fq_ring(Ac, F, 3, M) / (F.q ** (2 * M))
                    cap_norms_ell.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
                l2_rhs = math.sqrt(sum(v * v for v in cap_norms_ell))
                l4_rhs = (sum(v ** 4 for v in cap_norms_ell)) ** 0.25
                lhs4 = float((np.sum(np.abs(E_ell) ** 4)) ** 0.25)
                ratio_l2 = lhs4 / l2_rhs
                ratio_l4 = lhs4 / l4_rhs
                # Also small caps of side R^{-1} = q^{-2N} (points along y=0)
                small_cap_norm = (1.0 / (F.q ** (2 * M))) * ((F.q ** (3 * M)) ** 0.25)
                l2_small_rhs = math.sqrt(F.q ** M) * small_cap_norm
                ratio_small_l2 = lhs4 / l2_small_rhs
                assert abs(ratio_l2 - R ** 0.125) < 1e-11
                assert abs(ratio_l4 - R ** 0.25) < 1e-11
                assert abs(ratio_small_l2 - R ** 0.25) < 1e-11
                print(
                    f"  [PASS ISOMETRY+BLOWUP] {label}: L2,L4,L6 diff={max_diff:.2e}; "
                    f"canon l2L4={ratio_l2:.6f} (R^1/8={R**0.125:.6f}), "
                    f"l4L4={ratio_l4:.6f} (R^1/4={R**0.25:.6f}), "
                    f"small-cap l2L4={ratio_small_l2:.6f} (R^1/4={R**0.25:.6f})"
                )

    # 3c: Contrast with additive char-2 paraboloid z = x^2 + y^2 (R^{1/4} collapse)
    #     and odd-char strictly anisotropic F_3((t)) paraboloid z = x^2 + y^2 (NO collapse!)
    # Char-2 additive z = x^2 + y^2 at N=2 (R=16):
    M = 4
    polys2 = all_polys(F2, M)
    shape2 = (2,) * (3 * M)
    A_add = np.zeros(shape2, dtype=np.float64)
    for x in polys2:
        x2 = poly_mul(x, x, F2, M)
        for y in polys2:
            y2 = poly_mul(y, y, F2, M)
            A_add[x + y + poly_add(x2, y2, F2)] += 1.0
    E_add = dft_fp_nd(A_add, 2) / (2 ** (2 * M))
    lhs_add = float((np.sum(np.abs(E_add) ** 4)) ** 0.25)
    cap_add = []
    for x0 in all_polys(F2, 2):
        for y0 in all_polys(F2, 2):
            Ac = np.zeros(shape2, dtype=np.float64)
            for x in polys2:
                if x[:2] != x0:
                    continue
                x2 = poly_mul(x, x, F2, M)
                for y in polys2:
                    if y[:2] != y0:
                        continue
                    y2 = poly_mul(y, y, F2, M)
                    Ac[x + y + poly_add(x2, y2, F2)] += 1.0
            Ec = dft_fp_nd(Ac, 2) / (2 ** (2 * M))
            cap_add.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
    ratio_add = lhs_add / math.sqrt(sum(v * v for v in cap_add))
    assert abs(ratio_add - 16 ** 0.25) < 1e-11
    print(f"  [PASS CONTRAST ADDITIVE] F_2((t)) z=x^2+y^2, R=16: canon l2L4={ratio_add:.6f} == R^(1/4)=2.000000")

    # Odd-char strictly anisotropic F_3((t)) z = x^2 + y^2 at N=1 (R=9), line test g=1_{y=0}
    F3 = PrimeField(3)
    M3 = 2
    polys3 = all_polys(F3, M3)
    z3 = (0, 0)
    shape3 = (3,) * (3 * M3)
    A3 = np.zeros(shape3, dtype=np.float64)
    for x in polys3:
        x2 = poly_mul(x, x, F3, M3)
        A3[x + z3 + x2] += 1.0
    E3 = dft_fp_nd(A3, 3) / (3 ** (2 * M3))
    lhs3 = float((np.sum(np.abs(E3) ** 4)) ** 0.25)
    cap3 = []
    for x0 in all_polys(F3, 1):
        Ac = np.zeros(shape3, dtype=np.float64)
        for x in polys3:
            if x[:1] != x0:
                continue
            x2 = poly_mul(x, x, F3, M3)
            Ac[x + z3 + x2] += 1.0
        Ec = dft_fp_nd(Ac, 3) / (3 ** (2 * M3))
        cap3.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
    ratio3 = lhs3 / math.sqrt(sum(v * v for v in cap3))
    assert ratio3 < 1.05, f"Odd-char anisotropic paraboloid collapsed: {ratio3}"
    print(f"  [PASS CONTRAST ODD-ANISO] F_3((t)) z=x^2+y^2 (R=9, line test): canon l2L4={ratio3:.6f} (vs R^(1/8)={9**0.125:.6f}, ZERO collapse)")

    # 3d: General (n, k) Char-2 Quadratic Hypersurface Classification: n=3, k=1
    # Q(x1,x2,x3) = x1^2 + x1*x2 + x2^2 + x3^2 vs split saddle x1*x2 on F_2[t]/(t^2) (N=1, R=4, 4^4=256 grid!)
    M_nk = 2
    R_nk = 4
    polys_nk = all_polys(F2, M_nk)
    z_nk = (0, 0)
    shape_nk = (2,) * (4 * M_nk)
    A_q3 = np.zeros(shape_nk, dtype=np.float64)
    A_s3 = np.zeros(shape_nk, dtype=np.float64)
    for x1 in polys_nk:
        x1_2 = poly_mul(x1, x1, F2, M_nk)
        for x3 in polys_nk:
            x3_2 = poly_mul(x3, x3, F2, M_nk)
            # Flat subspace test g = 1_{x2 = 0 mod t^2} (n - k = 2 flat coordinates: x1, x3!)
            qval = poly_add(x1_2, x3_2, F2)
            A_q3[x1 + z_nk + x3 + qval] += 1.0
            A_s3[x1 + z_nk + x3 + z_nk] += 1.0
    E_q3 = dft_fp_nd(A_q3, 2) / (2 ** (3 * M_nk))
    E_s3 = dft_fp_nd(A_s3, 2) / (2 ** (3 * M_nk))
    diff_nk = max(
        abs(float((np.sum(np.abs(E_q3) ** r)) ** (1.0 / r)) - float((np.sum(np.abs(E_s3) ** r)) ** (1.0 / r)))
        for r in [2, 4, 6]
    )
    assert diff_nk < 1e-12
    # Canonical R^{-1/2} caps along the 2D flat subspace (x1, x3): 2*2 = 4 active caps
    cap_q3 = []
    for c1 in [0, 1]:
        for c3 in [0, 1]:
            Ac = np.zeros(shape_nk, dtype=np.float64)
            for x1 in polys_nk:
                if x1[0] != c1:
                    continue
                x1_2 = poly_mul(x1, x1, F2, M_nk)
                for x3 in polys_nk:
                    if x3[0] != c3:
                        continue
                    x3_2 = poly_mul(x3, x3, F2, M_nk)
                    Ac[x1 + z_nk + x3 + poly_add(x1_2, x3_2, F2)] += 1.0
            Ec = dft_fp_nd(Ac, 2) / (2 ** (3 * M_nk))
            cap_q3.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
    lhs_q3 = float((np.sum(np.abs(E_q3) ** 4)) ** 0.25)
    ratio_q3 = lhs_q3 / math.sqrt(sum(v * v for v in cap_q3))
    exp_q3 = R_nk ** (0.5 * (3 - 1) * (0.5 - 0.25))  # R^{(n-k)/8} = 4^{2/8} = 4^{1/4} = sqrt(2)
    assert abs(ratio_q3 - exp_q3) < 1e-11
    print(
        f"  [PASS GENERAL (n=3,k=1)] F_2((t))^4 Q=x1^2+x1x2+x2^2+x3^2 == saddle x1x2 (L2,L4,L6 diff={diff_nk:.2e}): "
        f"canon l2L4={ratio_q3:.6f} == R^((n-k)/8)={exp_q3:.6f}"
    )

    # 3e: Non-unimodular char-2 quadric Q(x,y) = x^2 + t*x*y + y^2 vs weighted saddle z = t*x*y
    # on F_2[t]/(t^4) (N=2, R=16, a_1=1, m_1 = 2N - a_1 = 3):
    # - Global isometry on arbitrary g = 1_{y in t^3 O_K}: L2, L4, L6 diff == 0
    # - Canonical beta=1/2 (m=2 <= m_1=3): A(2, 1/2, (1)) = 4, ratio = 4^{1/4} = R^{1/8} = 1.414214
    # - Small-cap beta=1 (m=4 > m_1=3): A(2, 1, (1)) = 16 * 2^{4-3} = 32, ratio = 32^{1/4} = 2.378414 > R^{1/4}!
    M_nu = 4
    polys_nu = all_polys(F2, M_nu)
    t_poly = (0, 1, 0, 0)
    shape_nu = (2,) * (3 * M_nu)
    A_qnu = np.zeros(shape_nu, dtype=np.float64)
    A_snu = np.zeros(shape_nu, dtype=np.float64)
    for x in polys_nu:
        x2 = poly_mul(x, x, F2, M_nu)
        for y in polys_nu:
            if y[:3] != (0, 0, 0):
                continue
            y2 = poly_mul(y, y, F2, M_nu)
            txy = poly_mul(t_poly, poly_mul(x, y, F2, M_nu), F2, M_nu)
            qval = poly_add(poly_add(x2, txy, F2), y2, F2)
            A_qnu[x + y + qval] += 1.0
            A_snu[x + y + txy] += 1.0
    E_qnu = dft_fp_nd(A_qnu, 2) / (2 ** (2 * M_nu))
    E_snu = dft_fp_nd(A_snu, 2) / (2 ** (2 * M_nu))
    diff_nu = max(
        abs(float((np.sum(np.abs(E_qnu) ** r)) ** (1.0 / r)) - float((np.sum(np.abs(E_snu) ** r)) ** (1.0 / r)))
        for r in [2, 4, 6]
    )
    assert diff_nu < 1e-12
    lhs_nu = float((np.sum(np.abs(E_qnu) ** 4)) ** 0.25)
    cap_nu_canon = []
    for x0 in all_polys(F2, 2):
        Ac = np.zeros(shape_nu, dtype=np.float64)
        for x in polys_nu:
            if x[:2] != x0:
                continue
            x2 = poly_mul(x, x, F2, M_nu)
            for y in polys_nu:
                if y[:3] != (0, 0, 0):
                    continue
                y2 = poly_mul(y, y, F2, M_nu)
                txy = poly_mul(t_poly, poly_mul(x, y, F2, M_nu), F2, M_nu)
                Ac[x + y + poly_add(poly_add(x2, txy, F2), y2, F2)] += 1.0
        Ec = dft_fp_nd(Ac, 2) / (2 ** (2 * M_nu))
        cap_nu_canon.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
    ratio_nu_canon = lhs_nu / math.sqrt(sum(v * v for v in cap_nu_canon))
    assert abs(ratio_nu_canon - (16 ** 0.125)) < 1e-11
    cap_nu_small = []
    for x in polys_nu:
        x2 = poly_mul(x, x, F2, M_nu)
        for y in [(0, 0, 0, 0), (0, 0, 0, 1)]:
            Ac = np.zeros(shape_nu, dtype=np.float64)
            y2 = poly_mul(y, y, F2, M_nu)
            txy = poly_mul(t_poly, poly_mul(x, y, F2, M_nu), F2, M_nu)
            Ac[x + y + poly_add(poly_add(x2, txy, F2), y2, F2)] += 1.0
            Ec = dft_fp_nd(Ac, 2) / (2 ** (2 * M_nu))
            cap_nu_small.append(float((np.sum(np.abs(Ec) ** 4)) ** 0.25))
    ratio_nu_small = lhs_nu / math.sqrt(sum(v * v for v in cap_nu_small))
    exp_nu_small = 32 ** 0.25
    assert abs(ratio_nu_small - exp_nu_small) < 1e-11
    print(
        f"  [PASS NON-UNIMODULAR (a1=1)] F_2((t)) Q=x^2+txy+y^2 == weighted saddle txy (L2,L4,L6 diff={diff_nu:.2e}): "
        f"canon l2L4={ratio_nu_canon:.6f} == R^(1/8)=1.414214, small-cap l2L4={ratio_nu_small:.6f} == 32^(1/4)={exp_nu_small:.6f}"
    )


# ---------------------------------------------------------------------------
# C4: Universal p=2, d=2 Analytic-Curve Collapse on Non-Additive Curves
#     (s, s^3) and (s, s^3 + s^5): exact constant-1 delta^{-1/9} at r=6!
# ---------------------------------------------------------------------------

def run_c4():
    print("\n=== C4: Universal p=2, d=2 Analytic-Curve Collapse (Non-Additive Curves) ===")
    F2 = PrimeField(2)
    # N = 3*M0, L = 2*M0, R = 2^{2N} = 2^{6*M0}. Take M0 = 1 -> N=3, L=2, M=6 (64x64 = 4096 grid!)
    M0 = 1
    L = 2 * M0
    N = 3 * M0
    M = 2 * N  # 6
    polys = all_polys(F2, M)
    shape = (2,) * (2 * M)

    curves = [
        ("(s, s^3)", lambda s: poly_pow(s, 3, F2, M)),
        ("(s, s^3 + s^5)", lambda s: poly_add(poly_pow(s, 3, F2, M), poly_pow(s, 5, F2, M), F2)),
        ("(s, s^3 + t*s^2 + s^7)", lambda s: poly_add(
            poly_add(poly_pow(s, 3, F2, M), poly_mul((0, 1, 0, 0, 0, 0), poly_pow(s, 2, F2, M), F2, M), F2),
            poly_pow(s, 7, F2, M), F2)),
    ]
    expected = (2 ** M0) ** (1.0 / 3.0)  # delta^{-1/9} = 2^{N/9} = 2^{M0/3}
    for name, phi in curves:
        # Test at non-zero regular point s0 = 1 + t (mod t^2)
        s0_prefix = (1, 1)
        A_I = np.zeros(shape, dtype=np.float64)
        for s in polys:
            if s[:L] != s0_prefix:
                continue
            A_I[s + phi(s)] += 1.0
        E_I = dft_fp_nd(A_I, 2) / (2 ** M)
        lhs6 = float((np.sum(np.abs(E_I) ** 6)) ** (1.0 / 6.0))

        cap_norms = []
        for c2 in [0, 1]:
            Ac = np.zeros(shape, dtype=np.float64)
            for s in polys:
                if s[:N] != s0_prefix + (c2,):
                    continue
                Ac[s + phi(s)] += 1.0
            Ec = dft_fp_nd(Ac, 2) / (2 ** M)
            cap_norms.append(float((np.sum(np.abs(Ec) ** 6)) ** (1.0 / 6.0)))
        rhs6 = math.sqrt(sum(v * v for v in cap_norms))
        ratio = lhs6 / rhs6
        assert abs(ratio - expected) < 1e-11, f"{name} mismatch: {ratio} vs {expected}"
        print(f"  [PASS] Char-2 {name} at s0=1+t (N=3, R=64): l2L6 ratio={ratio:.6f} == delta^(-1/9)={expected:.6f} (EXACT)")

    # Also test D^(1)gamma == 0 edge case: gamma(s) = (s^2, s^4) at N=2, L=1, R=16 (16x16=256 grid)
    M_z = 4
    polys_z = all_polys(F2, M_z)
    shape_z = (2,) * (2 * M_z)
    A_Iz = np.zeros(shape_z, dtype=np.float64)
    for s in polys_z:
        if s[0] != 1:
            continue
        A_Iz[poly_pow(s, 2, F2, M_z) + poly_pow(s, 4, F2, M_z)] += 1.0
    E_Iz = dft_fp_nd(A_Iz, 2) / (2 ** M_z)
    lhs_z = float((np.sum(np.abs(E_Iz) ** 6)) ** (1.0 / 6.0))
    cap_z = []
    for c1 in [0, 1]:
        Ac = np.zeros(shape_z, dtype=np.float64)
        for s in polys_z:
            if s[0] != 1 or s[1] != c1:
                continue
            Ac[poly_pow(s, 2, F2, M_z) + poly_pow(s, 4, F2, M_z)] += 1.0
        Ec = dft_fp_nd(Ac, 2) / (2 ** M_z)
        cap_z.append(float((np.sum(np.abs(Ec) ** 6)) ** (1.0 / 6.0)))
    ratio_z = lhs_z / math.sqrt(sum(v * v for v in cap_z))
    exp_z = 2 ** (1.0 / 3.0)  # delta^{-1/6} = 2^{2/6} = 2^{1/3}
    assert abs(ratio_z - exp_z) < 1e-11
    print(f"  [PASS D^(1)=0] Char-2 (s^2, s^4) at s0=1 (N=2, R=16): l2L6 ratio={ratio_z:.6f} == delta^(-1/6)={exp_z:.6f} (EXACT)")


# ---------------------------------------------------------------------------
# C5: Char-3 Non-Additive (s, s^4) Jet Collapse vs (s, s^2) & Sheared (s, s^2 + s^3)
# ---------------------------------------------------------------------------

def run_c5():
    print("\n=== C5: Char-3 (s, s^4) Jet Collapse vs (s, s^2) Stability & (s, s^2 + s^3) Shear Isometry ===")
    F3 = PrimeField(3)
    N = 2
    L = 1
    M = 2 * N  # 4 -> 81x81 grid
    polys = all_polys(F3, M)
    shape = (3,) * (2 * M)

    def eval_curve_ball(phi, s0_digit):
        A_I = np.zeros(shape, dtype=np.float64)
        for s in polys:
            if s[0] != s0_digit:
                continue
            A_I[s + phi(s)] += 1.0
        E_I = dft_fp_nd(A_I, 3) / (3 ** M)
        lhs6 = float((np.sum(np.abs(E_I) ** 6)) ** (1.0 / 6.0))
        cap_norms = []
        for c1 in range(3):
            Ac = np.zeros(shape, dtype=np.float64)
            for s in polys:
                if s[0] != s0_digit or s[1] != c1:
                    continue
                Ac[s + phi(s)] += 1.0
            Ec = dft_fp_nd(Ac, 3) / (3 ** M)
            cap_norms.append(float((np.sum(np.abs(Ec) ** 6)) ** (1.0 / 6.0)))
        rhs6 = math.sqrt(sum(v * v for v in cap_norms))
        return lhs6, rhs6, lhs6 / rhs6

    # (a) (s, s^4) at s0 = 0, 1, 2 (EVERY basepoint collapses with EXACT const-1 ratio 3^{1/3} = delta^{-1/6}!)
    expected_s4 = 3 ** (1.0 / 3.0)
    for s0 in [0, 1, 2]:
        _, _, r_s4 = eval_curve_ball(lambda s: poly_pow(s, 4, F3, M), s0)
        assert abs(r_s4 - expected_s4) < 1e-11
    print(f"  [PASS COLLAPSE] Char-3 (s, s^4) at ALL s0 in {{0,1,2}} (N=2, R=81): l2L6 ratio={r_s4:.6f} == delta^(-1/6)={expected_s4:.6f}")

    # (b) Positive control (s, s^2) AND Pontryagin-sheared (s, s^2 + s^3) have IDENTICAL L^6 norms!
    lhs_s2, rhs_s2, r_s2 = eval_curve_ball(lambda s: poly_pow(s, 2, F3, M), 1)
    lhs_s23, rhs_s23, r_s23 = eval_curve_ball(
        lambda s: poly_add(poly_pow(s, 2, F3, M), poly_pow(s, 3, F3, M), F3), 1
    )
    assert abs(lhs_s2 - lhs_s23) < 1e-12 and abs(rhs_s2 - rhs_s23) < 1e-12
    assert r_s2 < 1.05
    print(
        f"  [PASS POSITIVE+ISOMETRY] Char-3 (s, s^2) vs (s, s^2 + s^3) at s0=1: "
        f"l2L6={r_s2:.6f} vs {r_s23:.6f} (L6 diff={abs(lhs_s2 - lhs_s23):.2e}, stable near 1)"
    )


# ---------------------------------------------------------------------------
# C6: Char-5 Higher-Prime Frobenius-Module Collapse (s, s^6) vs (s, s^2)
# ---------------------------------------------------------------------------

def run_c6():
    print("\n=== C6: Char-5 Non-Additive (s, s^6) Collapse vs (s, s^2) Stability ===")
    F5 = PrimeField(5)
    # 625x625 exact 2D DFT on R_4^2 (N=2, L=1, R=5^4=625):
    # On I = 1 + t O_K, (1 + t u)^6 - 1 = t u + t^5 u^5 + t^6 u^6 == t u (mod t^4)!
    N = 2
    M = 4
    polys = all_polys(F5, M)
    shape = (5,) * (2 * M)

    for name, deg, expect_collapse in [("(s, s^6)", 6, True), ("(s, s^2)", 2, False)]:
        A_I = np.zeros(shape, dtype=np.float64)
        for s in polys:
            if s[0] != 1:
                continue
            A_I[s + poly_pow(s, deg, F5, M)] += 1.0
        E_I = dft_fp_nd(A_I, 5) / (5 ** M)
        lhs6 = float((np.sum(np.abs(E_I) ** 6)) ** (1.0 / 6.0))
        cap_norms = []
        for c1 in range(5):
            Ac = np.zeros(shape, dtype=np.float64)
            for s in polys:
                if s[0] != 1 or s[1] != c1:
                    continue
                Ac[s + poly_pow(s, deg, F5, M)] += 1.0
            Ec = dft_fp_nd(Ac, 5) / (5 ** M)
            cap_norms.append(float((np.sum(np.abs(Ec) ** 6)) ** (1.0 / 6.0)))
        rhs6 = math.sqrt(sum(v * v for v in cap_norms))
        ratio = lhs6 / rhs6
        if expect_collapse:
            exp_val = 5 ** (1.0 / 3.0)
            assert abs(ratio - exp_val) < 1e-11
            print(f"  [PASS COLLAPSE] Char-5 {name} at s0=1 (N=2, R=625): l2L6 ratio={ratio:.6f} == 5^(1/3)={exp_val:.6f}")
        else:
            assert ratio < 1.05
            print(f"  [PASS POSITIVE] Char-5 {name} at s0=1 (N=2, R=625): l2L6 ratio={ratio:.6f} (stable near 1)")

    # Also verify ACTIVE t^5 u^5 Pontryagin shear on R_6 (s = 1 + t u, u in R_5, x2 = t^{-6}):
    # (1 + t u)^6 - 1 mod t^6 = t u + t^5 u^5, and psi(w * t^5 u^5) == psi(a_1(w * t^5) * u) for ALL u!
    M6 = 6
    w_test = (0, 0, 0, 0, 0, 1)  # t^{-6}
    # w * t^5 = t^{-1} -> a_1(t^{-1}) = t^{-1}!
    # So Res(t^{-6} * (t u + t^5 u^5) dt) = u_4 + u_0^5 = u_4 + u_0 (mod 5) = Res((t^{-5} + t^{-1}) * u dt)!
    ok = 0
    for u in all_polys(F5, 5)[:250]:
        s = (1,) + u
        s6 = poly_pow(s, 6, F5, M6)
        s6_diff = poly_sub(s6, poly_const(1, F5, M6), F5)
        lhs = res_trace_pairing(w_test, s6_diff, F5, M6)
        # Sheared linear dual vector for u: t^{-5} + t^{-1} -> u[4] + u[0] mod 5
        rhs = (u[4] + u[0]) % 5
        assert lhs == rhs
        ok += 1
    print(f"  [PASS ACTIVE SHEAR] Char-5 (1+tu)^6 mod t^6 active t^5 u^5 Pontryagin shear: {ok}/{ok} exact (100%)")


# ---------------------------------------------------------------------------
# C7: Restricted Projections 100% Direction Collapse in K^3
#     (p=2 quadratic cone, p=3 cubic & non-additive (1, theta, theta^4))
#     vs Odd-Char Positive Control
# ---------------------------------------------------------------------------

def run_c7():
    print("\n=== C7: Restricted Projections 100% Direction Collapse vs p >= 3 Non-Degenerate Cone ===")
    # 7a: p=2, Gamma(theta) = (1, theta, theta^2) on R_4^3 (M=4, |R_4|=16, |O_{F_2}|=4)
    F2 = PrimeField(2)
    M = 4
    R4 = all_polys(F2, M)
    OF2 = [x for x in R4 if x[1] == 0 and x[3] == 0]  # F_2[[t^2]]/(t^4), size 4 = q^{M/2}
    z = (0,) * M
    assert len(OF2) == 4

    # Lines: A1 = OF2 x {0} x OF2 (|A1| = 16 = 2^M -> dim 1)
    A1 = [(x1, z, x3) for x1 in OF2 for x3 in OF2]
    max_line_im = 0
    for th in R4:
        th2 = poly_mul(th, th, F2, M)
        im = {poly_add(x1, poly_mul(th2, x3, F2, M), F2) for (x1, _, x3) in A1}
        assert im.issubset(set(OF2))
        max_line_im = max(max_line_im, len(im))
    assert max_line_im == 4  # dim 1/2 < 1 for 100% (16/16) directions!
    print(f"  [PASS COLLAPSE] p=2 lines (1,th,th^2): |A1|=16 (dim 1.0) -> max|rho_th(A1)|={max_line_im} (dim 0.5) for 16/16 (100%) directions")

    # Planes: A2 = OF2 x R4 x OF2 (|A2| = 4*16*4 = 256 = 2^{2M} -> dim 2)
    A2 = [(x1, x2, x3) for x1 in OF2 for x2 in R4 for x3 in OF2]
    max_plane_im = 0
    for th in R4:
        th2 = poly_mul(th, th, F2, M)
        im = {
            (poly_sub(x2, poly_mul(th, x1, F2, M), F2), poly_sub(x3, poly_mul(th2, x1, F2, M), F2))
            for (x1, x2, x3) in A2
        }
        max_plane_im = max(max_plane_im, len(im))
    assert max_plane_im == 16 * 4  # 64 = 2^{1.5 M} -> dim 1.5 < 2.0 for 100% directions!
    print(f"  [PASS COLLAPSE] p=2 planes (1,th,th^2): |A2|=256 (dim 2.0) -> max|pi_th(A2)|={max_plane_im} (dim 1.5) for 16/16 (100%) directions")

    # 7b: p=3 on R_3^3 (M=3, |R_3|=27, |O_{F_3}| = 3 = 3^{M/3})
    F3 = PrimeField(3)
    M3 = 3
    R3 = all_polys(F3, M3)
    OF3 = [x for x in R3 if x[1] == 0 and x[2] == 0]  # F_3[[t^3]]/(t^3), size 3
    z3 = (0, 0, 0)

    # Cubic curve (1, theta, theta^3): A_cub = OF3 x {0} x OF3 (|A|=9 -> dim 2/3)
    A_cub = [(x1, z3, x3) for x1 in OF3 for x3 in OF3]
    max_cub = max(
        len({poly_add(x1, poly_mul(poly_pow(th, 3, F3, M3), x3, F3, M3), F3) for (x1, _, x3) in A_cub})
        for th in R3
    )
    assert max_cub == 3  # dim 1/3 < 2/3 for 27/27 (100%) directions!
    print(f"  [PASS COLLAPSE] p=3 cubic lines (1,th,th^3): |A|=9 (dim 2/3) -> max|rho_th(A)|={max_cub} (dim 1/3) for 27/27 (100%) directions")

    # Non-additive curve (1, theta, theta^4) in p=3:
    # Lines: A_na1 = {0} x OF3 x OF3 (|A|=9, dim 2/3) -> dim 1/3 for 27/27 (100%) directions!
    A_na1 = [(z3, x2, x3) for x2 in OF3 for x3 in OF3]
    max_na1 = max(
        len({
            poly_add(poly_mul(th, x2, F3, M3), poly_mul(poly_pow(th, 4, F3, M3), x3, F3, M3), F3)
            for (_, x2, x3) in A_na1
        })
        for th in R3
    )
    assert max_na1 == 3
    print(f"  [PASS COLLAPSE] p=3 non-additive lines (1,th,th^4): |A|=9 (dim 2/3) -> max|rho_th(A)|={max_na1} (dim 1/3) for 27/27 (100%) directions")

    # Planes for (1, theta, theta^4) in p=3: A_na2 = R3 x OF3 x OF3 (|A|=243, dim 5/3) -> |im| <= 81 (dim 4/3) for 27/27 (100%) directions!
    A_na2 = [(x1, x2, x3) for x1 in R3 for x2 in OF3 for x3 in OF3]
    max_na2 = max(
        len({
            (poly_sub(x2, poly_mul(th, x1, F3, M3), F3), poly_sub(x3, poly_mul(poly_pow(th, 4, F3, M3), x1, F3, M3), F3))
            for (x1, x2, x3) in A_na2
        })
        for th in R3
    )
    assert max_na2 == 81  # 27 * 3 = 3^{4/3 * 3} < 243 = 3^{5/3 * 3}!
    print(f"  [PASS COLLAPSE] p=3 non-additive planes (1,th,th^4): |A|=243 (dim 5/3) -> max|pi_th(A)|={max_na2} (dim 4/3) for 27/27 (100%) directions")

    # Positive contrast: p=3 on NON-DEGENERATE (1, theta, theta^2) with the SAME set A_na1 = {0} x OF3 x OF3 (|A|=9)
    # and A_cub = OF3 x {0} x OF3 (|A|=9)!
    full_line_dirs = sum(
        1 for th in R3
        if len({poly_add(x1, poly_mul(poly_pow(th, 2, F3, M3), x3, F3, M3), F3) for (x1, _, x3) in A_cub}) == 9
    )
    # Wait: for A_cub = OF3 x {0} x OF3, x1 + th^2 x3 has size 9 whenever th^2 not in OF3 (i.e. th^2 has t or t^2 term)!
    # Over R_3, th = c0 + c1 t + c2 t^2 => th^2 = c0^2 + 2 c0 c1 t + (c1^2 + 2 c0 c2) t^2.
    # It lies in OF3 iff c0 c1 = 0 AND c1^2 + 2 c0 c2 = 0 -> (c0=0, c1=0: 3 elems) or (c1=0, c2=0: 3 elems) -> 5/27 bad, 22/27 FULL!
    assert full_line_dirs == 22
    print(f"  [PASS POSITIVE] p=3 non-degenerate (1,th,th^2) on SAME A_cub (|A|=9): {full_line_dirs}/27 (81.5%) directions achieve FULL image |rho_th(A)|=9 (0% in p=2!)")


# ---------------------------------------------------------------------------
# C8: Exact Sharpness of Theorem C.2 on A = O_F^3 (F = F_q((t^2))) in p=3, 5
# ---------------------------------------------------------------------------

def run_c8():
    print("\n=== C8: Exact Pointwise Sharpness of Theorem 1.4(b) on Subfield Cube O_F^3 (p=3, 5) ===")
    for p, M in [(3, 4), (5, 2)]:
        F = PrimeField(p)
        Rm = all_polys(F, M)
        OF = [x for x in Rm if all(x[i] == 0 for i in range(1, M, 2))]  # F_p[[t^2]]/(t^M), size p^{M/2}
        A = [(x1, x2, x3) for x1 in OF for x2 in OF for x3 in OF]
        # dim A = 3/2, |OF| = p^{M/2} (dim 1/2)
        exc_line = 0
        exc_plane = 0
        full_line = 0
        for th in Rm:
            th2 = poly_mul(th, th, F, M)
            line_im = {poly_add(poly_add(x1, poly_mul(th, x2, F, M), F), poly_mul(th2, x3, F, M), F) for (x1, x2, x3) in A}
            plane_im = {(poly_sub(x2, poly_mul(th, x1, F, M), F), poly_sub(x3, poly_mul(th2, x1, F, M), F)) for (x1, x2, x3) in A}
            if len(line_im) <= len(OF):
                exc_line += 1
            if len(line_im) == p ** M:
                full_line += 1
            if len(plane_im) <= len(OF) ** 2:
                exc_plane += 1
        assert exc_line == len(OF) and exc_plane == len(OF)
        print(
            f"  [PASS SHARP] p={p}, M={M}: |A|={len(A)} (alpha=1.5), "
            f"|E_line(u=0.5+eps)|={exc_line} == |O_F|={len(OF)} (limiting tau=0.5 == 1+(0.5-1.5)/2), "
            f"|E_plane(u=1.0+eps)|={exc_plane} == |O_F|={len(OF)} (limiting tau=0.5 == 1+1.0-1.5), "
            f"full-line dirs={full_line}/{len(Rm)}"
        )


# ---------------------------------------------------------------------------
# C9: Exact Constant-1 Ultrametric 3D High-Low Decomposition on R_M^3 (p=3)
# ---------------------------------------------------------------------------

def run_c9():
    print("\n=== C9: Finite-Ring Sanity Check — 3D Ultrametric High-Low Algebraic Identity on R_2^3 (p=3) ===")
    F3 = PrimeField(3)
    M = 2  # R_2^3 has 9^3 = 729 points
    K_cut = 1  # low frequencies: |xi| <= 3^{M - K_cut} = 3^1 (i.e. xi[1] = 0 mod t^1)
    Rm = all_polys(F3, M)
    shape = (3,) * (3 * M)

    # Build sum of slab indicators f = sum_{theta in Theta} 1_{S_theta}
    # For each theta in Rm, take 2 slabs x . Gamma(theta) in {0, t} (mod t^2)
    f = np.zeros(shape, dtype=np.float64)
    for th in Rm:
        th2 = poly_mul(th, th, F3, M)
        for x1 in Rm:
            for x2 in Rm:
                for x3 in Rm:
                    val = poly_add(poly_add(x1, poly_mul(th, x2, F3, M), F3), poly_mul(th2, x3, F3, M), F3)
                    if val in [(0, 0), (0, 1)]:
                        f[x1 + x2 + x3] += 1.0

    # Exact 3D DFT and sharp indicator high-low cutoff (ZERO Schwartz tails!)
    fhat = dft_fp_nd(f, 3)
    # Low frequencies: dual vectors xi = (xi1, xi2, xi3) with xi_j[1] == 0 for all j=1,2,3
    low_mask = np.zeros(shape, dtype=bool)
    for idx in itertools.product(range(3), repeat=3 * M):
        if idx[1] == 0 and idx[3] == 0 and idx[5] == 0:
            low_mask[idx] = True
    fhat_low = np.where(low_mask, fhat, 0.0)
    fhat_high = np.where(~low_mask, fhat, 0.0)

    # Verify exact Parseval & exact high-low L^2 orthogonality (constant 1!)
    Ntot = 3 ** (3 * M)
    l2_space = float(np.sum(np.abs(f) ** 2))
    l2_freq = float(np.sum(np.abs(fhat) ** 2)) / Ntot
    l2_hl = float(np.sum(np.abs(fhat_low) ** 2) + np.sum(np.abs(fhat_high) ** 2)) / Ntot
    err_parseval = abs(l2_space - l2_freq)
    err_hl = abs(l2_space - l2_hl)
    assert err_parseval < 1e-10 and err_hl < 1e-10

    # Verify exact spatial reconstruction f = f_low + f_high where f_low is exact local average on t^1-balls!
    # Inverse DFT on (Z/3Z)^D: conjugate DFT / Ntot
    f_low = np.conj(dft_fp_nd(np.conj(fhat_low), 3)) / Ntot
    f_high = np.conj(dft_fp_nd(np.conj(fhat_high), 3)) / Ntot
    recon_err = float(np.max(np.abs(f - (f_low + f_high))))
    assert recon_err < 1e-12
    # Check f_low is EXACTLY constant on every t^1-coset (ball of radius 3^{-1})!
    coset_err = 0.0
    for c10, c20, c30 in itertools.product(range(3), repeat=3):
        vals = [f_low[(c10, c11, c20, c21, c30, c31)].real for c11, c21, c31 in itertools.product(range(3), repeat=3)]
        coset_err = max(coset_err, max(vals) - min(vals))
    assert coset_err < 1e-12
    print(
        f"  [PASS] 3D ultrametric high-low on R_2^3: Parseval err={err_parseval:.2e}, "
        f"HL orth err={err_hl:.2e}, recon err={recon_err:.2e}, ball-constancy err={coset_err:.2e}"
    )


# ---------------------------------------------------------------------------
# C10: Exact Algebraic Elementary-Baseline Comparison Audit (Kaufman & Parseval)
# ---------------------------------------------------------------------------

def run_c10():
    print("\n=== C10: Algebraic Elementary-Baseline Region Audit (Kaufman & Falconer-Mattila vs Theorem 1.4) ===")
    # Dense rational grid in (s, u) checking exact strict-beat regions
    plane_beats = 0
    plane_tested = 0
    line_uncond_beats = 0
    line_uncond_tested = 0
    line_beats = 0
    line_tested = 0
    subhalf_honest_check = True

    for si in range(1, 300):
        s = si / 100.0
        # Planes (unconditional): u in (0, min(s, 2))
        for ui in range(1, min(si, 200)):
            u = ui / 100.0
            kauf_p = min(u, 1.0)
            fm_p = min(1.0, max(0.0, 2.0 * (1.0 + u - s)))
            elem_p = min(kauf_p, fm_p)
            thm_p = max(0.0, 1.0 + u - s)
            # Claimed strict-beat region: s > 1 and s - 1 < u < min(s, 2)
            if s > 1.0 + 1e-9 and s - 1.0 + 1e-9 < u < min(s, 2.0) - 1e-9:
                plane_tested += 1
                assert thm_p < elem_p - 1e-9, f"Plane beat failed at s={s}, u={u}: {thm_p} vs {elem_p}"
                plane_beats += 1

        # Lines: u in (0, min(s, 1))
        for ui in range(1, min(si, 100)):
            u = ui / 100.0
            kauf_l = min(1.0, 2.0 * u)
            fm_l = min(1.0, max(0.0, 2.0 + u - s))
            elem_l = min(kauf_l, fm_l)
            thm_l_uncond = max(0.0, (2.0 / 3.0) * (2.0 + u - s))
            thm_l = max(0.0, 1.0 + 0.5 * (u - s))
            # Unconditional l2L6 strict-beat region: s > 1 and max(0, 1 - s/2, s - 2) < u < min(s - 1/2, 1)
            lo_u = max(0.0, 1.0 - 0.5 * s, s - 2.0)
            hi_u = min(s - 0.5, 1.0)
            if s > 1.0 + 1e-9 and lo_u + 1e-9 < u < hi_u - 1e-9:
                line_uncond_tested += 1
                assert thm_l_uncond < elem_l - 1e-9, f"Uncond line beat failed at s={s}, u={u}: {thm_l_uncond} vs {elem_l}"
                line_uncond_beats += 1
            # Conditional (WE) strict-beat region: s > 1/2 and max(0, (2-s)/3, s-2) < u < min(s, 1)
            lo = max(0.0, (2.0 - s) / 3.0, s - 2.0)
            if s > 0.5 + 1e-9 and lo + 1e-9 < u < min(s, 1.0) - 1e-9:
                line_tested += 1
                assert thm_l < elem_l - 1e-9, f"Line beat failed at s={s}, u={u}: {thm_l} vs {elem_l}"
                line_beats += 1
            if s <= 0.5 + 1e-9:
                # Honest boundary check: confirm decoupling does NOT falsely claim to beat Kaufman on s <= 1/2
                if thm_l < kauf_l - 1e-9 or thm_l_uncond < kauf_l - 1e-9:
                    subhalf_honest_check = False

    assert subhalf_honest_check
    assert plane_beats == plane_tested and plane_tested > 10000
    assert line_uncond_beats == line_uncond_tested and line_uncond_tested > 5000
    assert line_beats == line_tested and line_tested > 5000
    print(
        f"  [PASS] Planes (uncond.) strict beat over min(Kaufman, Parseval): {plane_beats}/{plane_tested} grid points in {{s in (1,3), s-1 < u < min(s,2)}} (100%)"
    )
    print(
        f"  [PASS] Lines  (uncond. l2L6) strict beat over min(Kaufman, Parseval): {line_uncond_beats}/{line_uncond_tested} grid points in {{s in (1,3), max(1-s/2,s-2) < u < min(s-1/2,1)}} (100%)"
    )
    print(
        f"  [PASS] Lines  (cond. WE) strict beat over min(Kaufman, Parseval): {line_beats}/{line_tested} grid points in {{s in (1/2,3), max((2-s)/3,s-2) < u < min(s,1)}} (100%)"
    )
    print("  [PASS] Sub-half boundary s <= 1/2 honestly verified: cone decoupling never beats Kaufman 2u (addressed separately via P-avoiding 2D Bourgain lifting)")


def main():
    t0 = time.perf_counter()
    run_c1()
    run_c2()
    run_c3()
    run_c4()
    run_c5()
    run_c6()
    run_c7()
    run_c8()
    run_c9()
    run_c10()
    dt = time.perf_counter() - t0
    print(f"\nALL_CHARP_PONTRYAGIN_DECOUPLING_CHECKS_PASSED ({dt:.2f}s)")


if __name__ == "__main__":
    main()
