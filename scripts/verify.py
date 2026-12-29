#!/usr/bin/env python3
"""
Independent, 100% rigorous interval-arithmetic verifier for the avoidability
of additive cubes over {0, 1, 3} via the Cassaigne-Currie-Schaeffer-Shallit
base word w = phi^omega(0) and an explicit morphism tau: {0,1,3,4}* -> {0,1,3}*.

Every real/complex computation uses 50-decimal-digit rigorous interval
arithmetic (mpmath.iv). All sets (F0, U) are computed as mathematically
guaranteed supersets (using lower endpoints of norms <= upper endpoints of
bounds), so no boundary lattice point can ever be missed due to rounding.
"""

import time
from collections import deque
from itertools import permutations
from mpmath import mp, iv

# 50 decimal digits of rigorous interval arithmetic
mp.dps = 60
iv.dps = 50

def to_mpf_lo(x):
    return mp.mpf(x.a)

def to_mpf_hi(x):
    return mp.mpf(x.b)

def iv_floor(x):
    return int(mp.floor(mp.mpf(x.a)))

def iv_ceil(x):
    return int(mp.ceil(mp.mpf(x.b)))

# Alphabet ordering: index 0->0, 1->1, 2->3, 3->4
LETTERS = (0, 1, 3, 4)

# CCSS morphism phi: 0->03, 1->43, 3->1, 4->01
# Incidence matrix M (columns are Parikh vectors of phi(0), phi(1), phi(3), phi(4)):
M_INT = (
    (1, 0, 0, 1),
    (0, 0, 1, 1),
    (1, 1, 0, 0),
    (0, 1, 0, 0),
)

# Prefix automaton Q of phi: Q_EDGES[c] = list of (target_idx, label_id)
# label_id: 0 -> (0,0,0,0), 1 -> e_0 = (1,0,0,0), 2 -> e_4 = (0,0,0,1)
LABEL_VECS = (
    (0, 0, 0, 0),
    (1, 0, 0, 0),
    (0, 0, 0, 1),
)
Q_EDGES = (
    ((0, 0), (2, 1)),  # 0 -> 03: (0, eps), (3, 0)
    ((3, 0), (2, 2)),  # 1 -> 43: (4, eps), (3, 4)
    ((1, 0),),         # 3 -> 1:  (1, eps)
    ((0, 0), (1, 1)),  # 4 -> 01: (0, eps), (1, 0)
)


def mat_mul_int(v):
    return (v[0] + v[3], v[2] + v[3], v[0] + v[1], v[1])


def vec_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def vec_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def poly_eval_iv(x):
    return x**4 - x**3 - 2 * x**2 + 2 * x - 1


def iv_invert_matrix(A):
    """Rigorous interval Gauss-Jordan inversion of an n x n iv.mpf matrix."""
    n = len(A)
    aug = [[A[i][j] for j in range(n)] + [iv.mpf(1) if i == j else iv.mpf(0) for j in range(n)]
           for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]).mid)
        assert 0 not in aug[piv][col], f"Singular or unverified pivot at col {col}"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        for j in range(2 * n):
            aug[col][j] = aug[col][j] / d
        for r in range(n):
            if r == col:
                continue
            f = aug[r][col]
            for j in range(2 * n):
                aug[r][j] = aug[r][j] - f * aug[col][j]
    return [[aug[i][j + n] for j in range(n)] for i in range(n)]


def iv_invert_complex_matrix(A):
    """Rigorous interval Gauss-Jordan inversion of an n x n iv.mpc matrix."""
    n = len(A)
    aug = [[A[i][j] for j in range(n)] + [iv.mpc(1, 0) if i == j else iv.mpc(0, 0) for j in range(n)]
           for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]).mid)
        piv_abs = abs(aug[piv][col])
        assert piv_abs.a > 0, f"Pivot not provably nonzero at col {col}"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        for j in range(2 * n):
            aug[col][j] = aug[col][j] / d
        for r in range(n):
            if r == col:
                continue
            f = aug[r][col]
            for j in range(2 * n):
                aug[r][j] = aug[r][j] - f * aug[col][j]
    return [[aug[i][j + n] for j in range(n)] for i in range(n)]


def iv_det4_real(A):
    """Exact Leibniz formula for 4x4 determinant in interval arithmetic."""
    total = iv.mpf(0)
    for perm in permutations(range(4)):
        inv_cnt = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        prod = iv.mpf(1) if inv_cnt % 2 == 0 else iv.mpf(-1)
        for i in range(4):
            prod = prod * A[i][perm[i]]
        total = total + prod
    return total


class RigorousSpectralData:
    def __init__(self):
        # Step 1: Rigorously enclose the two real roots of P(x) = x^4 - x^3 - 2x^2 + 2x - 1
        # via high-precision Newton followed by IVT sign-change verification!
        def enclose_real_root(x0_str):
            x = mp.mpf(x0_str)
            for _ in range(30):
                px = x**4 - x**3 - 2 * x**2 + 2 * x - 1
                dpx = 4 * x**3 - 3 * x**2 - 4 * x + 2
                x = x - px / dpx
            eps = mp.mpf('1e-45')
            lo = x - eps
            hi = x + eps
            p_lo = poly_eval_iv(iv.mpf(lo))
            p_hi = poly_eval_iv(iv.mpf(hi))
            assert (p_lo.b < 0 and p_hi.a > 0) or (p_lo.a > 0 and p_hi.b < 0), \
                "IVT root enclosure failed!"
            return iv.mpf([lo, hi])

        self.lam1 = enclose_real_root('1.7')
        self.lam2 = enclose_real_root('-1.5')

        # Step 2: By Vieta's formulas, P(x) = (x - lam1)(x - lam2)(x^2 + b*x + c)
        # where lam1 + lam2 - b = 1  =>  b = lam1 + lam2 - 1
        # and   lam1 * lam2 * c = -1 =>  c = -1 / (lam1 * lam2)
        b = self.lam1 + self.lam2 - 1
        c = iv.mpf(-1) / (self.lam1 * self.lam2)
        disc = 4 * c - b * b
        assert disc.a > 0, "Complex roots discriminant not strictly positive!"
        re3 = -b / 2
        im3 = iv.sqrt(disc) / 2
        self.lam3 = iv.mpc(re3, im3)
        self.lam4 = iv.mpc(re3, -im3)

        # Verify Vieta's formulas on the 4 enclosed roots!
        s1 = iv.mpc(self.lam1) + iv.mpc(self.lam2) + self.lam3 + self.lam4
        s2 = (iv.mpc(self.lam1) * self.lam2 + (iv.mpc(self.lam1) + self.lam2) * (self.lam3 + self.lam4)
              + self.lam3 * self.lam4)
        s3 = (iv.mpc(self.lam1) * self.lam2 * (self.lam3 + self.lam4)
              + (iv.mpc(self.lam1) + self.lam2) * self.lam3 * self.lam4)
        s4 = iv.mpc(self.lam1) * self.lam2 * self.lam3 * self.lam4
        assert 1 in s1.real and 0 in s1.imag
        assert -2 in s2.real and 0 in s2.imag
        assert -2 in s3.real and 0 in s3.imag
        assert -1 in s4.real and 0 in s4.imag

        # Verify spectral gap: |lam1| > 1, |lam2| > 1, |lam3| < 1
        assert abs(self.lam1).a > 1
        assert abs(self.lam2).a > 1
        self.r3 = abs(self.lam3)
        assert self.r3.b < 1

        # Step 3: Exact analytic right eigenvectors of M
        lams = [iv.mpc(self.lam1), iv.mpc(self.lam2), self.lam3, self.lam4]
        self.Q = [[None] * 4 for _ in range(4)]
        for j, lam in enumerate(lams):
            v0 = iv.mpc(1, 0)
            v3 = lam - 1
            v1 = lam * v3
            v2 = (v0 + v1) / lam
            vec = [v0, v1, v2, v3]
            # Verify M * vec == lam * vec in interval arithmetic!
            for r in range(4):
                lhs = sum(iv.mpc(M_INT[r][k]) * vec[k] for k in range(4))
                rhs = lam * vec[r]
                diff = lhs - rhs
                assert 0 in diff.real and 0 in diff.imag, f"Eigenvector check failed at col {j}, row {r}"
            for r in range(4):
                self.Q[r][j] = vec[r]

        # Invert Q rigorously
        self.Qinv = iv_invert_complex_matrix(self.Q)
        for i in range(4):
            for j in range(4):
                val = sum(self.Qinv[i][k] * self.Q[k][j] for k in range(4))
                target = 1 if i == j else 0
                assert target in val.real and 0 in val.imag

        # Extract left eigenvectors theta1 (real), theta2 (real), theta3 (complex)
        for k in range(4):
            assert 0 in self.Qinv[0][k].imag
            assert 0 in self.Qinv[1][k].imag
        self.theta1 = [self.Qinv[0][k].real for k in range(4)]
        self.theta2 = [self.Qinv[1][k].real for k in range(4)]
        self.theta3 = [self.Qinv[2][k] for k in range(4)]

        # Step 4: Rigorous upper bound C3 from all 9-step paths D9 in Q
        cur = {(v, (0, 0, 0, 0)) for v in range(4)}
        for _ in range(9):
            nxt = set()
            for v, s in cur:
                ms = mat_mul_int(s)
                for tgt, lid in Q_EDGES[v]:
                    nxt.add((tgt, vec_add(ms, LABEL_VECS[lid])))
            cur = nxt
        D9 = sorted({s for _, s in cur})
        th3_D9 = [self.eval_theta3(s) for s in D9]
        max_diff_up = mp.mpf(0)
        for i in range(len(th3_D9)):
            for j in range(i + 1, len(th3_D9)):
                d_up = abs(th3_D9[i] - th3_D9[j]).b
                if d_up > max_diff_up:
                    max_diff_up = d_up

        C_star_up = mp.mpf(0)
        for a in LABEL_VECS:
            for b_v in LABEL_VECS:
                val_up = abs(self.eval_theta3(vec_sub(a, b_v))).b
                if val_up > C_star_up:
                    C_star_up = val_up

        tail_iv = iv.mpf(C_star_up) * (self.r3 ** 9) / (iv.mpf(1) - self.r3)
        C3_iv = iv.mpf(2) * (iv.mpf(max_diff_up) + tail_iv)
        self.C3_up = C3_iv.b

        # Step 5: Rigorous upper bounds kappa1, kappa2 over E = (A-A)-(A-A)
        D_set = {vec_sub(a, b_v) for a in LABEL_VECS for b_v in LABEL_VECS}
        E_set = {vec_sub(a, b_v) for a in D_set for b_v in D_set}
        self.kappa1_up = max(abs(self.eval_theta1(rho)).b for rho in E_set)
        self.kappa2_up = max(abs(self.eval_theta2(rho)).b for rho in E_set)
        self.C1_base_up = (iv.mpf(self.kappa1_up) / (abs(self.lam1) - 1)).b
        self.C2_base_up = (iv.mpf(self.kappa2_up) / (abs(self.lam2) - 1)).b

    def eval_theta1(self, z):
        return (self.theta1[0] * z[0] + self.theta1[1] * z[1]
                + self.theta1[2] * z[2] + self.theta1[3] * z[3])

    def eval_theta2(self, z):
        return (self.theta2[0] * z[0] + self.theta2[1] * z[1]
                + self.theta2[2] * z[2] + self.theta2[3] * z[3])

    def eval_theta3(self, z):
        return (self.theta3[0] * z[0] + self.theta3[1] * z[1]
                + self.theta3[2] * z[2] + self.theta3[3] * z[3])


def has_additive_cube(w):
    n = len(w)
    P = [0] * (n + 1)
    for i, x in enumerate(w):
        P[i + 1] = P[i] + x
    for i in range(n):
        for k in range(1, (n - i) // 3 + 1):
            s1 = P[i + k] - P[i]
            s2 = P[i + 2 * k] - P[i + k]
            if s1 == s2 and s2 == P[i + 3 * k] - P[i + 2 * k]:
                return True, (i, k)
    return False, None


def verify_morphism(sp: RigorousSpectralData, tau, name="", verbose=True):
    """
    tau: tuple/list of 4 tuples of ints [tau(0), tau(1), tau(3), tau(4)].
    Returns (certified: bool, stats: dict).
    """
    t0 = time.time()
    stats = {}

    # Condition (H0): non-empty and cube-free images
    for c in range(4):
        if len(tau[c]) == 0:
            return False, {"reason": f"tau({LETTERS[c]}) is empty"}
        has_c, where = has_additive_cube(tau[c])
        if has_c:
            return False, {"reason": f"H0 failed: tau({LETTERS[c]}) has cube at {where}"}
    stats["H0"] = True

    ell = [len(tau[c]) for c in range(4)]
    h = []
    sm = []
    for c in range(4):
        pref = [0] * (ell[c] + 1)
        for r in range(ell[c]):
            pref[r + 1] = pref[r] + tau[c][r]
        h.append(pref)
        sm.append(pref[ell[c]])

    # Condition (T): Phi = [ell; sm; Re(theta3); Im(theta3)] is invertible
    Phi = [
        [iv.mpf(ell[j]) for j in range(4)],
        [iv.mpf(sm[j]) for j in range(4)],
        [sp.theta3[j].real for j in range(4)],
        [sp.theta3[j].imag for j in range(4)],
    ]
    det_phi = iv_det4_real(Phi)
    if 0 in det_phi:
        return False, {"reason": "T failed: 0 in det(Phi)", "det_phi": str(det_phi)}
    PhiInv = iv_invert_matrix(Phi)
    stats["T"] = True
    stats["det_phi"] = round(float(to_mpf_lo(det_phi.mid)), 6)

    # Build S1 and S = S1 U S2
    P_set = {(r, h[c][r]) for c in range(4) for r in range(ell[c])}
    P_list = list(P_set)
    P2_set = {(a[0] + b[0], a[1] + b[1]) for a in P_list for b in P_list}
    P2_list = list(P2_set)
    S1_set = {(2 * p1[0] - s02[0], 2 * p1[1] - s02[1]) for p1 in P_list for s02 in P2_list}
    S_set = set(S1_set)
    for s12 in P2_list:
        for s03 in P2_list:
            S_set.add((s12[0] - s03[0], s12[1] - s03[1]))
    stats["|S|"] = len(S_set)

    # Find invertible 2x2 minor of [ell; sm]
    colA = colB = None
    det2 = 0
    for i in range(4):
        for j in range(i + 1, 4):
            d = ell[i] * sm[j] - ell[j] * sm[i]
            if d != 0:
                colA, colB, det2 = i, j, d
                break
        if colA is not None:
            break
    assert colA is not None
    rem = [k for k in range(4) if k not in (colA, colB)]
    colC, colD = rem[0], rem[1]

    # Rigorous radii for coordinates colC, colD via Cauchy-Schwarz
    rad = [
        (iv.mpf(sp.C3_up) * iv.sqrt(PhiInv[k][2] ** 2 + PhiInv[k][3] ** 2)).b
        for k in range(4)
    ]

    # Enumerate rigorous superset F0_sup >= F0 = {z in Z^4 : Gamma(z) in S, |theta3(z)| <= C3}
    F0_sup = set()
    min_F0_gap = mp.mpf('1e9')
    for t0_v, t1_v in S_set:
        cC_iv = PhiInv[colC][0] * t0_v + PhiInv[colC][1] * t1_v
        cD_iv = PhiInv[colD][0] * t0_v + PhiInv[colD][1] * t1_v
        loC = iv_floor(cC_iv - rad[colC])
        hiC = iv_ceil(cC_iv + rad[colC])
        loD = iv_floor(cD_iv - rad[colD])
        hiD = iv_ceil(cD_iv + rad[colD])
        for zC in range(loC, hiC + 1):
            for zD in range(loD, hiD + 1):
                rhs0 = t0_v - ell[colC] * zC - ell[colD] * zD
                rhs1 = t1_v - sm[colC] * zC - sm[colD] * zD
                numA = rhs0 * sm[colB] - rhs1 * ell[colB]
                numB = ell[colA] * rhs1 - sm[colA] * rhs0
                if numA % det2 != 0 or numB % det2 != 0:
                    continue
                z = [0, 0, 0, 0]
                z[colA] = numA // det2
                z[colB] = numB // det2
                z[colC] = zC
                z[colD] = zD
                zt = tuple(z)
                assert sum(ell[k] * zt[k] for k in range(4)) == t0_v
                assert sum(sm[k] * zt[k] for k in range(4)) == t1_v
                th3_abs = abs(sp.eval_theta3(zt))
                gap = abs(to_mpf_lo(th3_abs.mid) - to_mpf_hi(sp.C3_up))
                if gap < min_F0_gap:
                    min_F0_gap = gap
                # Conservative inclusion: LOWER endpoint <= C3_up
                if th3_abs.a <= sp.C3_up:
                    F0_sup.add(zt)

    stats["|F0|"] = len(F0_sup)
    stats["min_F0_gap"] = f"{float(min_F0_gap):.2e}"

    max_th1_F0_up = max((abs(sp.eval_theta1(z)).b for z in F0_sup), default=mp.mpf(0))
    max_th2_F0_up = max((abs(sp.eval_theta2(z)).b for z in F0_sup), default=mp.mpf(0))
    C1_up = max(max_th1_F0_up, sp.C1_base_up)
    C2_up = max(max_th2_F0_up, sp.C2_base_up)
    stats["C1_up"] = round(float(to_mpf_hi(C1_up)), 6)
    stats["C2_up"] = round(float(to_mpf_hi(C2_up)), 6)

    # Box bounds for U_sup >= U using z = theta1(z)*v1 + theta2(z)*v2 + 2*Re(theta3(z)*v3)
    B = []
    for k in range(4):
        bd = (abs(sp.Q[k][0]).b * C1_up
              + abs(sp.Q[k][1]).b * C2_up
              + 2 * abs(sp.Q[k][2]).b * sp.C3_up)
        B.append(iv_ceil(bd))

    U_vec = []
    U_id = {}
    min_U_gap = mp.mpf('1e9')
    for z0 in range(-B[0], B[0] + 1):
        for z1 in range(-B[1], B[1] + 1):
            for z2 in range(-B[2], B[2] + 1):
                for z3 in range(-B[3], B[3] + 1):
                    z = (z0, z1, z2, z3)
                    t1 = abs(sp.eval_theta1(z))
                    if t1.a > C1_up:
                        continue
                    t2 = abs(sp.eval_theta2(z))
                    if t2.a > C2_up:
                        continue
                    t3 = abs(sp.eval_theta3(z))
                    if t3.a > sp.C3_up:
                        continue
                    U_id[z] = len(U_vec)
                    U_vec.append(z)
    # Check boundary separation for points NOT in U_vec (inside box)
    # Note: points in F0_sup that achieve max_th1_F0_up / max_th2_F0_up touch C1_up/C2_up by definition,
    # so we verify separately that no EXCLUDED point is within 1e-6 of U_sup!
    min_excl_gap = mp.mpf('1e9')
    for z0 in range(-B[0], B[0] + 1):
        for z1 in range(-B[1], B[1] + 1):
            for z2 in range(-B[2], B[2] + 1):
                for z3 in range(-B[3], B[3] + 1):
                    z = (z0, z1, z2, z3)
                    if z in U_id:
                        continue
                    t1 = abs(sp.eval_theta1(z))
                    t2 = abs(sp.eval_theta2(z))
                    t3 = abs(sp.eval_theta3(z))
                    exc = max(to_mpf_lo(t1 - C1_up), to_mpf_lo(t2 - C2_up), to_mpf_lo(t3 - sp.C3_up))
                    if exc < min_excl_gap:
                        min_excl_gap = exc
    NU = len(U_vec)
    assert NU < 4096, f"|U|={NU} exceeds 12-bit packing capacity (4096)!"
    stats["|U|"] = NU
    stats["min_excl_gap"] = f"{float(min_excl_gap):.2e}"
    assert min_excl_gap > mp.mpf('1e-10'), "Excluded point too close to U boundary!"

    # Precompute Gamma(u) and membership in S1
    Gamma_U = []
    in_S1 = [False] * NU
    for i, z in enumerate(U_vec):
        g0 = ell[0] * z[0] + ell[1] * z[1] + ell[2] * z[2] + ell[3] * z[3]
        g1 = sm[0] * z[0] + sm[1] * z[1] + sm[2] * z[2] + sm[3] * z[3]
        Gamma_U.append((g0, g1))
        if (g0, g1) in S1_set:
            in_S1[i] = True

    def in_Ztau(c0, c1, c2, c3, uid, vid):
        if not (in_S1[uid] and in_S1[vid]):
            return False
        tu0, tu1 = Gamma_U[uid]
        tv0, tv1 = Gamma_U[vid]
        l0, l1, l2, l3 = ell[c0], ell[c1], ell[c2], ell[c3]
        h0, h1_arr, h2_arr, h3_arr = h[c0], h[c1], h[c2], h[c3]
        for r1 in range(l1):
            hv1 = h1_arr[r1]
            for r2 in range(l2):
                r0 = -tu0 + 2 * r1 - r2
                if not (0 <= r0 < l0):
                    continue
                hv2 = h2_arr[r2]
                if h0[r0] - 2 * hv1 + hv2 != -tu1:
                    continue
                r3 = -tv0 + 2 * r2 - r1
                if not (0 <= r3 < l3):
                    continue
                if hv1 - 2 * hv2 + h3_arr[r3] == -tv1:
                    return True
        return False

    # Precompute transition table on U_vec and sum-in-U lookup
    trans_U = [[-1] * 27 for _ in range(NU)]
    for i, z in enumerate(U_vec):
        mz = mat_mul_int(z)
        for a0 in range(3):
            for a1 in range(3):
                for a2 in range(3):
                    nxt = (
                        mz[0] + LABEL_VECS[a0][0] - 2 * LABEL_VECS[a1][0] + LABEL_VECS[a2][0],
                        mz[1] + LABEL_VECS[a0][1] - 2 * LABEL_VECS[a1][1] + LABEL_VECS[a2][1],
                        mz[2] + LABEL_VECS[a0][2] - 2 * LABEL_VECS[a1][2] + LABEL_VECS[a2][2],
                        mz[3] + LABEL_VECS[a0][3] - 2 * LABEL_VECS[a1][3] + LABEL_VECS[a2][3],
                    )
                    trans_U[i][a0 * 9 + a1 * 3 + a2] = U_id.get(nxt, -1)

    sum_ok = [bytearray(NU) for _ in range(NU)]
    for i, zu in enumerate(U_vec):
        row = sum_ok[i]
        for j, zv in enumerate(U_vec):
            if vec_add(zu, zv) in U_id:
                row[j] = 1

    # BFS from the 9 seed states
    seeds = (
        (0, 2, (1, 0, 0, 0)),
        (3, 2, (0, 0, 0, 1)),
        (0, 1, (1, 0, 0, 0)),
    )
    zero = (0, 0, 0, 0)

    def pack(c0, c1, c2, c3, uid, vid):
        return (((((c0 << 2) | c1) << 2) | c2) << 2 | c3) << 24 | (uid << 12) | vid

    visited = set()
    q = deque()

    def push_seed(c0, c1, c2, c3, u, v):
        uid = U_id.get(u, -1)
        vid = U_id.get(v, -1)
        if uid < 0 or vid < 0 or not sum_ok[uid][vid]:
            return False
        key = pack(c0, c1, c2, c3, uid, vid)
        if key not in visited:
            visited.add(key)
            if in_Ztau(c0, c1, c2, c3, uid, vid):
                return True
            q.append((c0, c1, c2, c3, uid, vid, 0))
        return False

    for x, y, px in seeds:
        npx = (-px[0], -px[1], -px[2], -px[3])
        if push_seed(x, x, x, y, zero, px):
            return False, {"reason": "Seed hit Z_tau", "depth": 0}
        if push_seed(x, x, y, y, px, npx):
            return False, {"reason": "Seed hit Z_tau", "depth": 0}
        if push_seed(x, y, y, y, npx, zero):
            return False, {"reason": "Seed hit Z_tau", "depth": 0}
    assert len(visited) == 9, f"Expected all 9 distinct seeds in U, got {len(visited)}"


    max_depth = 0
    while q:
        c0, c1, c2, c3, uid, vid, d = q.popleft()
        if d > max_depth:
            max_depth = d
        tu_row = trans_U[uid]
        tv_row = trans_U[vid]
        for t0_c, l0 in Q_EDGES[c0]:
            b0 = l0 * 9
            for t1_c, l1 in Q_EDGES[c1]:
                b01 = b0 + l1 * 3
                b1 = l1 * 9
                for t2_c, l2 in Q_EDGES[c2]:
                    nuid = tu_row[b01 + l2]
                    if nuid < 0:
                        continue
                    sok = sum_ok[nuid]
                    b12 = b1 + l2 * 3
                    for t3_c, l3 in Q_EDGES[c3]:
                        nvid = tv_row[b12 + l3]
                        if nvid < 0 or not sok[nvid]:
                            continue
                        nkey = pack(t0_c, t1_c, t2_c, t3_c, nuid, nvid)
                        if nkey not in visited:
                            visited.add(nkey)
                            if in_Ztau(t0_c, t1_c, t2_c, t3_c, nuid, nvid):
                                stats["|R|"] = len(visited)
                                stats["depth"] = d + 1
                                stats["hit"] = (
                                    (LETTERS[t0_c], LETTERS[t1_c], LETTERS[t2_c], LETTERS[t3_c]),
                                    U_vec[nuid],
                                    U_vec[nvid],
                                )
                                stats["time_s"] = round(time.time() - t0, 3)
                                return False, stats
                            q.append((t0_c, t1_c, t2_c, t3_c, nuid, nvid, d + 1))

    stats["|R|"] = len(visited)
    stats["depth"] = max_depth
    stats["time_s"] = round(time.time() - t0, 3)
    return True, stats


def main():
    print("=== Initializing 50-digit rigorous interval-arithmetic spectral data ===")
    t0 = time.time()
    sp = RigorousSpectralData()
    print(f"Init time: {time.time() - t0:.2f}s")
    print(f"  lambda1 in [{mp.nstr(to_mpf_lo(sp.lam1), 18)}, {mp.nstr(to_mpf_hi(sp.lam1), 18)}]")
    print(f"  lambda2 in [{mp.nstr(to_mpf_lo(sp.lam2), 18)}, {mp.nstr(to_mpf_hi(sp.lam2), 18)}]")
    print(f"  |lambda3| in [{mp.nstr(to_mpf_lo(sp.r3), 18)}, {mp.nstr(to_mpf_hi(sp.r3), 18)}]")
    print(f"  C3_up = {mp.nstr(to_mpf_hi(sp.C3_up), 15)}")
    print(f"  kappa1_up = {mp.nstr(to_mpf_hi(sp.kappa1_up), 15)}, kappa2_up = {mp.nstr(to_mpf_hi(sp.kappa2_up), 15)}")
    print(f"  C1_base_up = {mp.nstr(to_mpf_hi(sp.C1_base_up), 15)}, C2_base_up = {mp.nstr(to_mpf_hi(sp.C2_base_up), 15)}")
    print()

    tests = [
        (
            "NEW_{0,1,3}_CERTIFIED",
            (
                (0, 3, 1, 3, 0, 3, 1, 1, 0),
                (3, 3, 1, 3, 3, 1, 3, 3, 0),
                (1, 0, 0, 3, 0),
                (0, 1, 1, 0, 1, 1, 0, 3, 1, 0, 1),
            ),
            True,
        ),
        (
            "COMPLEMENT_{0,2,3}_CERTIFIED",
            (
                (3, 0, 2, 0, 3, 0, 2, 2, 3),
                (0, 0, 2, 0, 0, 2, 0, 0, 3),
                (2, 3, 3, 0, 3),
                (3, 2, 2, 3, 2, 2, 3, 0, 2, 3, 2),
            ),
            True,
        ),
        (
            "NEGATIVE_CONTROL_ENERGY2_{0,1,3}",
            (
                (0, 3, 3, 1, 1, 0, 3, 0),
                (3, 3, 1, 3, 3, 1, 3, 3, 0),
                (1, 0, 0, 3, 0),
                (1, 0, 0, 1, 1, 3, 1, 0, 0),
            ),
            False,
        ),
        (
            "BENCHMARK_JR26_tau1_{0,1,2,3}",
            ((2, 1), (1, 0, 0), (3,), (2, 3)),
            True,
        ),
        (
            "BENCHMARK_Jamet26_bar_tau_1_4_{0,1,4}",
            ((4, 1, 4, 1, 1, 0), (4, 1, 4, 4, 0), (0, 1, 0), (4, 0, 0, 1)),
            True,
        ),
        (
            "NEGATIVE_CONTROL_Jamet26_tau_1_4_FAIL",
            ((0, 1, 0, 1, 1, 4), (0, 1, 0, 0, 4), (4, 1, 4), (0, 4, 4, 1)),
            False,
        ),
    ]

    all_ok = True
    for name, tau, expected in tests:
        ok, st = verify_morphism(sp, tau, name=name)
        status = "PASS" if ok == expected else "MISMATCH!"
        if ok != expected:
            all_ok = False
        print(f"[{status}] {name}: certified={ok} (expected={expected}) | {st}")

    # Empirical check on first 100,000 letters of tau(w) for NEW_{0,1,3}_CERTIFIED
    print("\n=== Empirical sanity check on first 100,000 letters of tau(w) ===")
    phi = {0: [0, 3], 1: [4, 3], 3: [1], 4: [0, 1]}
    w = [0]
    while len(w) < 13000:
        nw = []
        for c in w:
            nw.extend(phi[c])
        w = nw
    tau_map = {
        0: [0, 3, 1, 3, 0, 3, 1, 1, 0],
        1: [3, 3, 1, 3, 3, 1, 3, 3, 0],
        3: [1, 0, 0, 3, 0],
        4: [0, 1, 1, 0, 1, 1, 0, 3, 1, 0, 1],
    }
    img = []
    for c in w:
        img.extend(tau_map[c])
        if len(img) >= 100000:
            break
    img = img[:100000]
    assert set(img) == {0, 1, 3}, f"Unexpected alphabet {set(img)}"
    import numpy as np
    P = np.zeros(len(img) + 1, dtype=np.int64)
    P[1:] = np.cumsum(img)
    n = len(img)
    t_emp = time.time()
    cube_found = False
    for k in range(1, n // 3 + 1):
        s1 = P[k : n - 2 * k + 1] - P[0 : n - 3 * k + 1]
        s2 = P[2 * k : n - k + 1] - P[k : n - 2 * k + 1]
        eq12 = (s1 == s2)
        if np.any(eq12):
            idxs = np.where(eq12)[0]
            s3 = P[idxs + 3 * k] - P[idxs + 2 * k]
            if np.any(s2[idxs] == s3):
                cube_found = True
                break
    print(f"Checked n={n} letters of tau(w) over {{0,1,3}} in {time.time() - t_emp:.2f}s: cube_found={cube_found}")
    assert not cube_found
    assert all_ok
    print("\nALL RIGOROUS CHECKS PASSED 100%!")


if __name__ == "__main__":
    main()
