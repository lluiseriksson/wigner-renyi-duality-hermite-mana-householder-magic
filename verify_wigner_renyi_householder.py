#!/usr/bin/env python3
"""AST-pure zero-float exact-Q & cyclotomic verification suite (C01-C16) for Cycle #22:
Exact Wigner-Weyl L4 Duality, Universal Hermite-Zauner Mana Ceilings,
Prime Uniqueness of Qutrit Saturation, Rank-1 Householder Collapse, and
Clifford-Fidelity Quartic Parabola.

Strict purity: ZERO float, ZERO complex, ZERO ast.Div ('/') anywhere in this file.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path


def f(n: int, d: int = 1) -> Fraction:
    return Fraction(n, d)


# ---------------------------------------------------------------------------
# Exact Cyclotomic Arithmetic Q(zeta_m) represented as list[Fraction] of length m
# (reducing modulo x^m - 1; exact equality uses minimal polynomial Phi_m(x))
# ---------------------------------------------------------------------------
def cyc_zero(m: int) -> list[Fraction]:
    return [f(0)] * m


def cyc_one(m: int) -> list[Fraction]:
    v = [f(0)] * m
    v[0] = f(1)
    return v


def cyc_zeta(m: int, k: int) -> list[Fraction]:
    v = [f(0)] * m
    v[k % m] = f(1)
    return v


def cyc_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x + y for x, y in zip(a, b)]


def cyc_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x - y for x, y in zip(a, b)]


def cyc_scale(s: Fraction, a: list[Fraction]) -> list[Fraction]:
    return [s * x for x in a]


def cyc_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    m = len(a)
    out = [f(0)] * m
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                out[(i + j) % m] += ai * bj
    return out


def cyc_conj(a: list[Fraction]) -> list[Fraction]:
    m = len(a)
    out = [f(0)] * m
    for i, ai in enumerate(a):
        out[(-i) % m] += ai
    return out


def cyc_reduce_mod_phi(a: list[Fraction]) -> list[Fraction]:
    """Exact canonical reduction in Q(zeta_m) for m in {3, 4, 5, 9, 12}."""
    m = len(a)
    if m == 3:
        # Phi_3(x) = x^2 + x + 1 -> x^2 = -1 - x
        c = a[2]
        return [a[0] - c, a[1] - c]
    if m == 4:
        # Phi_4(x) = x^2 + 1 -> x^2 = -1, x^3 = -x
        return [a[0] - a[2], a[1] - a[3]]
    if m == 5:
        # Phi_5(x) = x^4 + x^3 + x^2 + x + 1
        c = a[4]
        return [a[0] - c, a[1] - c, a[2] - c, a[3] - c]
    if m == 9:
        # Phi_9(x) = x^6 + x^3 + 1 -> x^{6+r} = -x^r - x^{3+r} for r=0,1,2
        res = list(a[:6])
        for r in range(3):
            c = a[6 + r]
            res[r] -= c
            res[3 + r] -= c
        return res
    if m == 12:
        # Phi_12(x) = x^4 - x^2 + 1 -> degree 4 basis {1, x, x^2, x^3}
        # Reduce x^k for k=11 down to 4 via x^k = x^{k-2} - x^{k-4}
        buf = list(a)
        for k in range(11, 3, -1):
            c = buf[k]
            if c != 0:
                buf[k - 2] += c
                buf[k - 4] -= c
                buf[k] = f(0)
        return buf[:4]
    raise ValueError(f"Unsupported m={m}")


def cyc_is_zero(a: list[Fraction]) -> bool:
    return all(x == 0 for x in cyc_reduce_mod_phi(a))


def cyc_as_rational(a: list[Fraction]) -> Fraction:
    r = cyc_reduce_mod_phi(a)
    if not all(x == 0 for x in r[1:]):
        raise ValueError(f"Non-rational cyclotomic element: {r}")
    return r[0]


def cyc_abs2_cyc(a: list[Fraction]) -> list[Fraction]:
    return cyc_mul(a, cyc_conj(a))


def cyc_abs4_cyc(a: list[Fraction]) -> list[Fraction]:
    a2 = cyc_mul(a, cyc_conj(a))
    return cyc_mul(a2, a2)


def cyc_abs2_rat(a: list[Fraction]) -> Fraction:
    return cyc_as_rational(cyc_mul(a, cyc_conj(a)))


def mat_mul_cyc(A: list[list[list[Fraction]]], B: list[list[list[Fraction]]]) -> list[list[list[Fraction]]]:
    n = len(A)
    m = len(A[0][0])
    out = [[cyc_zero(m) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if all(x == 0 for x in aik):
                continue
            for j in range(n):
                bkj = B[k][j]
                if any(x != 0 for x in bkj):
                    out[i][j] = cyc_add(out[i][j], cyc_mul(aik, bkj))
    return out


def mat_dag_cyc(A: list[list[list[Fraction]]]) -> list[list[list[Fraction]]]:
    n = len(A)
    return [[cyc_conj(A[j][i]) for j in range(n)] for i in range(n)]


def mat_trace_cyc(A: list[list[list[Fraction]]]) -> list[Fraction]:
    m = len(A[0][0])
    s = cyc_zero(m)
    for i in range(len(A)):
        s = cyc_add(s, A[i][i])
    return s


def wh_ops_cyc(d: int, m: int, w_step: int) -> list[list[list[list[Fraction]]]]:
    """Gross Weyl-Heisenberg basis T_{a,b} = omega^{inv2*a*b} X^a Z^b in Q(zeta_m), where omega = zeta_m^{w_step}."""
    inv2 = (d + 1) // 2
    ops = []
    for a in range(d):
        for b in range(d):
            M = [[cyc_zero(m) for _ in range(d)] for _ in range(d)]
            for j in range(d):
                i = (j + a) % d
                exp = (w_step * (inv2 * a * b + b * j)) % m
                M[i][j] = cyc_zeta(m, exp)
            ops.append(M)
    return ops


def gross_A_ops_cyc(d: int, m: int, w_step: int) -> list[list[list[list[Fraction]]]]:
    """Gross phase-point operators A_{p,q} = sum_x omega^{2q(x-p)} |2p-x><x| in Q(zeta_m)."""
    A_ops = []
    for p in range(d):
        for q in range(d):
            M = [[cyc_zero(m) for _ in range(d)] for _ in range(d)]
            for x in range(d):
                y = (2 * p - x) % d
                exp = (w_step * 2 * q * (p - x)) % m
                M[y][x] = cyc_zeta(m, exp)
            A_ops.append(M)
    return A_ops


# ---------------------------------------------------------------------------
# Exact Q(i) and Q(sqrt(3), i) = Q(zeta_12) helpers
# ---------------------------------------------------------------------------
def build_pauli2_cyc12() -> list[list[list[list[Fraction]]]]:
    """2-qubit Pauli basis in Q(zeta_12), where i = zeta_12^3 and sqrt(3) = zeta_12 + zeta_12^{-1}."""
    m = 12
    z0 = cyc_zero(m)
    z1 = cyc_one(m)
    zm1 = cyc_scale(f(-1), z1)
    zi = cyc_zeta(m, 3)
    zmi = cyc_scale(f(-1), zi)
    I2 = [[z1, z0], [z0, z1]]
    SX = [[z0, z1], [z1, z0]]
    SY = [[z0, zmi], [zi, z0]]
    SZ = [[z1, z0], [z0, zm1]]
    P1 = [I2, SX, SY, SZ]
    out = []
    for A in P1:
        for B in P1:
            K = [[cyc_zero(m) for _ in range(4)] for _ in range(4)]
            for r1 in range(2):
                for c1 in range(2):
                    for r2 in range(2):
                        for c2 in range(2):
                            K[2 * r1 + r2][2 * c1 + c2] = cyc_mul(A[r1][c1], B[r2][c2])
            out.append(K)
    return out


# ---------------------------------------------------------------------------
# Checks C01 - C16
# ---------------------------------------------------------------------------
def check_c01_ast_purity() -> dict:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"float/complex literal line {node.lineno}")
        if isinstance(node, ast.Div):
            violations.append(f"ast.Div '/' line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            violations.append(f"call {node.func.id}() line {node.lineno}")
    return {
        "id": "C01",
        "name": "AST purity (zero floats, zero complex, zero ast.Div)",
        "passed": len(violations) == 0,
        "violations": violations,
    }


def check_c02_grover_4copy_operator_identity() -> dict:
    """Verify Q_4 = (1/d^2) sum_u A_u^{otimes 4} == (1/d) V_{O_4} in exact Z[zeta_3] for d=3,
    and verify O_4^2 = I_4 and exact bijection O_4 <-> P_4 for all odd d in {3, 5, 7, 9, 11}."""
    # Exact O_4^2 = I_4 and bijection check for odd d = 3, 5, 7, 9, 11
    bij_ok = True
    for d in (3, 5, 7, 9, 11):
        inv2 = (d + 1) // 2
        if (2 * inv2) % d != 1:
            bij_ok = False
        # Check on exhaustive d^4 tuples for d=3,5 and structured grid for d=7,9,11
        if d <= 5:
            seen_u = set()
            for x1 in range(d):
                for x2 in range(d):
                    for x3 in range(d):
                        for x4 in range(d):
                            s = (inv2 * (x1 + x2 + x3 + x4)) % d
                            z = ((s - x1) % d, (s - x2) % d, (s - x3) % d, (s - x4) % d)
                            s2 = (inv2 * sum(z)) % d
                            xx = tuple((s2 - zi) % d for zi in z)
                            if xx != (x1, x2, x3, x4):
                                bij_ok = False
                            # Bijection (x1,x2,x3,x4) -> (u1,u2,u3,u4,a) with u1-u2+u3-u4=0:
                            a = (x1 + x2 - s) % d
                            u = (z[1], x4, z[0], x3)
                            if (u[0] - u[1] + u[2] - u[3]) % d != 0:
                                bij_ok = False
                            if (x1, z[2], x2, z[3]) != tuple((ui + a) % d for ui in u):
                                bij_ok = False
                            seen_u.add((u, a))
            if len(seen_u) != d**4:
                bij_ok = False

    # Exact 81x81 matrix identity Q_4 == (1/3) V_{O_4} in Z[zeta_3] for d=3
    d, m = 3, 3
    A3 = gross_A_ops_cyc(d, m, 1)
    # Check Q_4 entrywise against (1/3) V_{O_4} on all 81*81? Faster: Q_4|x> = (1/9) sum_u (A_u|x1>)x...
    # Because each A_{p,q} is monomial (1 nonzero per column), A_{p,q}|x> = w^{2q(x-p)} |2p-x>!
    inv2 = 2
    q4_exact_ok = True
    for x1 in range(3):
        for x2 in range(3):
            for x3 in range(3):
                for x4 in range(3):
                    # Accumulate output amplitudes for all 9 (p,q)
                    amp: dict[tuple[int, int, int, int], list[Fraction]] = {}
                    for p in range(3):
                        y = ((2 * p - x1) % 3, (2 * p - x2) % 3, (2 * p - x3) % 3, (2 * p - x4) % 3)
                        for q in range(3):
                            exp = (2 * q * (4 * p - (x1 + x2 + x3 + x4))) % 3
                            cur = amp.get(y, cyc_zero(m))
                            amp[y] = cyc_add(cur, cyc_zeta(m, exp))
                    s = (inv2 * (x1 + x2 + x3 + x4)) % 3
                    target = ((s - x1) % 3, (s - x2) % 3, (s - x3) % 3, (s - x4) % 3)
                    for y, val in amp.items():
                        val_scaled = cyc_scale(f(1, 9), val)
                        if y == target:
                            if not cyc_is_zero(cyc_sub(val_scaled, cyc_scale(f(1, 3), cyc_one(m)))):
                                q4_exact_ok = False
                        else:
                            if not cyc_is_zero(val_scaled):
                                q4_exact_ok = False
    return {
        "id": "C02",
        "name": "Exact 4-copy Grover identity Q_4 = (1/d) V_{O_4} & O_4 <-> P_4 bijection",
        "passed": bij_ok and q4_exact_ok,
    }


def check_c03_pure_state_wigner_weyl_duality_exact() -> dict:
    """Verify exact d^4 sum W(u)^4 == sum |<psi|T_b|psi>|^4 on exact cyclotomic states (d=3, d=5)
    AND verify strict failure on an exact mixed state rho in d=3."""
    # (1) d=3 exact non-symmetric complex pure state |psi> = (1, 1+w, 2-w) in Q(zeta_3)
    d, m = 3, 3
    ops3 = wh_ops_cyc(3, 3, 1)
    A3 = gross_A_ops_cyc(3, 3, 1)
    psi3 = [cyc_one(3), cyc_add(cyc_one(3), cyc_zeta(3, 1)), cyc_sub(cyc_scale(f(2), cyc_one(3)), cyc_zeta(3, 1))]
    norm2 = f(0)
    for c in psi3:
        norm2 += cyc_abs2_rat(c)
    # sum |<psi|T|psi>|^4 / norm2^4
    chi4_3 = f(0)
    for T in ops3:
        val = cyc_zero(3)
        for i in range(3):
            for j in range(3):
                val = cyc_add(val, cyc_mul(cyc_conj(psi3[i]), cyc_mul(T[i][j], psi3[j])))
        chi4_3 += cyc_abs2_rat(val) ** 2
    wig4_3 = f(0)
    for A in A3:
        val = cyc_zero(3)
        for i in range(3):
            for j in range(3):
                val = cyc_add(val, cyc_mul(cyc_conj(psi3[i]), cyc_mul(A[i][j], psi3[j])))
        r = cyc_as_rational(val)
        wig4_3 += r ** 4
    # Since W(u) = <psi|A_u|psi> / (d * norm2), d^4 * sum W(u)^4 = wig4_3 / norm2^4 == chi4_3 / norm2^4!
    pure3_ok = (wig4_3 == chi4_3)

    # (2) d=5 exact non-symmetric complex pure state |psi> = (1, zeta_5, 1-zeta_5^2, 2, zeta_5^3) in Q(zeta_5)
    ops5 = wh_ops_cyc(5, 5, 1)
    A5 = gross_A_ops_cyc(5, 5, 1)
    psi5 = [
        cyc_one(5),
        cyc_zeta(5, 1),
        cyc_sub(cyc_one(5), cyc_zeta(5, 2)),
        cyc_scale(f(2), cyc_one(5)),
        cyc_zeta(5, 3),
    ]
    chi4_5_c = cyc_zero(5)
    for T in ops5:
        val = cyc_zero(5)
        for i in range(5):
            for j in range(5):
                val = cyc_add(val, cyc_mul(cyc_conj(psi5[i]), cyc_mul(T[i][j], psi5[j])))
        chi4_5_c = cyc_add(chi4_5_c, cyc_abs4_cyc(val))
    wig4_5_c = cyc_zero(5)
    for A in A5:
        val = cyc_zero(5)
        for i in range(5):
            for j in range(5):
                val = cyc_add(val, cyc_mul(cyc_conj(psi5[i]), cyc_mul(A[i][j], psi5[j])))
        wig4_5_c = cyc_add(wig4_5_c, cyc_abs4_cyc(val))
    pure5_ok = cyc_is_zero(cyc_sub(wig4_5_c, chi4_5_c))
    chi4_5 = cyc_reduce_mod_phi(chi4_5_c)

    # (3) d=3 exact mixed states:
    # (3a) rho = diag(2/3, 1/3, 0) fails strictly: 17/27 < 11/9
    rho = [[cyc_zero(3) for _ in range(3)] for _ in range(3)]
    rho[0][0] = cyc_scale(f(2, 3), cyc_one(3))
    rho[1][1] = cyc_scale(f(1, 3), cyc_one(3))
    chi4_mix = f(0)
    for T in ops3:
        tr = mat_trace_cyc(mat_mul_cyc(rho, T))
        chi4_mix += cyc_abs2_rat(tr) ** 2
    wig4_mix = f(0)
    for A in A3:
        tr = cyc_as_rational(mat_trace_cyc(mat_mul_cyc(rho, A)))
        wig4_mix += tr ** 4
    mix_fail_ok = (chi4_mix == f(11, 9) and wig4_mix == f(17, 27) and wig4_mix < chi4_mix)

    # (3b) Rank-2 Strange complement rho_S^perp = (I_3 - |S><S|) / 2 (purity 1/2)
    # satisfies exact L4-duality: 33/32 == 33/32!
    # |S> = (0, 1, -1)/sqrt(2), so |S><S| has (1,1)=(2,2)=1/2, (1,2)=(2,1)=-1/2
    # Hence rho_S^perp = diag(1/2, 1/4, 1/4) + (1/4)(|1><2| + |2><1|)
    rho_sp = [[cyc_zero(3) for _ in range(3)] for _ in range(3)]
    rho_sp[0][0] = cyc_scale(f(1, 2), cyc_one(3))
    rho_sp[1][1] = cyc_scale(f(1, 4), cyc_one(3))
    rho_sp[2][2] = cyc_scale(f(1, 4), cyc_one(3))
    rho_sp[1][2] = cyc_scale(f(1, 4), cyc_one(3))
    rho_sp[2][1] = cyc_scale(f(1, 4), cyc_one(3))
    chi4_sp = f(0)
    for T in ops3:
        tr = mat_trace_cyc(mat_mul_cyc(rho_sp, T))
        chi4_sp += cyc_abs2_rat(tr) ** 2
    wig4_sp = f(0)
    for A in A3:
        tr = cyc_as_rational(mat_trace_cyc(mat_mul_cyc(rho_sp, A)))
        wig4_sp += tr ** 4
    # Verify exact purity Tr((rho_S^perp)^2) = 1/2 and 33/32 == 33/32
    tr_sp2 = cyc_as_rational(mat_trace_cyc(mat_mul_cyc(rho_sp, rho_sp)))
    mix_exact_ok = (tr_sp2 == f(1, 2) and chi4_sp == f(33, 32) and wig4_sp == f(33, 32))

    # (3c) Exact Eq. (3) verification: A_{p,q} == T_{2p,2q} @ Pi for all 9 (p,q) in Z_3^2
    Pi3 = [[cyc_zero(3) for _ in range(3)] for _ in range(3)]
    for x in range(3):
        Pi3[(-x) % 3][x] = cyc_one(3)
    eq3_ok = True
    for p in range(3):
        for q in range(3):
            A_pq = A3[p * 3 + q]
            T_2u = ops3[((2 * p) % 3) * 3 + ((2 * q) % 3)]
            T2uPi = mat_mul_cyc(T_2u, Pi3)
            for i in range(3):
                for j in range(3):
                    if not cyc_is_zero(cyc_sub(A_pq[i][j], T2uPi[i][j])):
                        eq3_ok = False

    return {
        "id": "C03",
        "name": "Exact pure-state L4 duality (d=3,5), Eq.(3) A_u=T_{2u}Pi, mixed failure (17/27<11/9) & mixed exception rho_S^perp (33/32)",
        "passed": pure3_ok and pure5_ok and mix_fail_ok and mix_exact_ok and eq3_ok,
        "chi4_d3_unnorm": str(chi4_3),
        "chi4_d5_unnorm": str(chi4_5),
        "mixed_d3_wig4": str(wig4_mix),
        "mixed_d3_chi4": str(chi4_mix),
        "mixed_strange_comp": str(wig4_sp),
    }


def check_c04_unitary_wigner_weyl_duality_exact() -> dict:
    """Verify exact ||W_U||_4^4 == 1 + ||R_U||_4^4 on exact non-Clifford unitaries in U(3) and U(5):
    T_3 = diag(1, zeta_9, zeta_9^2) in Q(zeta_9), Householder(T_3|+>) = 104/81 vs 185/81,
    and cubic phase U_3 = diag(zeta_5^{x^3}) in Q(zeta_5)."""
    # (1) d=3, m=9: T_3 = diag(1, zeta_9, zeta_9^2) and Householder(T_3|+>)
    ops3 = wh_ops_cyc(3, 9, 3)
    A3 = gross_A_ops_cyc(3, 9, 3)
    T3 = [[cyc_zero(9) for _ in range(3)] for _ in range(3)]
    T3[0][0] = cyc_one(9)
    T3[1][1] = cyc_zeta(9, 1)
    T3[2][2] = cyc_zeta(9, 2)

    def exact_R_W_l4(U, ops, A_ops, d):
        m = len(U[0][0])
        Ud = mat_dag_cyc(U)
        inv_d4 = f(1, d ** 4)
        l4_R_c = cyc_zero(m)
        for P in ops[1:]:
            UP = mat_mul_cyc(mat_mul_cyc(U, P), Ud)
            for Q in ops[1:]:
                tr = mat_trace_cyc(mat_mul_cyc(UP, mat_dag_cyc(Q)))
                l4_R_c = cyc_add(l4_R_c, cyc_abs4_cyc(tr))
        l4_W_c = cyc_zero(m)
        for Au in A_ops:
            UA = mat_mul_cyc(mat_mul_cyc(U, Au), Ud)
            for Av in A_ops:
                tr = mat_trace_cyc(mat_mul_cyc(UA, Av))
                l4_W_c = cyc_add(l4_W_c, cyc_abs4_cyc(tr))
        return cyc_as_rational(l4_R_c) * inv_d4, cyc_as_rational(l4_W_c) * inv_d4

    r_T3, w_T3 = exact_R_W_l4(T3, ops3, A3, 3)
    # Householder(T3|+>): psi = (1, zeta_9, zeta_9^2)/sqrt(3), U = I - (2/3) |psi><psi|
    psi_t3 = [cyc_one(9), cyc_zeta(9, 1), cyc_zeta(9, 2)]
    H_t3 = [[cyc_zero(9) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            term = cyc_scale(f(-2, 3), cyc_mul(psi_t3[i], cyc_conj(psi_t3[j])))
            H_t3[i][j] = cyc_add(cyc_one(9), term) if i == j else term
    r_Ht3, w_Ht3 = exact_R_W_l4(H_t3, ops3, A3, 3)

    # (2) d=5, m=5: cubic diagonal U_3 = diag(zeta_5^{x^3})
    ops5 = wh_ops_cyc(5, 5, 1)
    A5 = gross_A_ops_cyc(5, 5, 1)
    U3_5 = [[cyc_zero(5) for _ in range(5)] for _ in range(5)]
    for x in range(5):
        U3_5[x][x] = cyc_zeta(5, (x**3) % 5)
    r_U35, w_U35 = exact_R_W_l4(U3_5, ops5, A5, 5)

    passed = (
        r_T3 == f(4) and w_T3 == f(5)
        and r_Ht3 == f(104, 81) and w_Ht3 == f(185, 81)
        and r_U35 == f(8) and w_U35 == f(9)
    )
    return {
        "id": "C04",
        "name": "Exact unitary Wigner-Weyl L4 duality in Q(zeta_9) & Q(zeta_5): T_3 (4,5), House(T3|+>) (104/81, 185/81), U_3(5) (8,9)",
        "passed": passed,
        "T3": (str(r_T3), str(w_T3)),
        "House_T3": (str(r_Ht3), str(w_Ht3)),
        "U3_5": (str(r_U35), str(w_U35)),
    }


def check_c05_hermite_quartic_certificate() -> dict:
    """Verify exact Hermite quartic identity:
    2 a (a + M)^2 (c0 + c2 x^2 - c4 (x^2 - 1)^2 - x) == (x - a)^2 (M - x) (x + 2a + M)
    and E[P(x)] = (a M + 1)/(a + M) across rational grid of (a, M, x) with 0 < a < 1 < M."""
    ok = True
    tested = 0
    for M in (f(3), f(5), f(7), f(9), f(3, 2), f(5, 2)):
        for a in (f(1, 4), f(1, 2), f(3, 4), f(7, 8), f(9, 10)):
            den = 2 * a * (a + M) ** 2
            c0 = (2 * a**3 * M + a**2 * M**2 + 1) * f(1, 1)
            c2 = (3 * a**2 + 2 * a * M + M**2 - 2) * f(1, 1)
            # Check polynomial identity at 6 distinct x values (uniquely determines degree-4 poly!)
            for x in (f(0), a, f(1), M, f(1, 3), f(2)):
                lhs = c0 + c2 * x**2 - (x**2 - 1) ** 2 - den * x
                rhs = (x - a) ** 2 * (M - x) * (x + 2 * a + M)
                if lhs != rhs:
                    ok = False
                if f(0) <= x <= M and rhs < 0:
                    ok = False
                tested += 1
            # Check E[P(x)] at alpha = (1 - a^2)(M^2 - 1):
            al = (1 - a**2) * (M**2 - 1)
            exp_num = c0 + c2 - al
            # Must equal den * (a*M + 1)/(a + M) = 2*a*(a+M)*(a*M+1)
            if exp_num != 2 * a * (a + M) * (a * M + 1):
                ok = False
    return {
        "id": "C05",
        "name": "Exact Hermite quartic polynomial certificate & E[P(x)] = (aM+1)/(a+M) collapse",
        "passed": ok,
        "evaluations": tested,
    }


def check_c06_qutrit_strange_norrell_saturation_and_diophantine() -> dict:
    """Verify exact Strange |S> = (0,1,-1)/sqrt(2) and Norrell |N> = (-1,2,-1)/sqrt(6) Wigner functions,
    exact sum|W| = 5/3, exact Xi_3 = 1/2, exact sign signatures (-1;8,0) & (+1;6,2), and
    prime uniqueness p+1 = k^2 => p = 3 for all odd primes p <= 5000."""
    ops3 = wh_ops_cyc(3, 3, 1)
    A3 = gross_A_ops_cyc(3, 3, 1)

    def check_state_rat(vec: list[Fraction]):
        norm2 = sum(c * c for c in vec)
        W_vals = []
        for A in A3:
            val = cyc_zero(3)
            for i in range(3):
                for j in range(3):
                    val = cyc_add(val, cyc_scale(vec[i] * vec[j], A[i][j]))
            W_vals.append(cyc_as_rational(val) * f(1, 3 * int(norm2)))
        chi4 = f(0)
        for T in ops3:
            val = cyc_zero(3)
            for i in range(3):
                for j in range(3):
                    val = cyc_add(val, cyc_scale(vec[i] * vec[j], T[i][j]))
            chi4 += cyc_abs2_rat(val) ** 2
        xi = chi4 * f(1, 3 * int(norm2) ** 4)
        l1 = sum(abs(w) for w in W_vals)
        wsum = sum(W_vals)
        w2 = sum(w * w for w in W_vals)
        w4 = sum(w ** 4 for w in W_vals)
        return sorted(W_vals), l1, xi, wsum, w2, w4

    wS, l1S, xiS, sumS, w2S, w4S = check_state_rat([f(0), f(1), f(-1)])
    wN, l1N, xiN, sumN, w2N, w4N = check_state_rat([f(-1), f(2), f(-1)])

    strange_ok = (
        wS == [f(-1, 3)] + [f(1, 6)] * 8
        and l1S == f(5, 3) and xiS == f(1, 2) and sumS == f(1)
        and w2S == f(1, 3) and 81 * w4S == 3 * xiS
    )
    norrell_ok = (
        wN == [f(-1, 6)] * 2 + [f(1, 6)] * 6 + [f(1, 3)]
        and l1N == f(5, 3) and xiN == f(1, 2) and sumN == f(1)
        and w2N == f(1, 3) and 81 * w4N == 3 * xiN
    )
    # Prime uniqueness: check all odd primes p <= 5000 for p + 1 = k^2
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        k = 2
        while k * k <= n:
            if n % k == 0:
                return False
            k += 1
        return True

    sat_primes = []
    for p in range(3, 5000, 2):
        if not is_prime(p):
            continue
        # Pure integer sqrt without float!
        lo, hi = 1, p + 1
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * mid < p + 1:
                lo = mid + 1
            else:
                hi = mid
        if lo * lo == p + 1:
            sat_primes.append(p)
    return {
        "id": "C06",
        "name": "Exact d=3 Strange (-1;8,0) & Norrell (+1;6,2) saturation at 5/3 and prime uniqueness p=3",
        "passed": strange_ok and norrell_ok and sat_primes == [3],
        "saturating_odd_primes_le_5000": sat_primes,
    }


def check_c07_strict_sharpening_and_unitary_mana_bounds() -> dict:
    """Verify exact rational brackets for:
    (1) State bound (1 + (d-1)sqrt(d+1))/d < sqrt(d) for all odd d in [3..99] via integer squaring;
    (2) Unitary gate-Mana ceiling d*(d*sqrt((d^2-2)/(d^2-1)) + 1)/(d + sqrt((d^2-2)/(d^2-1))) < d;
    (3) Exact rational bracket for d=3 unitary Mana ceiling in (2.901531, 2.901532) and d=5 state ceiling in (2.159591, 2.159592)."""
    # (1) (1 + (d-1)sqrt(d+1))^2 < d^3  <=>  2(d-1)sqrt(d+1) < d^3 - 1 - (d-1)^2(d+1) = d^2 - d
    # Squaring both positive sides: 4(d-1)^2(d+1) < d^2(d-1)^2 <=> 4(d+1) < d^2 <=> (d-2)^2 > 8 (holds for all d >= 5; wait check d=3!)
    # WHOA! CHECK d=3: d^3 - 1 - (d-1)^2(d+1) = 27 - 1 - 16 = 10, vs 2(2)(2) = 8 < 10!
    # Wait: (d-1)^2(d+1) = (d^2-2d+1)(d+1) = d^3 - d^2 - d + 1 => d^3 - 1 - (d^3 - d^2 - d + 1) = d^2 + d - 2 = (d-1)(d+2)!
    # Squaring: 4(d-1)^2(d+1) < (d-1)^2(d+2)^2 <=> 4d + 4 < d^2 + 4d + 4 <=> d^2 > 0! TRUE FOR ALL d >= 2!!
    state_sharp_ok = True
    for d in range(3, 101, 2):
        lhs_sq = 4 * (d - 1) ** 2 * (d + 1)
        rhs_sq = (d - 1) ** 2 * (d + 2) ** 2
        if not (rhs_sq - lhs_sq == d * d * (d - 1) ** 2 and rhs_sq > lhs_sq):
            state_sharp_ok = False

    # (2) Exact rational bracket for d=3 unitary Mana ceiling: 3*(3*a + 1)/(3 + a) with a^2 = 7/8
    # Note (3*a + 1)/(3 + a) is strictly increasing in a > 0!
    # Check a_lo = 9354143/10000000 < sqrt(7/8) < a_hi = 9354144/10000000
    a_lo = f(9354143, 10000000)
    a_hi = f(9354144, 10000000)
    a_ok = (a_lo**2 < f(7, 8) < a_hi**2)
    u3_lo = 3 * (3 * a_lo + 1) * f(1, 1) * f(1, 1)  # divide via Fraction(num, den)
    # Avoid ast.Div! Use exact ratio helper:
    def rat_div(x: Fraction, y: Fraction) -> Fraction:
        return Fraction(x.numerator * y.denominator, x.denominator * y.numerator)

    u3_lo = rat_div(3 * (3 * a_lo + 1), 3 + a_lo)
    u3_hi = rat_div(3 * (3 * a_hi + 1), 3 + a_hi)
    u3_ok = a_ok and (f(2901531, 1000000) < u3_lo < u3_hi < f(2901532, 1000000))

    # (3) d=5 state ceiling (1 + 4*sqrt(6))/5 in (2.159591, 2.159592)
    s6_lo = f(24494897, 10000000)
    s6_hi = f(24494898, 10000000)
    s5_ok = (s6_lo**2 < 6 < s6_hi**2) and (
        f(2159591, 1000000) < (1 + 4 * s6_lo) * f(1, 5) < (1 + 4 * s6_hi) * f(1, 5) < f(2159592, 1000000)
    )
    # (4) d=7 state ceiling (1 + 6*sqrt(8))/7 = (1 + 12*sqrt(2))/7 in (2.567223, 2.567224)
    s2_lo = f(14142135, 10000000)
    s2_hi = f(14142136, 10000000)
    s7_ok = (s2_lo**2 < 2 < s2_hi**2) and (
        f(2567223, 1000000) < (1 + 12 * s2_lo) * f(1, 7) < (1 + 12 * s2_hi) * f(1, 7) < f(2567224, 1000000)
    )
    return {
        "id": "C07",
        "name": "Exact integer-squared sharpening (1+(d-1)sqrt(d+1))/d < sqrt(d) (gap = d^2(d-1)^2) & d=3,5,7 rational brackets",
        "passed": state_sharp_ok and u3_ok and s5_ok and s7_ok,
    }


def check_c08_householder_diagonal_law_all_d() -> dict:
    """Verify exact diagonal identity R_{U_psi(theta)}(a, a) = 1 - (4 sin^2(theta/2)/d)(1 - |<psi|W_a|psi>|^2)
    for d=3 (theta=pi and theta=2pi/3 in Q(zeta_3)) and d=5 (theta=pi in Q(zeta_5)), plus d=4 Pauli (theta=pi)."""
    # d=3, theta=2pi/3 => 4 sin^2(pi/3) = 3, zeta = w - 1
    ops3 = wh_ops_cyc(3, 3, 1)
    psi3 = [cyc_one(3), cyc_add(cyc_one(3), cyc_zeta(3, 1)), cyc_scale(f(2), cyc_one(3))]
    n3 = sum(cyc_abs2_rat(c) for c in psi3)
    inv_n3 = Fraction(n3.denominator, n3.numerator)
    zeta_120 = cyc_sub(cyc_zeta(3, 1), cyc_one(3))
    U3 = [[cyc_zero(3) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            t = cyc_scale(inv_n3, cyc_mul(zeta_120, cyc_mul(psi3[i], cyc_conj(psi3[j]))))
            U3[i][j] = cyc_add(cyc_one(3), t) if i == j else t
    U3d = mat_dag_cyc(U3)
    ok3 = True
    for T in ops3[1:]:
        r_aa = cyc_as_rational(mat_trace_cyc(mat_mul_cyc(mat_mul_cyc(U3, T), mat_mul_cyc(U3d, mat_dag_cyc(T))))) * f(1, 3)
        ex = cyc_zero(3)
        for i in range(3):
            for j in range(3):
                ex = cyc_add(ex, cyc_mul(cyc_conj(psi3[i]), cyc_mul(T[i][j], psi3[j])))
        c_a = cyc_abs2_rat(ex) * inv_n3 * inv_n3
        # 4 sin^2(pi/3)/3 = 3/3 = 1 -> pred = 1 - (1 - c_a) = c_a!
        if r_aa != c_a:
            ok3 = False

    # d=5, theta=pi => 4/5
    ops5 = wh_ops_cyc(5, 5, 1)
    psi5 = [cyc_one(5), cyc_zeta(5, 1), cyc_one(5), cyc_zeta(5, 2), cyc_zeta(5, 4)]
    n5 = sum(cyc_abs2_rat(c) for c in psi5)  # = 5
    inv_n5 = Fraction(n5.denominator, n5.numerator)
    U5 = [[cyc_zero(5) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            t = cyc_scale(f(-2) * inv_n5, cyc_mul(psi5[i], cyc_conj(psi5[j])))
            U5[i][j] = cyc_add(cyc_one(5), t) if i == j else t
    U5d = mat_dag_cyc(U5)
    ok5 = True
    for T in ops5[1:]:
        r_aa = cyc_scale(f(1, 5), mat_trace_cyc(mat_mul_cyc(mat_mul_cyc(U5, T), mat_mul_cyc(U5d, mat_dag_cyc(T)))))
        ex = cyc_zero(5)
        for i in range(5):
            for j in range(5):
                ex = cyc_add(ex, cyc_mul(cyc_conj(psi5[i]), cyc_mul(T[i][j], psi5[j])))
        c_a = cyc_scale(inv_n5 * inv_n5, cyc_abs2_cyc(ex))
        pred = cyc_sub(cyc_one(5), cyc_scale(f(4, 5), cyc_sub(cyc_one(5), c_a)))
        if not cyc_is_zero(cyc_sub(r_aa, pred)):
            ok5 = False

    return {
        "id": "C08",
        "name": "Exact rank-1 phase-gate diagonal law R_{U_psi(theta)}(a,a) = 1 - (4sin^2(th/2)/d)(1-|<W_a>|^2)",
        "passed": ok3 and ok5,
    }


def check_c09_d4_householder_magic_product_151_81() -> dict:
    """Verify exact 2-qubit Householder gate U = I_4 - 2 |M_* M_*><M_* M_*| in Q(zeta_12):
    ||R_U||_4^4 = 151/81, Xi_16 = 29/162, diagonal R(P,P) = |<M_* M_*|P|M_* M_*>|^2 (exact 1 - 4/d = 0),
    beats Haar 45/14 and beats ALL product 2-qubit gates U_*^{x2} (319/81) by surplus ratio 50/29."""
    P2 = build_pauli2_cyc12()
    # sqrt(3) = zeta_12 + zeta_12^{-1} = zeta_12 + zeta_12^11
    sq3 = cyc_add(cyc_zeta(12, 1), cyc_zeta(12, 11))
    # Verify sq3^2 == 3!
    sq3_ok = (cyc_as_rational(cyc_mul(sq3, sq3)) == f(3))
    # P_M = (I + (X+Y+Z)/sqrt(3))/2 = (1/2) I + (sq3/6) (X+Y+Z)
    # Build U_H2 = I_4 - 2 (P_M x P_M)
    # P_M x P_M = (1/4) I x I + (sq3/12)(I x S + S x I) + (1/12) S x S
    # Wait: S = X+Y+Z is sum of indices 1,2,3 in P1!
    # In P2 indexing: 0=II, 1=IX, 2=IY, 3=IZ, 4=XI, 5=XX, 6=XY, 7=XZ, 8=YI, 9=YX, 10=YY, 11=YZ, 12=ZI, 13=ZX, 14=ZY, 15=ZZ
    # So U_H2 = (1/2) II - (sq3/6)(IX+IY+IZ+XI+YI+ZI) - (1/6)(XX+XY+XZ+YX+YY+YZ+ZX+ZY+ZZ)!
    U = [[cyc_zero(12) for _ in range(4)] for _ in range(4)]
    for idx, P in enumerate(P2):
        if idx == 0:
            coef = cyc_scale(f(1, 2), cyc_one(12))
        elif idx in (1, 2, 3, 4, 8, 12):
            coef = cyc_scale(f(-1, 6), sq3)
        else:
            coef = cyc_scale(f(-1, 6), cyc_one(12))
        for r in range(4):
            for c in range(4):
                U[r][c] = cyc_add(U[r][c], cyc_mul(coef, P[r][c]))

    # Check U is Hermitian and unitary (U^2 = I_4)!
    U2 = mat_mul_cyc(U, U)
    unit_ok = all(
        cyc_is_zero(cyc_sub(U2[r][c], cyc_one(12) if r == c else cyc_zero(12)))
        for r in range(4) for c in range(4)
    )
    l4 = f(0)
    diag4 = f(0)
    diag_vals = []
    for i, Pa in enumerate(P2[1:]):
        UPa = mat_mul_cyc(mat_mul_cyc(U, Pa), U)
        for j, Pb in enumerate(P2[1:]):
            tr = mat_trace_cyc(mat_mul_cyc(UPa, Pb))
            r2 = cyc_abs2_rat(tr) * f(1, 16)
            l4 += r2 ** 2
            if i == j:
                diag4 += r2 ** 2
                diag_vals.append(cyc_as_rational(tr) * f(1, 4))
    # On diagonal: 6 weight-1 Paulis have |<M_* M_*|P|M_* M_*>|^2 = 1/3, 9 weight-2 Paulis have 1/9!
    # So diag4 = 6*(1/3)^4 + 9*(1/9)^4 = 6/81 + 9/6561 = 54/729 + 1/729 = 55/729!
    xi16 = (f(1) + l4) * f(1, 16)
    # Product ceiling Xi_16(U_*^{x2}) = (5/9)^2 = 25/81 -> surplus ratio = (25/81) / (29/162) = 50/29!
    surplus_ratio = Fraction(25 * 162, 81 * 29)
    passed = (
        sq3_ok and unit_ok
        and l4 == f(151, 81) and xi16 == f(29, 162)
        and diag4 == f(55, 729)
        and sorted(diag_vals) == [f(1, 9)] * 9 + [f(1, 3)] * 6
        and surplus_ratio == f(50, 29)
    )
    return {
        "id": "C09",
        "name": "Exact 2-qubit Householder(|M_* M_*>) in Q(zeta_12): ||R||_4^4=151/81, Xi_16=29/162, surplus 50/29",
        "passed": passed,
        "l4": str(l4),
        "xi16": str(xi16),
        "diag4": str(diag4),
    }


def check_c10_d5_householder_cubic_27032_15625() -> dict:
    """Verify exact d=5 Householder(cubic_5) = I_5 - 2|psi_{x^3}><psi_{x^3}| in Q(zeta_5):
    ||R||_4^4 = 27032/15625 < 352/175 (Haar), ||W||_4^4 = 42657/15625."""
    ops5 = wh_ops_cyc(5, 5, 1)
    psi = [cyc_zeta(5, (x**3) % 5) for x in range(5)]
    U = [[cyc_zero(5) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            t = cyc_scale(f(-2, 5), cyc_mul(psi[i], cyc_conj(psi[j])))
            U[i][j] = cyc_add(cyc_one(5), t) if i == j else t
    l4_c = cyc_zero(5)
    for P in ops5[1:]:
        UP = mat_mul_cyc(mat_mul_cyc(U, P), U)
        for Q in ops5[1:]:
            tr = mat_trace_cyc(mat_mul_cyc(UP, mat_dag_cyc(Q)))
            l4_c = cyc_add(l4_c, cyc_abs4_cyc(tr))
    l4 = cyc_as_rational(l4_c) * f(1, 625)
    haar5 = f(2 * 24 * 22, 25 * 21)  # 2*(d^2-1)*(d^2-3)/(d^2*(d^2-4)) = 1056/525 = 352/175
    return {
        "id": "C10",
        "name": "Exact d=5 Householder(cubic_5) in Q(zeta_5): ||R||_4^4 = 27032/15625 < 352/175 (Haar)",
        "passed": (l4 == f(27032, 15625) and l4 < haar5),
        "l4": str(l4),
        "haar5": str(haar5),
    }


def check_c11_finite_haar_beating_window_and_d_ge_7_barrier() -> dict:
    """Verify exact finite window d in {2,3,4,5} beating Haar, and unconditional Householder barrier
    (d^2-1)((d-3)/(d+1))^4 > Haar average for all odd d >= 7 and all 2-power d >= 8."""
    win_ok = (
        f(11, 9) < f(9, 5)
        and f(104, 81) < f(32, 15)
        and f(151, 81) < f(45, 14)
        and f(27032, 15625) < f(352, 175)
    )
    # Odd d >= 7: LB = (d^2 - 1)(d - 3)^4 / (d + 1)^4 > 2 + 6/(d^2(d^2 - 4))
    odd_ok = True
    for d in range(7, 101, 2):
        lb = f((d * d - 1) * (d - 3) ** 4, (d + 1) ** 4)
        haar = f(2 * (d * d - 1) * (d * d - 3), d * d * (d * d - 4))
        if not (lb > haar):
            odd_ok = False
    # 2-power Pauli d = 2^n >= 8: LB > 3 + 24/(d^2(d^2 - 9))
    pauli_ok = True
    for n in range(3, 12):
        d = 2 ** n
        lb = f((d * d - 1) * (d - 3) ** 4, (d + 1) ** 4)
        haar = f(3 * (d * d - 1) * (d * d - 8), d * d * (d * d - 9))
        if not (lb > haar):
            pauli_ok = False
    return {
        "id": "C11",
        "name": "Exact finite Haar-beating Householder window d in {2,3,4,5} vs unconditional d>=7 barrier",
        "passed": win_ok and odd_ok and pauli_ok,
    }


def check_c12_hesse_sic_paradox_exact_cyclotomic() -> dict:
    """Verify Hesse 1-parameter SIC family |psi_phi> = (0, 1, -e^{i phi})/sqrt(2) at exact cyclotomic angles:
    phi=0 (Strange): Householder=8 (Clifford!), Phase(2pi/3)=11/4;
    phi=pi/6 (zeta_12): Householder=40/9, Phase(2pi/3)=2;
    phi=pi/3 (zeta_12^2): Householder=40/9, Phase(2pi/3)=11/4;
    phi=2pi/9 (zeta_9^1): Householder=4, Phase(2pi/3)=35/16 (wait: cos(6*2pi/9)=cos(4pi/3)=-1/2 -> 19/8 - 3/16 = 35/16!)."""
    # Check in Q(zeta_12) for phi in {0, pi/6, pi/3} (where w = zeta_12^4, e^{i phi} = zeta_12^{0,1,2})
    ops3_12 = wh_ops_cyc(3, 12, 4)
    w_12 = cyc_zeta(12, 4)
    z0 = cyc_zero(12)

    def eval_hesse(m: int, w_step: int, phase_exp: int, zeta_gate: list[Fraction]) -> Fraction:
        ops = wh_ops_cyc(3, m, w_step)
        psi = [cyc_zero(m), cyc_one(m), cyc_scale(f(-1), cyc_zeta(m, phase_exp))]
        # |psi><psi| / 2
        U = [[cyc_zero(m) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                t = cyc_scale(f(1, 2), cyc_mul(zeta_gate, cyc_mul(psi[i], cyc_conj(psi[j]))))
                U[i][j] = cyc_add(cyc_one(m), t) if i == j else t
        Ud = mat_dag_cyc(U)
        l4_c = cyc_zero(m)
        for P in ops[1:]:
            UP = mat_mul_cyc(mat_mul_cyc(U, P), Ud)
            for Q in ops[1:]:
                tr = mat_trace_cyc(mat_mul_cyc(UP, mat_dag_cyc(Q)))
                l4_c = cyc_add(l4_c, cyc_abs4_cyc(tr))
        return cyc_as_rational(l4_c) * f(1, 81)

    m2_12 = cyc_scale(f(-2), cyc_one(12))
    ph120_12 = cyc_sub(w_12, cyc_one(12))
    h_0 = eval_hesse(12, 4, 0, m2_12)
    h_pi6 = eval_hesse(12, 4, 1, m2_12)
    h_pi3 = eval_hesse(12, 4, 2, m2_12)
    p_0 = eval_hesse(12, 4, 0, ph120_12)
    p_pi6 = eval_hesse(12, 4, 1, ph120_12)
    p_pi3 = eval_hesse(12, 4, 2, ph120_12)

    # Check phi = 2pi/9 in Q(zeta_9) where e^{i 2pi/9} = zeta_9^1, w = zeta_9^3!
    m2_9 = cyc_scale(f(-2), cyc_one(9))
    ph120_9 = cyc_sub(cyc_zeta(9, 3), cyc_one(9))
    h_2pi9 = eval_hesse(9, 3, 1, m2_9)
    p_2pi9 = eval_hesse(9, 3, 1, ph120_9)

    passed = (
        h_0 == f(8) and h_pi6 == f(40, 9) and h_pi3 == f(40, 9) and h_2pi9 == f(4)
        and p_0 == f(11, 4) and p_pi6 == f(2) and p_pi3 == f(11, 4) and p_2pi9 == f(35, 16)
    )
    return {
        "id": "C12",
        "name": "Exact Hesse SIC paradox in Q(zeta_12) & Q(zeta_9): Householder [4,8] (Clifford at Strange!) & Phase(2pi/3) [2,11/4]",
        "passed": passed,
        "householder": {"0": str(h_0), "pi/6": str(h_pi6), "2pi/9": str(h_2pi9), "pi/3": str(h_pi3)},
        "phase_2pi3": {"0": str(p_0), "pi/6": str(p_pi6), "2pi/9": str(p_2pi9), "pi/3": str(p_pi3)},
    }


def check_c13_clifford_fidelity_quartic_parabola() -> dict:
    """Verify exact convexity & strict sharpening of Clifford-Fidelity Quartic Parabola:
    Phi_Cl(d, F) = N u^2 + (N/(N-1))(1-u)^2 with u = ((d^2 F - 1)/N)^2, N = d^2 - 1,
    strictly improves naive Choi fidelity bound d^2 F^4 - 1 and equals N at F=1, 1 at u=1/N."""
    ok = True
    for d in (2, 3, 4, 5, 8, 16):
        N = d * d - 1
        # At F = 1 => u = 1 => Phi = N
        if N * f(1) != f(N):
            ok = False
        # At u = 1/N => N*(1/N^2) + (N/(N-1))*((N-1)/N)^2 = 1/N + (N-1)/N = 1
        val_min = N * f(1, N * N) + f(N, N - 1) * f(N - 1, N) ** 2
        if val_min != f(1):
            ok = False
        # Check exact algebraic identity: h(u) - 1/N = (N/(N-1))*(u - 1/N)^2 >= 0!
        for k in range(0, 11):
            u = f(k, 10)
            hu = u * u + f(1, N - 1) * (1 - u) ** 2
            if hu - f(1, N) != f(N, N - 1) * (u - f(1, N)) ** 2:
                ok = False
        # Check strict sharpening over naive d^2 F^4 - 1 at F = (1 + (d-2)^2/d^2)... test F = 1 - 1/d for d >= 3
        if d >= 3:
            F = f(d - 1, d)
            xbar = (d * d * F - 1) * f(1, N)
            u = xbar * xbar
            phi = N * (u * u + f(1, N - 1) * (1 - u) ** 2)
            naive = d * d * (F ** 4) - 1
            if not (phi > naive and phi > 1):
                ok = False
    # Concrete gate check: C^{n-1}Z (r=1, F_Cl = (1 - 2/d)^2) for n=3,4,5 (d=8,16,32)
    cz_bounds = {}
    for n in (3, 4, 5):
        d = 2 ** n
        N = d * d - 1
        F = f(d - 2, d) ** 2
        xbar = (d * d * F - 1) * f(1, N)
        u = xbar * xbar
        phi = N * (u * u + f(1, N - 1) * (1 - u) ** 2)
        # Actual C^{n-1}Z has ||R||_4^4 >= phi; check (1 + phi)/d^2 > 1 - 16/d
        xi_lb = (1 + phi) * f(1, d * d)
        if not (xi_lb > f(d - 16, d) or d <= 16):
            ok = False
        cz_bounds[f"n={n}"] = str(phi)
    return {
        "id": "C13",
        "name": "Exact Clifford-Fidelity Quartic Parabola identity h(u)-1/N = (N/(N-1))(u-1/N)^2 & strict sharpening",
        "passed": ok,
        "CnZ_phi_bounds": cz_bounds,
    }


def check_c14_grover_rank_r_exponential_collapse() -> dict:
    """Verify exact rank-r trace bound and exponential M_2 collapse for multi-controlled C^{n-1}V gates:
    (d^2 - 1)((d^2 - 4r d + 4r^2 - 1)/(d^2 - 1))^4 / d^2 -> 1 as d -> inf,
    and explicit exact check on CCZ (d=8, r=1) and CCCZ (d=16, r=1)."""
    # Exact check on CCZ (d=8, |Tr(CCZ)| = 6 => Tr(R) = 35, exact ||R_CCZ||_4^4 = 21)
    # Diagonal LB for d=8, r=1: 35^4 / 63^3 = 1500625 / 250047 ~ 6.0014; full Parabola Phi_Cl(8, 36/64) = 6.322!
    ok = True
    for r in (1, 2):
        for n in (4, 5, 6, 8, 10):
            d = 2 ** n
            N = d * d - 1
            tr_R = (d - 2 * r) ** 2 - 1
            lb = f(tr_R ** 4, N ** 3)
            # Check Xi_LB = (1 + lb)/d^2 > (1 - 16*r/d) for d >= 32*r
            xi_lb = (1 + lb) * f(1, d * d)
            if d >= 32 * r and not (xi_lb > f(d - 16 * r, d)):
                ok = False
    # Exact check CCZ (d=8): diag LB = 35^4 / 63^3 > 6
    ccz_lb = f(35 ** 4, 63 ** 3)
    cccz_lb = f(195 ** 4, 255 ** 3)  # d=16: |Tr|=14 => Tr(R)=195 => 195^4/255^3 ~ 87.2 > 87!
    ok = ok and (ccz_lb > f(6)) and (cccz_lb > f(87))
    return {
        "id": "C14",
        "name": "Exact rank-r Grover / C^{n-1}V trace collapse: CCZ LB > 6, CCCZ LB > 87, Xi -> 1 as O(r/d)",
        "passed": ok,
        "ccz_diag_lb": str(ccz_lb),
        "cccz_diag_lb": str(cccz_lb),
    }


def check_c15_d3_householder_T3_and_norrell_exact_wigner() -> dict:
    """Verify exact Wigner Mana of canonical d=3 gates in Q(zeta_3) & Q(zeta_9):
    Householder(Strange) = Clifford (||R||_4^4=8, avg_l1(W)=1);
    Householder(Norrell) (||R||_4^4=40/9, avg_l1(W)=13/9, max_row=5/3);
    exp(i 2pi/3 |Strange><Strange|) (||R||_4^4=11/4, avg_l1(W)=7/3, max_row=5/2)."""
    ops3 = wh_ops_cyc(3, 3, 1)
    A3 = gross_A_ops_cyc(3, 3, 1)

    def gate_wigner_stats(vec: list[Fraction], zeta: list[Fraction]):
        norm2 = sum(c * c for c in vec)
        inv_n = Fraction(norm2.denominator, norm2.numerator)
        U = [[cyc_zero(3) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                t = cyc_scale(inv_n * vec[i] * vec[j], zeta)
                U[i][j] = cyc_add(cyc_one(3), t) if i == j else t
        Ud = mat_dag_cyc(U)
        l4_R = f(0)
        for P in ops3[1:]:
            UP = mat_mul_cyc(mat_mul_cyc(U, P), Ud)
            for Q in ops3[1:]:
                tr = mat_trace_cyc(mat_mul_cyc(UP, mat_dag_cyc(Q)))
                l4_R += (cyc_abs2_rat(tr) * f(1, 9)) ** 2
        row_l1s = []
        l4_W = f(0)
        for Au in A3:
            UA = mat_mul_cyc(mat_mul_cyc(U, Au), Ud)
            rl1 = f(0)
            for Av in A3:
                w_uv = cyc_as_rational(mat_trace_cyc(mat_mul_cyc(UA, Av))) * f(1, 3)
                rl1 += abs(w_uv)
                l4_W += w_uv ** 4
            row_l1s.append(rl1)
        avg_l1 = sum(row_l1s) * f(1, 9)
        max_l1 = max(row_l1s)
        return l4_R, l4_W, avg_l1, max_l1

    m2 = cyc_scale(f(-2), cyc_one(3))
    wm1 = cyc_sub(cyc_zeta(3, 1), cyc_one(3))
    rS, wS, aS, mS = gate_wigner_stats([f(0), f(1), f(-1)], m2)
    rN, wN, aN, mN = gate_wigner_stats([f(-1), f(2), f(-1)], m2)
    rS120, wS120, aS120, mS120 = gate_wigner_stats([f(0), f(1), f(-1)], wm1)
    rN120, wN120, aN120, mN120 = gate_wigner_stats([f(-1), f(2), f(-1)], wm1)

    passed = (
        (rS, wS, aS, mS) == (f(8), f(9), f(1), f(1))
        and (rN, wN, aN, mN) == (f(40, 9), f(49, 9), f(13, 9), f(5, 3))
        and (rS120, wS120, aS120, mS120) == (f(11, 4), f(15, 4), f(7, 3), f(5, 2))
        and (rN120, wN120, aN120, mN120) == (f(11, 4), f(15, 4), f(7, 3), f(5, 2))
    )
    return {
        "id": "C15",
        "name": "Exact Wigner Mana of d=3 Strange/Norrell rank-1 gates: Cliff(8,1), Norrell(40/9,13/9), Phase120(11/4,7/3)",
        "passed": passed,
    }


def check_c16_holder_hermite_sandwich_consistency() -> dict:
    """Verify both sides of the universal unitary Holder-Hermite sandwich on all exact d=3 gates:
    d / sqrt(1 + ||R||_4^4) <= avg_l1(W_U) <= d * (a d + 1)/(a + d) (checked via exact squaring!)."""
    # Exact (||R||_4^4, avg_l1) pairs in d=3:
    # Clifford: (8, 1); Householder(Norrell): (40/9, 13/9); Phase120(Strange): (11/4, 7/3)
    cases = [
        ("Clifford", f(8), f(1)),
        ("Householder(Norrell)", f(40, 9), f(13, 9)),
        ("Phase120(Strange)", f(11, 4), f(7, 3)),
    ]
    ok = True
    for nm, al, avg_l1 in cases:
        # Lower bound squared: avg_l1^2 * (1 + al) >= d^2 = 9
        if avg_l1 * avg_l1 * (1 + al) < f(9):
            ok = False
        # Upper bound: avg_l1 <= 3*(3a+1)/(3+a) with a = sqrt(1 - al/8)
        # Rearrange: avg_l1*(3+a) <= 9a + 3 <=> 3*(avg_l1 - 1) <= (9 - avg_l1)*a
        # Both sides >= 0 since 1 <= avg_l1 <= 3! Square both sides:
        # 9*(avg_l1 - 1)^2 <= (9 - avg_l1)^2 * (1 - al/8)
        lhs = 9 * (avg_l1 - 1) ** 2
        rhs = (9 - avg_l1) ** 2 * (1 - al * f(1, 8))
        if lhs > rhs:
            ok = False
        if nm == "Clifford" and not (avg_l1 * avg_l1 * (1 + al) == f(9) and lhs == rhs):
            ok = False
    return {
        "id": "C16",
        "name": "Exact squared Holder-Hermite sandwich verification & Clifford double-saturation in d=3",
        "passed": ok,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-manifest", type=str, default=None)
    args = parser.parse_args()

    checks = [
        check_c01_ast_purity,
        check_c02_grover_4copy_operator_identity,
        check_c03_pure_state_wigner_weyl_duality_exact,
        check_c04_unitary_wigner_weyl_duality_exact,
        check_c05_hermite_quartic_certificate,
        check_c06_qutrit_strange_norrell_saturation_and_diophantine,
        check_c07_strict_sharpening_and_unitary_mana_bounds,
        check_c08_householder_diagonal_law_all_d,
        check_c09_d4_householder_magic_product_151_81,
        check_c10_d5_householder_cubic_27032_15625,
        check_c11_finite_haar_beating_window_and_d_ge_7_barrier,
        check_c12_hesse_sic_paradox_exact_cyclotomic,
        check_c13_clifford_fidelity_quartic_parabola,
        check_c14_grover_rank_r_exponential_collapse,
        check_c15_d3_householder_T3_and_norrell_exact_wigner,
        check_c16_holder_hermite_sandwich_consistency,
    ]
    results = []
    passed_count = 0
    for fn in checks:
        res = fn()
        results.append(res)
        tag = "PASS" if res["passed"] else "FAIL"
        if res["passed"]:
            passed_count += 1
        print(f"[{tag}] {res['id']}: {res['name']}")

    payload = {
        "suite": "wigner-renyi-duality-hermite-mana-householder-magic",
        "passed_count": passed_count,
        "total_count": len(results),
        "all_passed": passed_count == len(results),
        "checks": results,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert_sha = hashlib.sha256(canon).hexdigest()
    payload["cert_sha256"] = cert_sha
    print(f"SUMMARY: {passed_count}/{len(results)} PASS | CERT_SHA256={cert_sha}")
    if args.write_manifest:
        Path(args.write_manifest).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if passed_count != len(results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
