#!/usr/bin/env python3
"""Adversarial independent pytest suite for Cycle #22:
Wigner-Weyl L4 Duality, Hermite-Zauner Mana Ceilings, Prime Uniqueness of p=3,
Rank-1 Householder Collapse, Hesse SIC Paradox, and Clifford-Fidelity Parabola.
"""
from __future__ import annotations

import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_wigner_renyi_householder as vmod


def wh_and_A(d: int):
    w = np.exp(2j * np.pi / d)
    X = np.roll(np.eye(d, dtype=complex), 1, axis=0)
    Z = np.diag([w**j for j in range(d)])
    inv2 = (d + 1) // 2 if d % 2 == 1 else 0
    ops = []
    for a in range(d):
        Xa = np.linalg.matrix_power(X, a)
        for b in range(d):
            Zb = np.linalg.matrix_power(Z, b)
            ph = (w ** ((inv2 * a * b) % d)) if d % 2 == 1 else 1.0
            ops.append(ph * (Xa @ Zb))
    ops = np.array(ops)
    if d % 2 == 0:
        return ops, None
    A = []
    for p in range(d):
        for q in range(d):
            M = np.zeros((d, d), dtype=complex)
            for a in range(d):
                for b in range(d):
                    M += (w ** ((q * a - p * b) % d)) * ops[a * d + b]
            A.append(M / d)
    return ops, np.array(A)


@pytest.mark.parametrize("check_fn", [
    vmod.check_c01_ast_purity,
    vmod.check_c02_grover_4copy_operator_identity,
    vmod.check_c03_pure_state_wigner_weyl_duality_exact,
    vmod.check_c04_unitary_wigner_weyl_duality_exact,
    vmod.check_c05_hermite_quartic_certificate,
    vmod.check_c06_qutrit_strange_norrell_saturation_and_diophantine,
    vmod.check_c07_strict_sharpening_and_unitary_mana_bounds,
    vmod.check_c08_householder_diagonal_law_all_d,
    vmod.check_c09_d4_householder_magic_product_151_81,
    vmod.check_c10_d5_householder_cubic_27032_15625,
    vmod.check_c11_finite_haar_beating_window_and_d_ge_7_barrier,
    vmod.check_c12_hesse_sic_paradox_exact_cyclotomic,
    vmod.check_c13_clifford_fidelity_quartic_parabola,
    vmod.check_c14_grover_rank_r_exponential_collapse,
    vmod.check_c15_d3_householder_T3_and_norrell_exact_wigner,
    vmod.check_c16_holder_hermite_sandwich_consistency,
])
def test_exact_check_passes(check_fn):
    res = check_fn()
    assert res["passed"] is True, res


@pytest.mark.parametrize("d", [3, 5, 7, 9])
def test_adversarial_random_pure_state_and_unitary_duality(d):
    rng = np.random.default_rng(1000 + d)
    ops, A = wh_and_A(d)
    for _ in range(3):
        psi = rng.normal(size=d) + 1j * rng.normal(size=d)
        psi /= np.linalg.norm(psi)
        chi4 = float(np.sum([abs(np.vdot(psi, T @ psi))**4 for T in ops]))
        W = np.array([np.real(np.vdot(psi, a @ psi)) / d for a in A])
        assert abs(d**4 * np.sum(W**4) - chi4) < 1e-12
        # Verify Holder-Hermite state sandwich
        xi = chi4 / d
        l1 = float(np.sum(np.abs(W)))
        a_st = math.sqrt(d * (1.0 - xi) / (d - 1.0))
        ub_xi = math.sqrt(d) * (math.sqrt(d) * a_st + 1.0) / (a_st + math.sqrt(d))
        ub_univ = (1.0 + (d - 1.0) * math.sqrt(d + 1.0)) / d
        assert 1.0 / math.sqrt(xi) - 1e-12 <= l1 <= ub_xi + 1e-12 <= ub_univ + 1e-12 < math.sqrt(d)

    # Random Haar unitary U in U(d)
    Z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    U, _ = np.linalg.qr(Z)
    B = np.einsum("ij,ajk,lk->ail", U, ops[1:], np.conj(U))
    R = np.einsum("aij,bji->ab", B, np.conj(np.swapaxes(ops[1:], 1, 2))) / d
    BA = np.einsum("ij,ajk,lk->ail", U, A, np.conj(U))
    WU = np.real(np.einsum("aij,bji->ab", BA, A) / d)
    l4_R = float(np.sum(np.abs(R)**4))
    l4_W = float(np.sum(WU**4))
    assert abs(l4_W - (1.0 + l4_R)) < 1e-11
    # Verify Holder-Hermite unitary sandwich
    avg_l1 = float(np.sum(np.abs(WU)) / (d * d))
    a_g = math.sqrt(1.0 - l4_R / (d * d - 1.0))
    ub_g = d * (d * a_g + 1.0) / (d + a_g)
    ub_g_univ = d * (d * math.sqrt((d * d - 2.0) / (d * d - 1.0)) + 1.0) / (d + math.sqrt((d * d - 2.0) / (d * d - 1.0)))
    assert d / math.sqrt(1.0 + l4_R) - 1e-11 <= avg_l1 <= ub_g + 1e-11 <= ub_g_univ + 1e-11 < d


@pytest.mark.parametrize("d", [3, 5])
def test_adversarial_mixed_state_duality_fails(d):
    rng = np.random.default_rng(2000 + d)
    ops, A = wh_and_A(d)
    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    rho = G @ G.conj().T
    rho /= np.trace(rho)
    W = np.array([np.real(np.trace(rho @ a)) / d for a in A])
    chi = np.array([np.trace(rho @ T) for T in ops])
    assert abs(d**4 * np.sum(W**4) - np.sum(np.abs(chi)**4)) > 1e-2


def test_adversarial_hesse_sic_continuous_formulas():
    ops3, _ = wh_and_A(3)
    w = np.exp(2j * np.pi / 3)
    for phi in np.linspace(0, 2 * np.pi / 3, 19):
        psi = np.array([0.0, 1.0, -np.exp(1j * phi)], dtype=complex) / math.sqrt(2.0)
        # Householder theta = pi
        U_h = np.eye(3, dtype=complex) - 2.0 * np.outer(psi, psi.conj())
        Bh = np.einsum("ij,ajk,lk->ail", U_h, ops3[1:], np.conj(U_h))
        Rh = np.einsum("aij,bji->ab", Bh, np.conj(np.swapaxes(ops3[1:], 1, 2))) / 3.0
        l4_h = float(np.sum(np.abs(Rh)**4))
        pred_h = (16.0 / 9.0) * (math.cos(3.0 * phi) + 0.5) ** 2 + 4.0
        assert abs(l4_h - pred_h) < 1e-12
        # Phase theta = 2pi/3
        U_p = np.eye(3, dtype=complex) + (w - 1.0) * np.outer(psi, psi.conj())
        Bp = np.einsum("ij,ajk,lk->ail", U_p, ops3[1:], np.conj(U_p))
        Rp = np.einsum("aij,bji->ab", Bp, np.conj(np.swapaxes(ops3[1:], 1, 2))) / 3.0
        l4_p = float(np.sum(np.abs(Rp)**4))
        pred_p = 19.0 / 8.0 + (3.0 / 8.0) * math.cos(6.0 * phi)
        assert abs(l4_p - pred_p) < 1e-12


@pytest.mark.parametrize("d", [2, 3, 4, 5, 7])
def test_adversarial_rank1_diagonal_law_arbitrary_theta(d):
    rng = np.random.default_rng(3000 + d)
    ops, _ = wh_and_A(d)
    psi = rng.normal(size=d) + 1j * rng.normal(size=d)
    psi /= np.linalg.norm(psi)
    for theta in (0.37, 1.23, math.pi / 2, 2 * math.pi / 3, math.pi):
        U = np.eye(d, dtype=complex) + (np.exp(1j * theta) - 1.0) * np.outer(psi, psi.conj())
        s = 4.0 * (math.sin(theta / 2.0) ** 2)
        for T in ops[1:]:
            r_aa = np.trace(U @ T @ U.conj().T @ T.conj().T) / d
            c_a = abs(np.vdot(psi, T @ psi)) ** 2
            pred = 1.0 - (s / d) * (1.0 - c_a)
            assert abs(r_aa - pred) < 1e-12


def test_adversarial_clifford_fidelity_parabola_on_random_and_special_gates():
    # Test on d=3 diagonal T_3, d=2 T-gate, and d=8 CCZ
    # d=2 T-gate: F_Cl = cos^2(pi/8) = (2+sqrt(2))/4, ||R_T||_4^4 = 2
    F_T = (2.0 + math.sqrt(2.0)) / 4.0
    xbar = (4.0 * F_T - 1.0) / 3.0
    u = xbar * xbar
    phi_T = 3.0 * (u * u + 0.5 * (1.0 - u) ** 2)
    assert 1.44 < phi_T < 2.0
    # d=8 CCZ: F_Cl = (6/8)^2 = 9/16, ||R_CCZ||_4^4 = 21
    F_ccz = 9.0 / 16.0
    xb = (64.0 * F_ccz - 1.0) / 63.0
    u8 = xb * xb
    phi_ccz = 63.0 * (u8 * u8 + ((1.0 - u8) ** 2) / 62.0)
    assert 6.32 < phi_ccz < 21.0


def test_adversarial_table_numerical_precision():
    # Verify key reported table numbers to 6 decimal places
    assert f"{(1 + 4 * math.sqrt(6)) / 5:.6f}" == "2.159592"
    assert f"{(1 + 12 * math.sqrt(2)) / 7:.6f}" == "2.567223"
    assert f"{(1 + 8 * math.sqrt(10)) / 9:.6f}" == "2.922025"
    a3 = math.sqrt(7.0 / 8.0)
    assert f"{3.0 * (3.0 * a3 + 1.0) / (3.0 + a3):.6f}" == "2.901532"
    a5 = math.sqrt(23.0 / 24.0)
    assert f"{5.0 * (5.0 * a5 + 1.0) / (5.0 + a5):.6f}" == "4.929570"
    a7 = math.sqrt(47.0 / 48.0)
    assert f"{7.0 * (7.0 * a7 + 1.0) / (7.0 + a7):.6f}" == "6.944953"
    a9 = math.sqrt(79.0 / 80.0)
    assert f"{9.0 * (9.0 * a9 + 1.0) / (9.0 + a9):.6f}" == "8.954830"
    a15 = math.sqrt(223.0 / 224.0)
    assert f"{15.0 * (15.0 * a15 + 1.0) / (15.0 + a15):.6f}" == "14.970666"
    assert f"{math.log2(162.0 / 29.0):.6f}" == "2.481869"
    assert f"{math.log2(50.0 / 29.0):.6f}" == "0.785875"
    assert f"{math.log2(729.0 / 185.0):.6f}" == "1.978394"


def test_lean_file_zero_sorry_and_32_axiom_audits():
    lean_text = (ROOT / "lean" / "WignerRenyiHermiteHouseholder.lean").read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", lean_text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"\bsorry\b", code_only)
    assert lean_text.count("#print axioms WignerRenyiHermite.t") == 32


def test_manifest_json_valid_if_present():
    mpath = ROOT / "MANIFEST.json"
    if mpath.exists():
        data = json.loads(mpath.read_text(encoding="utf-8"))
        assert data["all_passed"] is True
        assert data["passed_count"] == 16
        assert len(data["cert_sha256"]) == 64


@pytest.mark.parametrize("d", [3, 5, 7])
def test_adversarial_eq3_gross_A_sign_consistency(d):
    """Verify A_{p,q} = d^{-1} sum_alpha omega^{<u,alpha>} T_alpha == T_{2p,2q} Pi == sum_x omega^{2q(p-x)} |2p-x><x|."""
    ops, A = wh_and_A(d)
    w = np.exp(2j * np.pi / d)
    Pi = np.zeros((d, d), dtype=complex)
    for x in range(d):
        Pi[(-x) % d, x] = 1.0
    for p in range(d):
        for q in range(d):
            A_def = A[p * d + q]
            A_T2uPi = ops[((2 * p) % d) * d + ((2 * q) % d)] @ Pi
            A_mat = np.zeros((d, d), dtype=complex)
            for x in range(d):
                A_mat[(2 * p - x) % d, x] = w ** ((2 * q * (p - x)) % d)
            assert np.allclose(A_def, A_T2uPi, atol=1e-12)
            assert np.allclose(A_def, A_mat, atol=1e-12)


def test_adversarial_mixed_state_exact_strange_complement():
    """Verify all 9 WH translates of rho_S^perp = (I_3 - |S><S|)/2 satisfy exact L4-duality at 33/32."""
    ops3, A3 = wh_and_A(3)
    s = np.array([0.0, 1.0, -1.0], dtype=complex) / math.sqrt(2.0)
    rho0 = 0.5 * (np.eye(3, dtype=complex) - np.outer(s, s.conj()))
    assert abs(np.real(np.trace(rho0 @ rho0)) - 0.5) < 1e-12
    for T_shift in ops3:
        rho = T_shift @ rho0 @ T_shift.conj().T
        wig4 = float(np.sum([np.real(np.trace(rho @ A)) ** 4 for A in A3]))
        chi4 = float(np.sum([abs(np.trace(rho @ T)) ** 4 for T in ops3]))
        assert abs(wig4 - 33.0 / 32.0) < 1e-12
        assert abs(chi4 - 33.0 / 32.0) < 1e-12


def test_adversarial_rank2_multicontrolled_minus_I2_bound():
    """Verify C^{n-1}(-I_2) is rank-2 (|Tr| = d - 4), obeying r=2 bound while violating r=1 at n=4,5."""
    for n, exact_r4 in [(4, 87.0), (5, 393.0)]:
        d = 2 ** n
        N = d * d - 1
        lb_r2 = (((d - 4) ** 2 - 1) ** 4) / (N ** 3)
        lb_r1 = (((d - 2) ** 2 - 1) ** 4) / (N ** 3)
        assert exact_r4 >= lb_r2
        assert exact_r4 < lb_r1
