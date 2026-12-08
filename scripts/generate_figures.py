#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI STIX figures for Cycle #22."""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FixedFormatter
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.8,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.0,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def wh_and_A(d: int):
    w = np.exp(2j * np.pi / d)
    X = np.roll(np.eye(d, dtype=complex), 1, axis=0)
    Z = np.diag([w**j for j in range(d)])
    inv2 = (d + 1) // 2
    ops = []
    for a in range(d):
        Xa = np.linalg.matrix_power(X, a)
        for b in range(d):
            Zb = np.linalg.matrix_power(Z, b)
            ops.append((w ** ((inv2 * a * b) % d)) * (Xa @ Zb))
    ops = np.array(ops)
    A = []
    for p in range(d):
        for q in range(d):
            M = np.zeros((d, d), dtype=complex)
            for a in range(d):
                for b in range(d):
                    M += (w ** ((q * a - p * b) % d)) * ops[a * d + b]
            A.append(M / d)
    return ops, np.array(A)


def make_fig1_hermite_sandwich_and_state_mana():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Exact Hermite-Holder State Sandwich in d=3 (qutrit): sum|W| vs Xi_3
    xis = np.linspace(0.5, 1.0, 400)
    lb = 1.0 / np.sqrt(xis)
    a_st = np.sqrt(3.0 * (1.0 - xis) / 2.0)
    ub = np.sqrt(3.0) * (np.sqrt(3.0) * a_st + 1.0) / (a_st + np.sqrt(3.0))

    ax1.fill_between(xis, lb, ub, color="#dbeafe", alpha=0.65, label="Allowed Hermite–Hölder corridor")
    ax1.plot(xis, ub, color="#1d4ed8", lw=2.1, label=r"Hermite upper bound $\sqrt{d}\,\frac{\sqrt{d}a_{\mathrm{st}}+1}{a_{\mathrm{st}}+\sqrt{d}}$")
    ax1.plot(xis, lb, color="#0f766e", lw=2.1, ls="--", label=r"Hölder lower bound $\Xi_3^{-1/2}$")
    ax1.axhline(math.sqrt(3.0), color="#64748b", lw=1.2, ls=":", label=r"Cauchy–Schwarz ceiling $\sqrt{3}$")

    # Sample random qutrit states + exact Strange, Norrell, T3|+>, Stabilizer
    ops3, A3 = wh_and_A(3)
    rng = np.random.default_rng(2026)
    xs_rand, ys_rand = [], []
    for _ in range(1800):
        psi = rng.normal(size=3) + 1j * rng.normal(size=3)
        psi /= np.linalg.norm(psi)
        W = np.real(np.einsum("i,aij,j->a", np.conj(psi), A3, psi)) / 3.0
        xi = 27.0 * float(np.sum(W**4))  # d^3 sum W^4 = Xi_3
        xs_rand.append(xi)
        ys_rand.append(float(np.sum(np.abs(W))))
    ax1.scatter(xs_rand, ys_rand, s=6, alpha=0.28, color="#334155", edgecolors="none", zorder=2, label="Random qutrit states (1,800)")

    # Special states
    z9 = np.exp(2j * np.pi / 9)
    t3 = np.array([1.0, z9, z9**2]) / math.sqrt(3.0)
    W_t3 = np.real(np.einsum("i,aij,j->a", np.conj(t3), A3, t3)) / 3.0
    xi_t3 = 27.0 * float(np.sum(W_t3**4))
    l1_t3 = float(np.sum(np.abs(W_t3)))

    ax1.scatter([0.5], [5.0 / 3.0], s=75, color="#dc2626", marker="*", zorder=6, label=r"Strange $|S\rangle$ & Norrell $|N\rangle$ ($\frac{1}{2}, \frac{5}{3}$)")
    ax1.scatter([xi_t3], [l1_t3], s=55, color="#d97706", marker="D", zorder=6, label=r"$T_3|+\rangle$ ($0.556, 1.586$)")
    ax1.scatter([1.0], [1.0], s=55, color="#059669", marker="s", zorder=6, label="Stabilizer states (double saturation)")

    ax1.annotate(r"Exact saturation $\frac{5}{3}$", xy=(0.502, 5.0 / 3.0), xytext=(0.57, 1.695),
                 fontsize=8.2, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))
    ax1.set_xlim(0.48, 1.02)
    ax1.set_ylim(0.96, 1.77)
    ax1.set_xlabel(r"Stabilizer purity $\Xi_3(|\psi\rangle) = 2^{-M_2(|\psi\rangle)}$")
    ax1.set_ylabel(r"Wigner $\ell^1$-norm $\sum_{u \in \mathbb{Z}_3^2} |W_{|\psi\rangle}(u)|$")
    ax1.set_title(r"(a) Exact Hermite–Hölder state corridor ($d=3$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    # Panel (b): Universal Odd-d State Mana Ceiling vs Cauchy-Schwarz & Empirical Maxima
    ds = np.array([3, 5, 7, 9, 11, 13, 15, 19, 25], dtype=float)
    cs_ceil = np.sqrt(ds)
    hz_ceil = (1.0 + (ds - 1.0) * np.sqrt(ds + 1.0)) / ds
    gap_cs_hz = cs_ceil - hz_ceil

    ax2.plot(ds, cs_ceil, "o--", color="#64748b", lw=1.5, ms=4.5, label=r"Cauchy–Schwarz ceiling $\sqrt{d}$")
    ax2.plot(ds, hz_ceil, "s-", color="#1d4ed8", lw=2.0, ms=5.0, label=r"Hermite–Zauner bound $\frac{1+(d-1)\sqrt{d+1}}{d}$")
    # Highlight prime uniqueness at d=3 and composite perfect-square d=15 (d+1=16)
    ax2.scatter([3.0], [5.0 / 3.0], s=95, color="#dc2626", marker="*", zorder=6, label=r"Unique odd prime saturator $p=3$ ($\frac{5}{3}$)")
    ax2.scatter([15.0], [(1.0 + 14.0 * 4.0) / 15.0], s=65, color="#7c3aed", marker="^", zorder=6, label=r"Next square $d+1=4^2$ ($d=15$, composite)")
    # Empirical maxima for d=3,5,7
    ax2.scatter([3.0, 5.0, 7.0], [5.0 / 3.0, 2.113354, 2.459445], s=42, color="#059669", marker="o", zorder=7, label=r"Numerical $\max_{|\psi\rangle} \sum |W_u|$ ($d=3,5,7$)")

    ax2.annotate(r"$p=3$: exact $\frac{5}{3}$", xy=(3.0, 5.0 / 3.0), xytext=(5.5, 1.68),
                 fontsize=8.1, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))
    ax2.annotate(r"Strict gap for all primes $p \geq 5$", xy=(7.0, 2.567), xytext=(9.4, 2.22),
                 fontsize=8.0, color="#1e40af",
                 arrowprops=dict(arrowstyle="->", color="#1e40af", lw=1.0))

    ax2.set_xticks([3, 5, 7, 9, 11, 13, 15, 19, 25])
    ax2.set_ylim(1.42, 5.18)
    ax2.set_xlabel(r"Odd qudit dimension $d$")
    ax2.set_ylabel(r"Wigner $\ell^1$-norm $\sum_u |W_u|$")
    ax2.set_title(r"(b) Prime uniqueness ($p=3$) & strict odd-$d$ sharpening")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.3)

    fig.savefig(OUT / "fig1_hermite_mana_sandwich_and_prime_uniqueness.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2_unitary_duality_and_hesse_paradox():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): SU(3) Unitary Gate Corridor (avg l1(W_U) vs ||R_U||_4^4)
    als = np.linspace(1.0, 8.0, 400)
    lb = 3.0 / np.sqrt(1.0 + als)
    a_g = np.sqrt(1.0 - als / 8.0)
    ub = 3.0 * (3.0 * a_g + 1.0) / (3.0 + a_g)

    ax1.fill_between(als, lb, ub, color="#e0f2fe", alpha=0.65, label="Unitary Hermite–Hölder corridor")
    ax1.plot(als, ub, color="#1d4ed8", lw=2.1, label=r"Hermite upper bound $3\frac{3a_g+1}{3+a_g}$")
    ax1.plot(als, lb, color="#0f766e", lw=2.1, ls="--", label=r"Hölder lower bound $3/\sqrt{1+\|R_U\|_4^4}$")
    ax1.axhline(3.0, color="#64748b", lw=1.2, ls=":", label=r"Trivial ceiling $d = 3$")

    # Sample 400 random Haar SU(3) unitaries
    ops3, A3 = wh_and_A(3)
    rng = np.random.default_rng(77)
    rx, ry = [], []
    for _ in range(400):
        Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        U, _ = np.linalg.qr(Z)
        BA = np.einsum("ij,ajk,lk->ail", U, A3, np.conj(U))
        W = np.real(np.einsum("aij,bji->ab", BA, A3) / 3.0)
        rx.append(float(np.sum(W**4)) - 1.0)
        ry.append(float(np.sum(np.abs(W))) / 9.0)
    ax1.scatter(rx, ry, s=10, alpha=0.35, color="#475569", edgecolors="none", zorder=2, label=r"Haar $\mathrm{SU}(3)$ gates (400)")

    # Key exact & extremal SU(3) gates
    ax1.scatter([1.217393], [2.603431], s=75, color="#dc2626", marker="*", zorder=6, label=r"$\min \|R_U\|_4^4$ ($1.2174, 2.6034$)")
    ax1.scatter([1.272971], [2.675220], s=60, color="#7c3aed", marker="^", zorder=6, label=r"$\max \mathrm{avg}\,\ell^1(W)$ ($1.2730, 2.6752$)")
    ax1.scatter([104.0 / 81.0], [2.536530], s=55, color="#d97706", marker="D", zorder=6, label=r"$\mathrm{House}(T_3|+\rangle)$ ($\frac{104}{81}, 2.5365$)")
    ax1.scatter([11.0 / 4.0], [7.0 / 3.0], s=48, color="#059669", marker="s", zorder=6, label=r"$I_3+(\omega_3-1)|S\rangle\langle S|$ ($\frac{11}{4}, \frac{7}{3}$)")
    ax1.scatter([40.0 / 9.0], [13.0 / 9.0], s=50, color="#0d9488", marker="P", zorder=6, label=r"$I_3-2|N\rangle\langle N|$ ($\frac{40}{9}, \frac{13}{9}$)")
    ax1.scatter([8.0], [1.0], s=52, color="#047857", marker="X", zorder=6, label=r"Clifford $I_3-2|S\rangle\langle S|=\Pi$ ($8, 1$)")

    ax1.annotate(r"Strict Mana vs $M_2$" + "\nseparation", xy=(1.273, 2.675), xytext=(2.45, 2.74),
                 fontsize=7.9, color="#6d28d9", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#6d28d9", lw=1.0))
    ax1.set_xlim(0.85, 8.25)
    ax1.set_ylim(0.92, 3.08)
    ax1.set_xlabel(r"Transfer-matrix fourth power $\|R_U\|_4^4 = \|W_U\|_4^4 - 1$")
    ax1.set_ylabel(r"Average Wigner $\ell^1$-norm $\|W_U\|_1 / 9$")
    ax1.set_title(r"(a) $\mathrm{SU}(3)$ gate corridor & Mana–$M_2$ separation")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.4, handlelength=1.6, labelspacing=0.25)

    # Panel (b): Exact Hesse SIC 1-Parameter Paradox on d=3
    phis = np.linspace(0.0, 2.0 * math.pi / 3.0, 400)
    y_house = (16.0 / 9.0) * (np.cos(3.0 * phis) + 0.5) ** 2 + 4.0
    y_ph120 = 19.0 / 8.0 + (3.0 / 8.0) * np.cos(6.0 * phis)

    ax2.plot(phis / math.pi, y_house, color="#dc2626", lw=2.2, label=r"Householder $\theta=\pi$: $\frac{16}{9}(\cos 3\phi + \frac{1}{2})^2 + 4$")
    ax2.plot(phis / math.pi, y_ph120, color="#1d4ed8", lw=2.2, label=r"Phase gate $\theta=\frac{2\pi}{3}$: $\frac{19}{8} + \frac{3}{8}\cos 6\phi$")
    ax2.axhline(32.0 / 15.0, color="#64748b", lw=1.3, ls=":", label=r"Qutrit Haar average $\frac{32}{15} \approx 2.133$")
    ax2.axhline(104.0 / 81.0, color="#d97706", lw=1.4, ls="--", label=r"$\mathrm{House}(T_3|+\rangle) = \frac{104}{81} \approx 1.284$")

    ax2.scatter([0.0, 2.0 / 9.0, 1.0 / 3.0], [8.0, 4.0, 40.0 / 9.0], s=50, color="#dc2626", zorder=6)
    ax2.scatter([0.0, 1.0 / 6.0, 1.0 / 3.0], [11.0 / 4.0, 2.0, 11.0 / 4.0], s=50, color="#1d4ed8", zorder=6)

    ax2.annotate("Strange: Clifford! ($8$)", xy=(0.0, 8.0), xytext=(0.07, 7.65),
                 fontsize=7.9, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))
    ax2.annotate(r"Min $=4$ at $\frac{2\pi}{9}$", xy=(2.0 / 9.0, 4.0), xytext=(0.07, 3.35),
                 fontsize=7.8, color="#b91c1c",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=0.9))
    ax2.annotate(r"Min $=2$ at $\frac{\pi}{6}$ (beats Haar)", xy=(1.0 / 6.0, 2.0), xytext=(0.24, 1.52),
                 fontsize=7.8, color="#1e40af",
                 arrowprops=dict(arrowstyle="->", color="#1e40af", lw=0.9))

    ax2.set_xticks([0.0, 1.0 / 6.0, 2.0 / 9.0, 1.0 / 3.0, 1.0 / 2.0, 2.0 / 3.0])
    ax2.set_xticklabels([r"$0$", r"$\pi/6$", r"$2\pi/9$", r"$\pi/3$", r"$\pi/2$", r"$2\pi/3$"])
    ax2.set_ylim(1.0, 9.25)
    ax2.set_xlabel(r"Hesse SIC fiducial angle $\phi$ ($|\psi_\phi\rangle = \frac{1}{\sqrt{2}}(0, 1, -e^{i\phi})$)")
    ax2.set_ylabel(r"Gate fourth power $\|R_U\|_4^4$")
    ax2.set_title(r"(b) Hesse SIC paradox ($M_2(|\psi_\phi\rangle) \equiv 1$ bit)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.3)

    fig.savefig(OUT / "fig2_unitary_duality_and_hesse_paradox.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3_householder_window_and_clifford_parabola():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Finite Haar-Beating Householder Window d in {2,3,4,5} vs Universal d>=7 Collapse Barrier
    ds = np.array([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 21, 32], dtype=float)
    lb_house = (ds**2 - 1.0) * ((ds - 3.0) / (ds + 1.0)) ** 4
    lb_house[ds <= 3] = np.nan  # trivial for d=2,3

    ax1.axvspan(1.8, 5.5, color="#dcfce7", alpha=0.55, label=r"Haar-beating window $d \in \{2,3,4,5\}$")
    ax1.axvspan(6.6, 35.0, color="#fee2e2", alpha=0.45, label=r"No-go barrier $d \geq 7$ (LB $\geq 3 >$ Haar)")

    d_cont = np.geomspace(4.0, 34.0, 300)
    lb_cont = (d_cont**2 - 1.0) * ((d_cont - 3.0) / (d_cont + 1.0)) ** 4
    ax1.plot(d_cont, lb_cont, color="#dc2626", lw=2.2, label=r"Rank-1 LB $(d^2-1)\left(\frac{d-3}{d+1}\right)^4$")

    # Haar lines
    d_odd = np.array([3, 5, 7, 9, 11, 13, 17, 25, 33], dtype=float)
    haar_odd = 2.0 * (d_odd**2 - 1.0) * (d_odd**2 - 3.0) / (d_odd**2 * (d_odd**2 - 4.0))
    ax1.plot(d_odd, haar_odd, "o--", color="#0f766e", lw=1.5, ms=4.2, label=r"Odd-$d$ WH Haar average ($\to 2$)")

    d_p = np.array([2, 4, 8, 16, 32], dtype=float)
    haar_p = np.array([1.8] + [3.0 * (d**2 - 1.0) * (d**2 - 8.0) / (d**2 * (d**2 - 9.0)) for d in d_p[1:]])
    ax1.plot(d_p, haar_p, "s:", color="#1d4ed8", lw=1.6, ms=4.4, label=r"$n$-qubit Pauli Haar average ($\to 3$)")

    # Explicit Haar-beating Householder gates
    ax1.scatter([2, 3, 4, 5], [11.0 / 9.0, 104.0 / 81.0, 151.0 / 81.0, 27032.0 / 15625.0],
                s=72, color="#15803d", marker="*", zorder=7, label=r"Explicit Householder gates ($d=2,3,4,5$)")
    ax1.scatter([7, 11, 13], [3.872709, 24.267010, 44.145533],
                s=36, color="#991b1b", marker="x", lw=1.8, zorder=7, label=r"Cubic Householder ($p=7,11,13$)")

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.xaxis.set_major_locator(FixedLocator([2, 3, 4, 5, 7, 8, 11, 16, 32]))
    ax1.xaxis.set_major_formatter(FixedFormatter(["2", "3", "4", "5", "7", "8", "11", "16", "32"]))
    ax1.xaxis.set_minor_locator(FixedLocator([]))
    ax1.set_xlim(1.8, 35.0)
    ax1.set_ylim(0.8, 600.0)
    ax1.set_xlabel(r"Hilbert-space dimension $d$ (log scale)")
    ax1.set_ylabel(r"Transfer-matrix fourth power $\|R_U\|_4^4$ (log scale)")
    ax1.set_title(r"(a) Finite Householder window & $\Omega(d^2)$ collapse")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.0)

    # Panel (b): Universal Clifford-Fidelity Quartic Parabola Phi_Cl(d, F) at d=4 (2 qubits) and d=8 (3 qubits)
    Fs = np.linspace(0.06, 1.0, 400)
    for d_val, col, ls_s, lbl in [
        (4, "#1d4ed8", "-", r"$d=4$ ($2$ qubits): $\Phi_{\mathrm{Cl}}(4, F)$"),
        (8, "#dc2626", "-", r"$d=8$ ($3$ qubits): $\Phi_{\mathrm{Cl}}(8, F)$"),
    ]:
        N = d_val * d_val - 1.0
        f_thr = (1.0 + math.sqrt(N)) / (d_val * d_val)
        phi = np.ones_like(Fs)
        mask = Fs >= f_thr
        xb = (d_val * d_val * Fs[mask] - 1.0) / N
        u = xb * xb
        phi[mask] = N * (u * u + ((1.0 - u) ** 2) / (N - 1.0))
        naive = np.maximum(1.0, d_val * d_val * (Fs ** 4) - 1.0)
        ax2.plot(Fs, phi, color=col, lw=2.2, ls=ls_s, label=lbl)
        ax2.plot(Fs, naive, color=col, lw=1.2, ls="--", alpha=0.65, label=rf"Naive $d^2 F^4 - 1$ ($d={d_val}$)")

    # Plot actual CS (d=4, F=(3+i)/4 -> |Tr|^2/16 = 10/16=0.625, ||R||_4^4=6) and CCZ (d=8, F=9/16=0.5625, ||R||_4^4=21)
    ax2.scatter([0.625], [6.0], s=60, color="#1d4ed8", marker="D", zorder=6, label=r"$\mathrm{CS}$ ($d=4$: $F=5/8=0.625$, $\|R\|_4^4=6$)")
    ax2.scatter([9.0 / 16.0], [21.0], s=65, color="#dc2626", marker="*", zorder=6, label=r"$\mathrm{CCZ}$ ($d=8$: $F=9/16=0.5625$, $\|R\|_4^4=21$)")

    ax2.set_yscale("log")
    ax2.set_xlim(0.15, 1.02)
    ax2.set_ylim(0.85, 80.0)
    ax2.set_xlabel(r"Clifford gate fidelity $F_{\mathrm{Cl}}(U) = \max_{C \in \mathrm{Cl}_d} d^{-2}|\mathrm{Tr}(C^\dagger U)|^2$")
    ax2.set_ylabel(r"Lower bound on $\|R_U\|_4^4$ (log scale)")
    ax2.set_title(r"(b) Clifford-Fidelity Quartic Parabola $\Phi_{\mathrm{Cl}}(d, F)$")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.0)

    fig.savefig(OUT / "fig3_householder_window_and_clifford_parabola.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_hermite_sandwich_and_state_mana()
    make_fig2_unitary_duality_and_hesse_paradox()
    make_fig3_householder_window_and_clifford_parabola()
    print("FIGURES_OK")
