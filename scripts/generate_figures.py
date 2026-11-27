# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 4 publication-grade vector PDF figures + README social preview PNG.

Uses strictly colorblind-safe Okabe-Ito palettes, TrueType embedded fonts (pdf.fonttype=42),
and exact verified mathematical values from QLDF.
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
MEDIA_DIR = ROOT / "docs" / "media"

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERMILION = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_DARK = "#1F2937"
C_GRAY = "#6B7280"
C_LIGHT = "#F3F4F6"

plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "axes.edgecolor": "#374151",
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "figure.dpi": 300,
    }
)


def make_fig1_spectrum_roadmap() -> None:
    """Fig 1: Complete closure of all 101 remaining Table 6 QLS cardinality cases (v=7, 9, 11, 23)."""
    fig, axes = plt.subplots(2, 2, figsize=(10.2, 6.2), constrained_layout=True)

    # Panel A: v=7 spectrum [7..49] \ {8}
    ax = axes[0, 0]
    v7_open = set(range(24, 28)) | set(range(29, 43)) | {45}
    bridge7 = set(range(24, 28)) | set(range(29, 37))
    cubic7 = {37, 39}
    o4_7 = {38, 40, 42}
    had7 = {41, 45}
    for c in range(7, 50):
        row = (c - 7) // 11
        col = (c - 7) % 11
        if c == 8:
            color, txt_c = "#111827", "white"
        elif c in bridge7:
            color, txt_c = C_BLUE, "white"
        elif c in cubic7:
            color, txt_c = C_PURPLE, "white"
        elif c in o4_7:
            color, txt_c = C_GREEN, "white"
        elif c in had7:
            color, txt_c = C_VERMILION, "white"
        else:
            color, txt_c = "#E5E7EB", "#374151"
        rect = mpatches.FancyBboxPatch(
            (col + 0.06, 3 - row + 0.08),
            0.88,
            0.84,
            boxstyle="round,pad=0.02,rounding_size=0.12",
            facecolor=color,
            edgecolor="white",
            linewidth=0.8,
        )
        ax.add_patch(rect)
        ax.text(col + 0.5, 3 - row + 0.5, str(c), ha="center", va="center", fontsize=7.8, color=txt_c, fontweight="bold" if c in v7_open or c == 8 else "normal")
    ax.set_xlim(0, 11)
    ax.set_ylim(0, 4)
    ax.axis("off")
    ax.set_title("(a) Order v = 7: All 19/19 Open Cases Closed")
    leg7 = [
        mpatches.Patch(color="#111827", label="Forbidden (v+1=8)"),
        mpatches.Patch(color=C_BLUE, label="(4,3) Bridge (12)"),
        mpatches.Patch(color=C_PURPLE, label="Z4 comp(3,4) (37,39)"),
        mpatches.Patch(color=C_GREEN, label="Real O(4) (38,40,42)"),
        mpatches.Patch(color=C_VERMILION, label="B7(41), P7(45)"),
    ]
    ax.legend(handles=leg7, loc="lower center", bbox_to_anchor=(0.5, -0.18), ncol=3, fontsize=7.2, frameon=False)

    # Panel B: v=9 spectrum [9..81] \ {10}
    ax = axes[0, 1]
    v9_open = {34, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74}
    for c in range(9, 82):
        idx = c - 9
        row = idx // 12
        col = idx % 12
        if c == 10:
            color, txt_c = "#111827", "white"
        elif c in v9_open:
            color, txt_c = C_ORANGE, "black"
        else:
            color, txt_c = "#E5E7EB", "#4B5563"
        rect = mpatches.FancyBboxPatch(
            (col + 0.06, 6 - row + 0.08),
            0.88,
            0.84,
            boxstyle="round,pad=0.02,rounding_size=0.1",
            facecolor=color,
            edgecolor="white",
            linewidth=0.6,
        )
        ax.add_patch(rect)
        ax.text(col + 0.5, 6 - row + 0.5, str(c), ha="center", va="center", fontsize=6.6, color=txt_c, fontweight="bold" if c in v9_open else "normal")
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 7)
    ax.axis("off")
    ax.set_title("(b) Order v = 9: All 13/13 Open Cases via (5,4) Bridge + D5(11), D5(20)")

    # Panel C: v=11 additive Minkowski sum coverage
    ax = axes[1, 0]
    y_bands = [(5, C_BLUE, "V2 = 5 (QLS(5))"), (30, C_GREEN, "V2 = 30 (D6 + QLS(5))"), (53, C_ORANGE, "V2 = 53 (MCQLS(5) + D6)")]
    for idx_b, (v2, col, lbl) in enumerate(y_bands):
        xs = [v1 + v2 for v1 in range(6, 67) if v1 != 7]
        ax.hlines(idx_b, min(xs), max(xs), colors=col, linewidth=9, alpha=0.85, label=lbl)
        ax.plot([7 + v2], [idx_b], marker="x", color="white", markersize=6, markeredgewidth=1.8)
    ax.axvspan(11, 119, color=C_LIGHT, zorder=0)
    ax.axvline(12, color=C_VERMILION, linestyle="--", linewidth=1.2, label="Forbidden c = v+1 = 12")
    ax.set_yticks([0, 1, 2])
    ax.set_yticklabels(["Band 1\n(V2=5)", "Band 2\n(V2=30)", "Band 3\n(V2=53)"], fontsize=8.5)
    ax.set_xlabel("Achieved Cardinality c = V1 + V2  (V1 in [6, 66] \\ {7})")
    ax.set_xlim(8, 123)
    ax.set_ylim(-0.6, 2.7)
    ax.grid(axis="x", linestyle=":", alpha=0.5)
    ax.legend(loc="lower right", fontsize=7.5, framealpha=0.92)
    ax.set_title("(c) Order v = 11: 68/68 Cases via 3-Band (6,5) Bridge")

    # Panel D: Summary Closure Bar Chart (101/101 Table 6 cases)
    ax = axes[1, 1]
    orders = ["v = 7\n(19 cases)", "v = 9\n(13 cases)", "v = 11\n(68 cases)", "v = 23\n(1 case)"]
    counts = [19, 13, 68, 1]
    bars = ax.bar(orders, counts, color=[C_BLUE, C_ORANGE, C_GREEN, C_VERMILION], edgecolor="#1F2937", width=0.58)
    for b, cnt in zip(bars, counts):
        ax.text(b.get_x() + b.get_width() / 2, cnt + 1.8, f"{cnt}/{cnt}\n(100%)", ha="center", va="bottom", fontsize=8.3, fontweight="bold")
    ax.set_ylim(0, 96)
    ax.set_ylabel("Table 6 Open Cases Closed")
    ax.grid(axis="y", linestyle=":", alpha=0.5)
    ax.set_title("(d) Total Table 6 Closure: 101 / 101 (v >= 6)")
    ax.text(
        0.33,
        0.78,
        "Spec(QLS(v)) = [v, v^2] \\ {v + 1}\nfor EVERY integer v >= 6",
        transform=ax.transAxes,
        ha="center",
        va="center",
        fontsize=8.3,
        fontweight="bold",
        bbox={"boxstyle": "round,pad=0.4", "facecolor": "#FEF3C7", "edgecolor": C_ORANGE, "linewidth": 1.0},
    )

    fig.savefig(FIG_DIR / "fig1_spectrum_roadmap.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2_mcisqls7_manifold() -> None:
    """Fig 2: Eshkol/QGTL genus-0 rational MCISQLS(7) curve, Fubini-Study metric g_tt, and geodesic arc length."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    ts = np.linspace(-4.0, 5.0, 1200)
    D = 2 * ts**2 - ts + 1
    a = ts * (ts - 1) / D
    b = (ts - 1) / D
    c = ts * (ts + 1) / D

    ax1.plot(ts, a, color=C_BLUE, linewidth=2.0, label=r"$a(t) = t(t-1)/(2t^2 - t + 1)$")
    ax1.plot(ts, b, color=C_ORANGE, linewidth=2.0, label=r"$b(t) = (t-1)/(2t^2 - t + 1)$")
    ax1.plot(ts, c, color=C_GREEN, linewidth=2.0, label=r"$c(t) = t(t+1)/(2t^2 - t + 1)$")
    for tv in (2, 3, 4):
        dv = 2 * tv * tv - tv + 1
        ax1.scatter([tv, tv, tv], [tv * (tv - 1) / dv, (tv - 1) / dv, tv * (tv + 1) / dv], color=C_DARK, s=26, zorder=5)
    ax1.annotate("t = 2: (2/7, 1/7, 6/7)", xy=(2, 6 / 7), xytext=(2.45, 0.98), arrowprops={"arrowstyle": "->", "lw": 0.9}, fontsize=8.2, fontweight="bold")
    for sing in (-1, 0, 1):
        ax1.axvline(sing, color=C_VERMILION, linestyle=":", linewidth=1.0, alpha=0.65)
    ax1.set_xlabel("Rational Curve Parameter t")
    ax1.set_ylabel("Amplitude in M7(t)")
    ax1.set_ylim(-0.75, 1.18)
    ax1.grid(True, linestyle=":", alpha=0.5)
    ax1.legend(loc="lower right", fontsize=8.0, framealpha=0.92)
    ax1.set_title("(a) Genus-0 Rational Parameterization of MCISQLS(7)")

    g_tt = 4.0 / (D**2)
    sqrt_g = 2.0 / D
    ax2.plot(ts, g_tt, color=C_VERMILION, linewidth=2.1, label=r"Fubini-Study metric $g_{tt}(t) = 4/(2t^2 - t + 1)^2$")
    ax2.fill_between(ts, 0, sqrt_g, color=C_SKY, alpha=0.35, label=r"Speed $\sqrt{g_{tt}(t)} = 2/(2t^2 - t + 1)$")
    ax2.plot(ts, sqrt_g, color=C_BLUE, linewidth=1.7, linestyle="--")
    ax2.axvline(0.25, color=C_DARK, linestyle="-.", linewidth=1.0, alpha=0.7)
    ax2.annotate(
        r"Peak at $t = 1/4$:" + "\n" + r"$g_{tt}(1/4) = 256/49 \approx 5.224$",
        xy=(0.25, 256 / 49),
        xytext=(1.35, 4.35),
        arrowprops={"arrowstyle": "->", "lw": 0.9},
        fontsize=8.2,
    )
    ax2.text(
        0.54,
        0.48,
        r"Exact Geodesic Arc Length:" + "\n" + r"$L = \int_{-\infty}^{+\infty}\!\sqrt{g_{tt}(t)}\,dt = \frac{4\pi}{\sqrt{7}} \approx 4.74964$" + "\n" + r"Berry connection $A_t \equiv 0$",
        transform=ax2.transAxes,
        fontsize=8.3,
        bbox={"boxstyle": "round,pad=0.4", "facecolor": "#ECFDF5", "edgecolor": C_GREEN},
    )
    ax2.set_xlabel("Rational Curve Parameter t")
    ax2.set_ylabel("Quantum Geometric Tensor / Speed")
    ax2.set_ylim(0, 5.7)
    ax2.grid(True, linestyle=":", alpha=0.5)
    ax2.legend(loc="upper right", fontsize=7.6, framealpha=0.92)
    ax2.set_title("(b) QGTL Fubini-Study Metric & Projective Arc Length")

    fig.savefig(FIG_DIR / "fig2_mcisqls7_manifold_qgtl.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3_crystal_atlas() -> None:
    """Fig 3: Exact Magnitude Heatmaps of M7(2/7,1/7,6/7), M8 (n=8 mod 4=0), and M9 (n=9 mod 4=1)."""
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.6), constrained_layout=True)

    # M7
    pat7 = np.array(
        [
            [0, 0, 0, 0, 0, 0, 0],
            [0, 0, 2, -1, -2, 6, 2],
            [0, 2, 0, -6, -2, -2, 1],
            [0, -1, 6, 0, 2, -2, 2],
            [0, 2, -2, 2, 0, -1, 6],
            [0, -6, -2, -2, 1, 0, 2],
            [0, 2, -1, -2, 6, 2, 0],
        ],
        dtype=float,
    ) / 7.0
    im0 = axes[0].imshow(np.abs(pat7), cmap="viridis", vmin=0, vmax=0.9)
    axes[0].set_title("(a) |M7| on Z_7 (n = 7 mod 4 = 3)\nPure Rational in (1/7)Z")
    axes[0].set_xlabel("Column b")
    axes[0].set_ylabel("Row a")
    for i in range(7):
        for j in range(7):
            v = round(pat7[i, j] * 7)
            if v != 0:
                axes[0].text(j, i, f"{v:+d}", ha="center", va="center", fontsize=6.5, color="white" if abs(v) < 5 else "black")

    # M8 magnitudes verbatim from lean/QLDF/MCISQLSCrystals.lean m8Table:
    # squared moduli in {1, 6, 16} -> moduli in {1/6, sqrt(6)/6, 4/6}
    s6 = math.sqrt(6.0)
    m8_abs = np.array(
        [
            [0, 0, 0, 0, 0, 0, 0, 0],
            [0, 0, 1, s6, s6, s6, 1, 4],
            [0, 1, 0, 4, s6, 1, s6, s6],
            [0, s6, 1, 0, s6, 4, 1, s6],
            [0, s6, s6, s6, 0, s6, s6, s6],
            [0, s6, 4, 1, s6, 0, s6, 1],
            [0, 4, s6, 1, s6, s6, 0, 1],
            [0, 1, s6, s6, s6, 1, 4, 0],
        ],
        dtype=float,
    ) / 6.0
    axes[1].imshow(m8_abs, cmap="viridis", vmin=0, vmax=0.9)
    axes[1].set_title("(b) |M8| on Z_8 (n = 8 mod 4 = 0)\n(1/6)Z[i,sqrt(5),sqrt(6)], S=3 bits")
    axes[1].set_xlabel("Column b")
    for i in range(8):
        for j in range(8):
            if m8_abs[i, j] > 0:
                if abs(m8_abs[i, j] - 4 / 6) < 1e-6:
                    lbl = "4/6"
                elif abs(m8_abs[i, j] - 1 / 6) < 1e-6:
                    lbl = "1/6"
                else:
                    lbl = "s6/6"
                axes[1].text(j, i, lbl, ha="center", va="center", fontsize=5.8, color="white")

    # M9 magnitudes: |2|=2, |1+sqrt(5)|=3.236, |-1+sqrt(5)|=1.236
    s5 = math.sqrt(5.0)
    code9 = [
        [0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -2, -1, 3, -1, -2, 3],
        [0, 1, 0, -1, 3, -2, -2, 3, -1],
        [0, 1, -3, 0, -3, 1, -1, 2, 2],
        [0, 2, 1, 2, 0, 1, -3, -3, -1],
        [0, 2, -3, -3, 2, 0, 1, -1, 1],
        [0, -3, 1, -1, 2, 2, 0, 1, -3],
        [0, -3, 2, 1, 1, -1, -3, 0, 2],
        [0, 1, 2, -3, -1, -3, 2, 1, 0],
    ]
    mag9 = {0: 0.0, 1: 2.0 / 6, 2: (1 + s5) / 6, 3: (s5 - 1) / 6}
    m9_abs = np.array([[mag9[abs(code9[i][j])] for j in range(9)] for i in range(9)])
    axes[2].imshow(m9_abs, cmap="viridis", vmin=0, vmax=0.9)
    axes[2].set_title("(c) |M9| on Z_3 x Z_3 (n = 9 mod 4 = 1)\nGolden Crystal in (1/6)Z[sqrt(5)]")
    axes[2].set_xlabel("Column b")
    fig.colorbar(im0, ax=axes.ravel().tolist(), shrink=0.82, label="Entry Modulus |M(a,b)|")

    fig.savefig(FIG_DIR / "fig3_crystal_atlas.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig4_mcoqls_obstructions() -> None:
    """Fig 4: MCOQLS Construction 3.2 exact phase boundary across finite abelian groups."""
    fig, ax = plt.subplots(figsize=(9.4, 4.0), constrained_layout=True)

    groups = [
        ("Z_2", 2, "UNSAT (Lean infinite thm)", C_VERMILION),
        ("Z_3", 3, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_4", 4, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_2 x Z_2", 4, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_5", 5, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_6", 6, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_7", 7, "UNSAT (DRAT-checked)", C_ORANGE),
        ("Z_8", 8, "UNSAT (Lean + DRAT)", C_VERMILION),
        ("Z_2 x Z_4", 8, "UNSAT (DRAT-checked)", C_ORANGE),
        ("Z_2^3", 8, "UNSAT (DRAT-checked)", C_ORANGE),
        ("F_9 = Z_3 x Z_3", 9, "SAT (Lean witness!)", C_GREEN),
        ("Z_11", 11, "SAT (Lean witness!)", C_GREEN),
    ]
    xs = np.arange(len(groups))
    heights = [g[1] for g in groups]
    colors = [g[3] for g in groups]
    ax.bar(xs, heights, color=colors, edgecolor="#1F2937", width=0.62)
    for x, h, g in zip(xs, heights, groups):
        tag = "UNSAT" if g[2].startswith("UNSAT") else "SAT"
        ax.text(x, h + 0.25, tag, ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=C_GREEN if tag == "SAT" else C_VERMILION)
    ax.axvline(9.5, color=C_BLUE, linestyle="--", linewidth=1.8)
    ax.text(9.65, 12.6, "Exact Threshold\nn >= 9", color=C_BLUE, fontsize=8.8, fontweight="bold", va="top")
    ax.set_xticks(xs)
    ax.set_xticklabels([g[0] for g in groups], rotation=28, ha="right", fontsize=8.5)
    ax.set_ylabel("Group Order |G|")
    ax.set_ylim(0, 13.4)
    ax.grid(axis="y", linestyle=":", alpha=0.5)
    ax.set_title("MCOQLS Construction 3.2: Exact Obstruction Horizon & Optimal SAT Witnesses")
    leg = [
        mpatches.Patch(color=C_VERMILION, label="UNSAT (Lean 4.35.0 6-Kernel + DRAT)"),
        mpatches.Patch(color=C_ORANGE, label="UNSAT (CaDiCaL + Safe Rust DRAT)"),
        mpatches.Patch(color=C_GREEN, label="SAT (Lean 4.35.0 6-Kernel Witness)"),
    ]
    ax.legend(handles=leg, loc="upper left", fontsize=8.0, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig4_mcoqls_obstructions.pdf", bbox_inches="tight")
    plt.close(fig)


def make_social_preview() -> None:
    """Create 1280x640 GitHub social preview / README banner PNG."""
    fig = plt.figure(figsize=(12.8, 6.4), dpi=100)
    fig.patch.set_facecolor("#0F172A")
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_facecolor("#0F172A")
    ax.set_xlim(0, 12.8)
    ax.set_ylim(0, 6.4)
    ax.axis("off")

    ax.text(0.7, 5.45, "QUANTUM LATIN DESIGN FRONTIER", color="#F8FAFC", fontsize=28, fontweight="bold")
    ax.text(
        0.7,
        4.85,
        "Machine-Verified Closure of 101 QLS Cardinality Cases, Parity-Free MCISQLS Crystals,\nGenus-0 Quantum Geometric Manifold (L = 4pi/sqrt(7)), and Exact MCOQLS Obstructions",
        color="#94A3B8",
        fontsize=12.5,
    )

    cards = [
        (0.65, 2.35, 3.45, 2.0, C_BLUE, "CHAIN LINK 1 (arXiv:2607.19969)", "101 / 101 Table 6 Cases Closed", "Spec(QLS(v)) = [v, v^2] \\ {v+1}\nfor ALL v >= 6 (v = 7, 9, 11, 23)"),
        (4.65, 2.35, 3.45, 2.0, C_GREEN, "CHAIN LINK 2 (arXiv:2609.24653)", "n ≡ 2 mod 4 Barrier Broken", "MCISQLS(7) genus-0 Q-curve\nMCISQLS(8) S=3 bits, MCISQLS(9)"),
        (8.65, 2.35, 3.45, 2.0, C_ORANGE, "CHAIN LINK 3 (arXiv:2609.29070)", "Exact MCOQLS Horizon", "Z_{2k} infinite UNSAT + 9 DRATs\nOptimal F_9 & Z_11 SAT witnesses"),
    ]
    for x, y, w, h, col, head, title, body in cards:
        rect = mpatches.FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.1,rounding_size=0.18", facecolor="#1E293B", edgecolor=col, linewidth=2.2)
        ax.add_patch(rect)
        ax.text(x + 0.18, y + h - 0.32, head, color=col, fontsize=8.8, fontweight="bold")
        ax.text(x + 0.18, y + h - 0.78, title, color="#F8FAFC", fontsize=12.2, fontweight="bold")
        ax.text(x + 0.18, y + 0.35, body, color="#CBD5E1", fontsize=9.8)

    ax.text(
        0.7,
        1.25,
        "VERIFICATION STACK:  Lean 4.35.0 (6 Kernels, 15 Theorems, 0 Mathlib, 0 sorry)  |  Eshkol AD  |  Moonlab 9-Qubit  |  QGTL  |  QRNG CHSH",
        color="#38BDF8",
        fontsize=10.5,
        fontweight="bold",
    )
    ax.text(
        0.7,
        0.72,
        "DIFFERENTIAL ORACLES:  x86-64 NASM ASM  |  C11  |  C++20  |  Zig 128-bit  |  Safe Rust DRAT Checker  |  SymPy / 100-digit mpmath",
        color="#A7F3D0",
        fontsize=10.5,
    )
    ax.text(0.7, 0.25, "Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)  |  Apache-2.0 / CC-BY-4.0", color="#64748B", fontsize=9.5)

    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(MEDIA_DIR / "social-preview.png", dpi=100)
    plt.close(fig)


def main() -> int:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1_spectrum_roadmap()
    make_fig2_mcisqls7_manifold()
    make_fig3_crystal_atlas()
    make_fig4_mcoqls_obstructions()
    make_social_preview()
    print("[PASS] Generated all 4 vector PDF figures + docs/media/social_preview.png")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
