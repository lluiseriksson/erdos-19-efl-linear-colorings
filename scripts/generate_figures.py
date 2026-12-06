"""Generate 3 publication-grade 300-DPI PNG figures for Erdos Problem 19 (EFL)."""

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "artifacts" / "certificates"
ASSETS_DIR = ROOT / "assets"
ASSETS_DIR.mkdir(parents=True, exist_ok=True)


def load_cert(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


def style_ax(ax) -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="y", linestyle="--", alpha=0.35, color="#94a3b8")
    ax.set_axisbelow(True)


def fig1_efl_families_and_projective():
    """Fig 1: Chromatic/Degeneracy separation across 6 linear spaces & PG(2,q) margin."""
    c14 = load_cert("C14")["rows"]
    c13 = {r["name"]: r for r in load_cert("C13")["rows"]}
    c01 = {r["name"]: r for r in load_cert("C01")["spaces"]}
    c02 = load_cert("C02")
    c06 = load_cert("C06")["records"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7), dpi=300)

    labels = ["PG(2,2)", "NP-7", "AG(2,3)", "LTS n=11", "PG(2,3)", "STS(13)"]
    n_bounds = [7, 7, 9, 11, 13, 13]
    deg_plus_1 = [7, 7, 10, 10, 13, 16]
    efl_cols = [
        c01["PG(2,2)_Fano"]["greedy_colors"],
        c01["NearPencil_7"]["greedy_colors"],
        4,
        c02["descending_colors"],
        c01["PG(2,3)_Proj3"]["greedy_colors"],
        c13["STS(13)"]["efl_colors"],
    ]

    x = np.arange(len(labels))
    w = 0.25
    b1 = ax1.bar(x - w, n_bounds, width=w, color="#64748b", label=r"EFL bound $n$")
    b2 = ax1.bar(x, deg_plus_1, width=w, color="#f59e0b", label=r"Degeneracy $+ 1$")
    b3 = ax1.bar(x + w, efl_cols, width=w, color="#0d9488", label=r"Certified $\chi$ (Lean / exact)")

    for bars, col in [(b1, "#334155"), (b2, "#b45309"), (b3, "#0f766e")]:
        for bar in bars:
            h = bar.get_height()
            ax1.text(bar.get_x() + bar.get_width() / 2, h + 0.35, f"{int(h)}", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=col)

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.8)
    ax1.set_ylim(0, 21.5)
    ax1.set_ylabel("Colors / Bound", fontsize=9.8)
    ax1.set_title(r"Degeneracy $+1$ Fails $\mathrm{AG}(2,3)$ & $\mathrm{STS}(13)$, Yet $\chi \leq n$", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax1)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=8.0)

    # Right: PG(2, q) strict margin (q+1)*q = n - 1 < n
    qs = [r["q"] for r in c06[:10]]
    ns = [r["n_points"] for r in c06[:10]]
    degs = [r["line_intersection_degree"] for r in c06[:10]]

    ax2.plot(qs, ns, marker="s", color="#1e3a8a", linewidth=2.0, label=r"$n = q^2 + q + 1$ (points)")
    ax2.plot(qs, degs, marker="o", linestyle="--", color="#059669", linewidth=1.8, label=r"$\Delta_{\mathrm{int}} = q(q+1) = n - 1$")
    ax2.fill_between(qs, degs, ns, color="#10b981", alpha=0.18, label="Exact gap $= 1$ below critical $n$")
    ax2.set_xlabel(r"Projective order $q$", fontsize=9.8)
    ax2.set_ylabel("Value", fontsize=9.8)
    ax2.set_xticks(qs)
    ax2.set_ylim(0, 128)
    ax2.set_title(r"Universal Non-Criticality of $\mathrm{PG}(2,q)$ ($\Delta_{\mathrm{int}} = n-1$)", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax2)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=8.2)

    fig.suptitle("Erdős–Faber–Lovász Benchmarks: Chromatic Bounds & Projective Non-Criticality", fontsize=12.4, fontweight="bold", y=1.01)
    fig.tight_layout()
    out = ASSETS_DIR / "fig1_efl_families_chromatic.png"
    fig.savefig(out, bbox_inches="tight", dpi=300)
    plt.close(fig)
    return out


def fig2_greedy_order_separation():
    """Fig 2: Ordering dichotomy on n=7 (small-first 8 > 7 vs size-descending <=7) & LTS >= n-6."""
    c03 = load_cert("C03")
    c12 = load_cert("C12")["rows"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7), dpi=300)

    adv_cols = c03["adversarial_coloring"]
    desc_cols = c03["descending_coloring"]
    step_idx = np.arange(len(adv_cols))

    ax1.step(step_idx, np.array(adv_cols) + 1, where="mid", marker="o", markersize=4.5, color="#dc2626", linewidth=1.9, label=r"Small-first order: $8$ colors ($> 7$, FAILS)")
    ax1.step(step_idx, np.array(desc_cols) + 1, where="mid", marker="s", markersize=4.2, color="#0d9488", linewidth=1.9, linestyle="-.", label=r"Size-descending: $\leq 7$ colors (WINS)")
    ax1.axhline(7, color="#1e293b", linestyle="--", linewidth=1.3, label=r"EFL limit $n = 7$")
    ax1.set_xlabel(r"Greedy coloring step ($16$ blocks on $n=7$, $K_4 + 12\text{ edges}$)", fontsize=9.4)
    ax1.set_ylabel("Assigned color index (1-based)", fontsize=9.6)
    ax1.set_ylim(0, 11.4)
    ax1.set_yticks(range(1, 10))
    ax1.set_title(r"Adversarial Small-First Trap ($8 > 7$) vs Descending ($7$)", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax1)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.9)

    # Right: LTS b.card >= n - 6 residual budget
    ns = [r["n"] for r in c12]
    any_sz = [r["max_neighbors_any_size"] for r in c12]
    ge3_sz = [r["max_neighbors_size_ge3"] for r in c12]

    ax2.plot(ns, any_sz, marker="o", markersize=4.0, color="#1e3a8a", linewidth=2.0, label=r"Max neighbors $|B|(n-|B|)$ (incl. edges)")
    ax2.plot(ns, ge3_sz, marker="^", markersize=4.2, color="#d97706", linewidth=1.8, linestyle="--", label=r"Size $\geq 3$ neighbors $\lfloor |B|(n-|B|)/2 \rfloor$")
    ax2.set_xlabel(r"Space size $n$ (with $|B| \geq n - 6$)", fontsize=9.6)
    ax2.set_ylabel("Max intersection neighbors", fontsize=9.6)
    ax2.set_ylim(0, 145)
    ax2.set_title(r"Left-to-Solve $|b| \geq n-6$ Neighbor Envelope ($n = 7 \dots 25$)", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax2)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.95, fontsize=8.1)

    fig.suptitle(r"Ordering Sensitivity & Left-to-Solve Large-Block Neighbor Envelopes", fontsize=12.4, fontweight="bold", y=1.01)
    fig.tight_layout()
    out = ASSETS_DIR / "fig2_greedy_order_separation.png"
    fig.savefig(out, bbox_inches="tight", dpi=300)
    plt.close(fig)
    return out


def fig3_lts_n11_k5_structure():
    """Fig 3: Exact structure of n=11 (|b|=5) LTS regime & normalized chromatic hierarchy."""
    c02 = load_cert("C02")
    c13 = load_cert("C13")["rows"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.7), dpi=300)

    blks = c02["blocks"]
    cols = c02["coloring_descending"]
    sizes = [len(b) for b in blks]
    b_idx = np.arange(len(blks))

    # Color code bars by block size
    color_map = {5: "#1e3a8a", 4: "#7c3aed", 3: "#0d9488", 2: "#94a3b8"}
    bar_cols = [color_map[s] for s in sizes]
    ax1.bar(b_idx, np.array(cols) + 1, color=bar_cols, width=0.72)
    ax1.axhline(11, color="#dc2626", linestyle="--", linewidth=1.4, label=r"EFL threshold $n = 11$")
    # Manual legend patches for sizes
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor="#1e3a8a", label=r"$|B|=5$ (deg $19$)"),
        Patch(facecolor="#7c3aed", label=r"$|B|=4$"),
        Patch(facecolor="#0d9488", label=r"$|B|=3$ ($9$ triples)"),
        Patch(facecolor="#94a3b8", label=r"$|B|=2$ ($12$ edges)"),
        plt.Line2D([0], [0], color="#dc2626", linestyle="--", linewidth=1.4, label=r"EFL bound $n = 11$"),
    ]
    ax1.set_xlabel(r"Block index ($23$ blocks covering $\binom{11}{2}=55$ pairs)", fontsize=9.4)
    ax1.set_ylabel("Assigned color (1-based)", fontsize=9.6)
    ax1.set_ylim(0, 13.0)
    ax1.set_title(r"LTS $n=11$ Regime ($|b|=5$): Valid $8$-Coloring ($\leq 11$)", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax1)
    ax1.legend(handles=handles, loc="upper left", ncol=2, frameon=True, facecolor="white", framealpha=0.95, fontsize=7.6)

    # Right: C13 hierarchy normalized by n
    names = [r["name"] for r in c13]
    omega_n = [r["star_clique_omega"] / r["n"] for r in c13]
    chi_n = [r["efl_colors"] / r["n"] for r in c13]

    x2 = np.arange(len(names))
    w2 = 0.34
    bars_o = ax2.bar(x2 - w2 / 2, omega_n, width=w2, color="#64748b", label=r"Star clique ratio $\omega_{\mathrm{star}}/n$")
    bars_c = ax2.bar(x2 + w2 / 2, chi_n, width=w2, color="#0d9488", label=r"Certified color ratio $\chi/n \leq 1$")
    ax2.axhline(1.0, color="#dc2626", linestyle="--", linewidth=1.3, label=r"EFL limit ($\chi/n = 1$)")
    for b in list(bars_o) + list(bars_c):
        h = b.get_height()
        ax2.text(b.get_x() + b.get_width() / 2, h + 0.025, f"{h:.2f}", ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#0f172a")

    ax2.set_xticks(x2)
    ax2.set_xticklabels(names, fontsize=8.8)
    ax2.set_ylim(0, 1.42)
    ax2.set_ylabel(r"Ratio to $n$", fontsize=9.6)
    ax2.set_title(r"Normalized Clique Lower vs Chromatic Upper Bounds", fontsize=10.4, fontweight="bold", pad=10)
    style_ax(ax2)
    ax2.legend(loc="upper right", ncol=1, frameon=True, facecolor="white", framealpha=0.95, fontsize=7.9)

    fig.suptitle(r"Left-to-Solve $n=11$ Regime Coloring & Rational Chromatic Ratios", fontsize=12.4, fontweight="bold", y=1.01)
    fig.tight_layout()
    out = ASSETS_DIR / "fig3_lts_n11_k5_structure.png"
    fig.savefig(out, bbox_inches="tight", dpi=300)
    plt.close(fig)
    return out


def main():
    paths = [
        fig1_efl_families_and_projective(),
        fig2_greedy_order_separation(),
        fig3_lts_n11_k5_structure(),
    ]
    print("GENERATED_FIGURES_16:")
    for p in paths:
        print(f"  {p} {p.stat().st_size}")


if __name__ == "__main__":
    main()
