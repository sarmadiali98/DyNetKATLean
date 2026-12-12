"""Plot fresh-process latency, including right-censored process runs."""
import argparse
import csv
import pathlib
from collections import defaultdict

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D


def plot(summary, output, timeout):
    with summary.open() as file:
        cases = [row for row in csv.DictReader(file) if row["mode"] == "cold"]
    if not cases:
        raise ValueError("No fresh-process results")
    groups = defaultdict(list)
    for row in cases:
        groups[row["family"]].append(row)
    fig, axes = plt.subplots(1, 4, figsize=(10.8, 3.35), sharey=True,
                             layout="constrained")
    engines = {"lean": ("NetKATLean", "#0072b2"), "katch": ("KATch", "#d55e00")}
    family_titles = {"chain": "Directed chain", "grid": "Grid",
                     "pipeline": "Independent writes", "topology": "Topology Zoo"}
    xlabels = {"chain": "Nodes", "grid": "Side length", "pipeline": "Fields",
               "topology": "Topology"}
    for ax, (family, rows) in zip(axes, groups.items(), strict=True):
        scales = list(dict.fromkeys(row["scale"] for row in rows))
        for row in rows:
            center = scales.index(row["scale"])
            equal = row["expected"] == "True"
            for i, (engine, (_, color)) in enumerate(engines.items()):
                x = center + (-.18 if equal else .18) + (-.065 if i == 0 else .065)
                wall = row[f"{engine}_wall_ns"]
                if wall:
                    ax.scatter(x, float(wall) / 1e9, s=25, edgecolor=color,
                               facecolor=color if equal else "white", zorder=3)
                if int(row[f"{engine}_timeouts"]):
                    ax.scatter(x, timeout, s=38, marker="^", color=color, zorder=4)
        ax.axhline(timeout, linestyle=":", linewidth=1, color="0.48")
        ax.set_yscale("log")
        ax.grid(axis="y", which="major", linewidth=.5, alpha=.5)
        ax.set_title(family_titles[family], fontsize=10, loc="left")
        ax.set_xlabel(xlabels[family], fontsize=9)
        labels = {name: name for name in scales} | {"Belnet2003": "Belnet"}
        ax.set_xticks(range(len(scales)), [labels[name] for name in scales], fontsize=8)
        ax.set_xlim(-.5, len(scales) - .5)
    axes[0].set_ylabel("Fresh-process wall time (s)", fontsize=9)
    labels = [Line2D([], [], linestyle="none", marker="o", color=color, label=name)
              for name, color in engines.values()]
    labels.extend([Line2D([], [], linestyle="none", marker="o", color="0.2", label="Equivalent"),
                   Line2D([], [], linestyle="none", marker="o", color="0.2",
                          markerfacecolor="white", label="Inequivalent"),
                   Line2D([], [], linestyle="none", marker="^", color="0.2", label="At least one timeout")])
    fig.legend(handles=labels, loc="outside lower center", ncols=5, frameon=False, fontsize=8)
    fig.savefig(output)


def plot_warm(summary, output):
    with summary.open() as file:
        rows = [row for row in csv.DictReader(file) if row["mode"] == "warm"]
    fig, ax = plt.subplots(figsize=(6.4, 4.1), layout="constrained")
    for i, row in enumerate(rows):
        if not int(row["paired_blocks"]):
            continue
        ratio = 1 / float(row["katch_over_lean"])
        low = 1 / float(row["ratio_max"])
        high = 1 / float(row["ratio_min"])
        filled = row["expected"] == "True"
        ax.errorbar(ratio, i, xerr=[[ratio - low], [high - ratio]], fmt="o",
                    color="#d55e00", markerfacecolor="#d55e00" if filled else "white",
                    markersize=4.6, capsize=3)
    ax.set_xscale("log")
    ax.axvline(1, linestyle=":", linewidth=1, color="0.48")
    ax.set_xlim(.9, 220)
    ticks = [1, 2, 5, 10, 20, 50, 100, 200]
    ax.set_xticks(ticks, [str(x) for x in ticks])
    ax.grid(axis="x", which="major", linewidth=.5, alpha=.5)
    labels = {"chain": "Chain", "grid": "Grid side", "pipeline": "Write fields",
              "topology": "Topology"}
    ax.set_yticks(range(len(rows)), [f"{labels[r['family']]} {r['scale']} · "
                                    f"{'equivalent' if r['expected']=='True' else 'inequivalent'}"
                                    for r in rows], fontsize=8)
    ax.invert_yaxis()
    ax.set_xlabel("Warmed API time ratio (NetKATLean / KATch)", fontsize=9)
    fig.savefig(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("summary", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--timeout", type=float, default=5)
    parser.add_argument("--warm", action="store_true")
    args = parser.parse_args()
    if args.warm:
        plot_warm(args.summary, args.output)
    else:
        plot(args.summary, args.output, args.timeout)


if __name__ == "__main__":
    main()
