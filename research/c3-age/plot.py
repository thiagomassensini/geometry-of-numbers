"""Compare age envelopes and sensitivity to coefficient rounding."""

import csv
from flint import arb
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator


def upper(x):
    return float(arb(x).abs_upper().log() / arb(10).log())


fig, axes = plt.subplots(1, 2, figsize=(12, 5))
for ax, sector in zip(axes, "HK"):
    for d, col in [(35, "#046868"), (50, "#b34618")]:
        with open(f"{sector}{d}-ages.csv") as f:
            data = list(csv.DictReader(f))
        ax.plot(
            [int(r["age"]) for r in data],
            [upper(r["max_cost_upper"]) for r in data],
            color=col,
            label=f"{d} casas",
            lw=1.6,
        )
    ax.axvspan(1, 9.5, color="#e4e9ed", zorder=-1)
    ax.set(xlabel="Idade da direção (n − i)", ylim=(-120, 0), xlim=(1, 103))
    ax.set_title("H · par" if sector == "H" else "K · ímpar", loc="left", weight="bold")
    ax.grid(axis="y", alpha=0.22)
    ax.spines[["top", "right"]].set_visible(False)
    ax.xaxis.set_major_locator(MultipleLocator(20))
    ax.legend(frameon=False, loc="center right")
axes[0].set_ylabel("log₁₀ do maior custo superior por idade")
fig.suptitle(
    "C3 · A precisão da base altera o perfil de custos", fontsize=16, weight="bold"
)
fig.text(
    0.5,
    0.025,
    "Faixa cinza — idades que também ocorrem no prefixo histórico. Cada ponto é o máximo até a ordem 104.",
    ha="center",
    fontsize=10,
)
fig.tight_layout(rect=(0, 0.07, 1, 0.96))
fig.savefig("age.png", dpi=160)
