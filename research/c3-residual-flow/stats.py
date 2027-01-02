import csv
from flint import arb
from pathlib import Path
from collections import Counter

for folder, limit in [("", 24), ("holdout", 32)]:
    with (Path(folder) / "steps.csv").open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == 24 * (limit - 1)
    rows = [
        r
        for r in data
        if int(r["n"]) > int(r["head_prefix"]) and (limit == 24 or int(r["n"]) > 24)
    ]
    outside = [r for r in rows if abs(int(r["peak"]) - int(r["head_prefix"])) > 1]
    print(
        "N",
        limit,
        "cases",
        len(rows),
        "outside",
        len(outside),
        "omitted>pivot",
        sum(arb(r["outside_over_pivot"]) > 1 for r in rows),
    )
    print("min window share", min(arb(r["band_fraction"]).lower() for r in rows))
    print(
        "exceptions",
        Counter(
            (r["cut"], r["sector"], r["n"], r["head_prefix"], r["peak"])
            for r in outside
        ),
    )
