"""Retained action, not whole-program memory. Linux /proc, fresh copies."""

from action import Action, f, dot, Path, arb
from statistics import median
import csv, time, gc


def rss():
    return int(Path("/proc/self/status").read_text().split("VmRSS:")[1].split()[0])


def clone(obj):
    if isinstance(obj, arb):
        return arb(obj)
    return [clone(x) for x in obj]


def slope(data):
    pool = [clone(data) for _ in range(8)]
    before = rss()
    pool.extend(clone(data) for _ in range(80))
    return (rss() - before) / 80


def speed(fn):
    fn()
    times = []
    for _ in range(9):
        t = time.perf_counter_ns()
        for j in range(4):
            fn()
        times.append((time.perf_counter_ns() - t) / 4000)
    return median(times)


def count(o):
    return 1 if isinstance(o, arb) else sum(map(count, o))


def dense(n, m):
    P, _ = f.head_basis(f.full, 0, n)
    Q = f.gram(f.asmat(P, 12), f.full, 0).tolist()
    for k in range(m):
        assert Q[k][k] > 0
        for j in range(k + 1, n):
            for i in range(j, n):
                Q[i][j] = Q[j][i] = Q[i][j] - Q[i][k] * Q[k][j] / Q[k][k]
    return [r[m:] for r in Q[m:]]


def report():
    # Measure both methods in separate child processes for each RSS slope.
    import os

    with open("benchmark.csv", "w") as fp:
        out = csv.writer(fp, lineterminator="\n")
        out.writerow(["n", "m", "method", "arb_slots", "rss_KiB_per_copy", "median_us"])
        for n in (16, 31):
            for m in (0, n // 2):
                op = Action(f.full, n, m, 12)
                matrix = dense(n, m)
                x = [arb((-1) ** i * (i + 1)) / 37 for i in range(n - m)]
                mat = lambda: [dot(row, x) for row in matrix]
                tri = [row[: i + 1] for i, row in enumerate(matrix)]

                def packed():
                    return [
                        sum(tri[max(i, j)][min(i, j)] * v for j, v in enumerate(x))
                        for i in range(len(x))
                    ]

                assert all(a.overlaps(b) for a, b in zip(mat(), packed()))
                compact = lambda: op.apply(x)
                assert all(a.overlaps(b) for a, b in zip(mat(), compact()))
                for i in range(n - m):
                    v = op.apply([arb(int(j == i)) for j in range(n - m)])
                    assert all(a.overlaps(b) for a, b in zip(v, matrix[i]))
                for method, data, fn in [
                    ("dense", matrix, mat),
                    ("triangle", tri, packed),
                    ("stream", [op.h, op.ref, op.orth], compact),
                ]:
                    gc.collect()
                    fp.flush()
                    pid = os.fork()
                    if not pid:
                        out.writerow(
                            [n, m, method, count(data), slope(data), speed(fn)]
                        )
                        fp.flush()
                        os._exit(0)
                    assert os.waitpid(pid, 0)[1] == 0


report()
