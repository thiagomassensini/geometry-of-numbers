from pathlib import Path
from fractions import Fraction as F
import re, math

root = Path(__file__).resolve().parent.parent
S = 10**60


def boxes(path):
    return [
        tuple(F(int(x), S) for x in z)
        for z in re.findall(
            r"Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?", path.read_text()
        )
    ]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    p = [x * y for x in a for y in b]
    return min(p), max(p)


def rat(x):
    return F(x), F(x)


def isum(xs):
    a = rat(0)
    for x in xs:
        a = add(a, x)
    return a


def table(p, name):
    t = p.read_text().split("def " + name)[1].split("\ndef ")[0]
    return [
        F(int(a), int(b)) for a, b in re.findall(r"\((-?\d+)\s*/\s*(\d+)\s*:\s*ℚ\)", t)
    ]


def bx(p, name):
    t = p.read_text().split("def " + name)[1].split("\ndef ")[0]
    return [
        tuple(F(int(x), S) for x in z)
        for z in re.findall(r"Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?", t)
    ]


def mag(a):
    return max(abs(x) for x in a)


def old_basis(shift):
    p = root / (
        "seventh-even-centered-source/EvenTrialData.lean"
        if shift == 0
        else "ridge-occupation-seven/OddSevenTrial.lean"
    )
    r = table(p, "trialCoefficientData")
    t = table(root / "correlated-hankel-eight/EightTrial.lean", "newColumn")
    z = table(root / "correlated-hankel-nine/NineTrial.lean", "newColumn")
    return [[r[7 * a + i] for a in range(7)] + [F(0)] * 3 for i in range(7)] + [
        t[8 * shift : 8 * shift + 8] + [F(0)] * 2,
        z[9 * shift : 9 * shift + 9] + [F(0)],
    ]


def reserve(shift):
    p = root / (
        "seventh-even-centered-source/EvenTrialData.lean"
        if shift == 0
        else "ridge-occupation-seven/OddSevenTrial.lean"
    )
    old = bx(p, "trialPairingTable")
    eight = bx(root / "correlated-hankel-eight/EightTrial.lean", "newPairingTable")[
        8 * shift : 8 * shift + 8
    ]
    nine = bx(root / "correlated-hankel-nine/NineTrial.lean", "newPairingTable")[
        9 * shift : 9 * shift + 9
    ]
    G = [
        [old[7 * i + j] if i < 7 and j < 7 else eight[min(i, j)] for j in range(8)]
        for i in range(8)
    ]
    m = F(1001, 10000) if shift else F(3801, 10000)
    w = [
        G[i][i][0]
        - sum(max(mag(G[i][j]), mag(G[j][i])) for j in range(8) if j != i)
        - m
        for i in range(8)
    ]
    u = list(map(mag, nine[:-1]))
    C = nine[-1][0] - m
    rho = F(72, 100) if shift else F(91, 100)
    spend = [min(v, (1 - rho) * a) for v, a in zip(u, w)]
    return (
        [a - z for a, z in zip(w, spend)]
        + [C - sum(v * v / z for v, z in zip(u, spend))],
        m,
        w,
    )


raw = boxes(root / "correlated-hankel-nine/box-input.txt")
t = raw[-3:] + boxes(root / "anisotropic-reserve/theta-eval.txt")


# Recover the full shared theta moment vector. Earlier three tables use
# '.finite' rather than 'Box.finite'; parse them separately.
def single(path, name):
    txt = (root / path).read_text().split("def " + name)[1]
    a, b = re.search(r"\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?", txt).groups()
    return F(int(a), S), F(int(b), S)


theta = (
    boxes(root / "sixth-even-source-schur/ThetaTwentyTwo.lean")
    + [
        single(
            "sixth-odd-twelve-sources/OddSourceTwentyFour.lean", "thetaTwentyFourBox"
        ),
        single(
            "seventh-even-centered-source/SourceTwentySix.lean", "thetaTwentySixBox"
        ),
        single("ridge-occupation-seven/OddSevenSource.lean", "thetaTwentyEightBox"),
        single("correlated-hankel-eight/EightSource.lean", "thetaThirtyBox"),
    ]
    + t
)
assert len(theta) == 21
# c = constant + A theta, with both incidences kept in each theta column.
TA = [[F(0) for _ in range(21)] for _ in range(21)]
TA[0][0] = -F(1, 4)
for j in range(1, 21):
    TA[j][j - 1] = F((-1) ** j * 4 * (2 * j) * (2 * j - 1), 4 * math.factorial(2 * j))
    TA[j][j] = F(-((-1) ** j), 4 * math.factorial(2 * j))


def from_theta(theta):
    return [
        add(
            rat(F(1, 2) if j == 0 else 0),
            isum(mul(rat(TA[j][k]), theta[k]) for k in range(21)),
        )
        for j in range(21)
    ]


def prefix(shift):
    C = [(a + b) / 2 for a, b in from_theta(theta)]
    H = []
    for n in range(20):
        H.append((-(n + 1) * C[n + 1] - sum(H[k] * C[n - k] for k in range(n))) / C[0])

    def inner(p, q):
        return sum(p[i] * q[j] * H[i + j + shift] for i in range(10) for j in range(10))

    P = old_basis(shift)
    A = [
        [inner(p, q) for q in P] + [inner(p, [F(int(k == 9)) for k in range(10)])]
        for p in P
    ]
    for k in range(9):
        pivot = A[k][k]
        A[k] = [x / pivot for x in A[k]]
        for j in range(9):
            if j != k:
                x = A[j][k]
                A[j] = [a - x * b for a, b in zip(A[j], A[k])]
    p = [F(int(k == 9)) - sum(A[j][-1] * P[j][k] for j in range(9)) for k in range(10)]
    diag = inner(p, p)
    scale = 10 ** int(round(-math.log10(float(diag)) / 2))
    if shift == 0:
        scale *= 10
    pp = [round(x * scale * 10**35) / F(10**35) for x in p]
    P.append(pp)
    return P
