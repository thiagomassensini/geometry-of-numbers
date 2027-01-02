"""Compare allocations for the hybrid boxes of GoN #349."""
from pathlib import Path
import re
from fractions import Fraction as F

root = Path(__file__).resolve().parent.parent


def boxes(path, name, size):
    data = (root / path).read_text().split("def " + name + " ", 1)[1].split("\ndef ", 1)[0]
    pairs = re.findall(r"Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?", data)
    assert len(pairs) == size
    result = [(F(int(a), 10**60), F(int(b), 10**60)) for a, b in pairs]
    assert all(a <= b for a, b in result)
    return result


def magnitude(box):
    return max(map(abs, box))


border = boxes("correlated-hankel-eight/EightTrial.lean", "newPairingTable", 16)
for shift, path in enumerate(["seventh-even-centered-source/EvenTrialData.lean",
                              "ridge-occupation-seven/OddSevenTrial.lean"]):
    old = boxes(path, "trialPairingTable", 49)
    b = border[8*shift:8*shift+8]
    g = [[old[7*i+j] if max(i,j)<7 else b[min(i,j)] for j in range(8)] for i in range(8)]
    m = F(1001 if shift else 3801, 10000)
    w = [g[i][i][0]-m-sum(max(magnitude(g[i][j]), magnitude(g[j][i]))
                           for j in range(8) if i != j) for i in range(8)]
    new = boxes("correlated-hankel-nine/NineTrial.lean","newPairingTable",18)[9*shift:9*shift+9]
    u = list(map(magnitude,new[:-1]))
    C = new[-1][0]-m
    assert min(w+u+[C]) > 0
    print("HK"[shift], "half total", float((sum(w)+C)/2))
    for keep in [F(0), F(1,2), F(72 if shift else 91,100)]:
        z = [min(y,(1-keep)*x) for x,y in zip(w,u)]
        eta = C-sum(y*y/d for y,d in zip(u,z))
        print(float(keep), "eta",float(eta),"total",float(sum(w)-sum(z)+eta),
              "min share",float(min(eta/C, min(1-d/x for d,x in zip(z,w)))),
              "capped", [i+1 for i,d in enumerate(z) if d<u[i]])
        assert eta >= keep*C
    rho = F(7319 if shift else 9170,10000)
    cost = sum(y*y/x for x,y in zip(w,u))
    assert (1-rho-F(1,10000))**2*C < cost <= (1-rho)**2*C
    eta = C-cost/(1-rho)
    print("balanced", float(rho), "eta",float(eta),"total",float(rho*sum(w)+eta))
    print("maximin",1-float(sum(y*y/x for x,y in zip(w,u))/C)**.5)
