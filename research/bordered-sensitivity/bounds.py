"""Check sufficient bounds on the actual hybrid boxes in GoN #347."""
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
    a = min(old[7*i+i][0] - sum(magnitude(old[7*i+j]) for j in range(7) if i != j)
            for i in range(7))
    c = b[-1][0]
    beta2 = sum(magnitude(x)**2 for x in b[:-1])
    print("HK"[shift], "a,c,beta²", *(float(x) for x in (a,c,beta2)))

    floor = F(1,10) if shift else F(38,100)
    reserve = F(1,1000)
    prev, target = floor + reserve/8, floor + reserve/9
    budget = (prev-target)*(c-target)
    assert a >= prev and c >= target and budget > beta2
    print("floor", floor, "used", float(beta2/budget))
