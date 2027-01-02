"""C3/48 Arb source. Extracted from the historical HEX probes, see README."""

from math import factorial
from flint import arb, acb, arb_series, ctx
import sys

BOUNDARY = (
    531440,
    -1062856,
    531116,
    534040,
    -1077806,
    596896,
    303810,
    -420006,
    -965379,
    3428360,
    -5731741,
    6760781,
    -6229340,
    4668859,
    -2896919,
    1496820,
    -642876,
    227631,
    -65455,
    14924,
    -2599,
    325,
    -26,
    1,
)


def head_and_factor(m, z):
    s = arb(1) / 2 + z

    def sample(n):
        return (-s * arb(n).log()).exp()

    g = arb_series([1])
    for k in range(m):
        a = 3 * k + 2
        g += sample(a) - 2 * sample(a + 1) + sample(a + 2)
    for k, b in enumerate(BOUNDARY):
        g += arb(b) / 729**2 * sample(3 * m + 2 + k)
    factor = s * (s - 1) * (-s * arb.pi().log() / 2).exp() * (s / 2).gamma() / 2
    factor /= 1 - ((1 - s) * arb(3).log()).exp()
    return g, factor


def material_coefficients(order):
    """B(v) = 3*((1-exp(-v))/v)^25/(1+exp(-v)+exp(-2v))."""
    old_cap = ctx.cap
    try:
        ctx.cap = order + 1
        v = arb_series([0, 1])
        g = arb_series([arb((-1) ** j) / factorial(j + 1) for j in range(order + 1)])
        b = 3 * g**25 / (1 + (-v).exp() + (-2 * v).exp())
        return [b[j] for j in range(order + 1)]
    finally:
        ctx.cap = old_cap


def tail_remainder(x, order, shift=0, wide_disk=False):
    """Disk error for U at |z| <= 1/4 after the Gamma integration."""
    a = arb(51) / 2 + shift
    radius = arb(1) / 4
    if wide_disk:
        material_radius = arb(2)
        majorant = arb(10**25)
        # With v = u + i*v_im, the squared modulus of 1+2*cosh(v)
        # equals 4*(cos(v_im)+cosh(u)/2)^2 + 3*sinh(u)^2.
        denominator = 1 + 2 * material_radius.cos()
        if not (denominator > arb(1) / 6):
            raise ArithmeticError("the material disk denominator is unresolved")
    else:
        material_radius = arb(3) / 2
        majorant = arb(10**19)
        denominator = 5 - 2 * material_radius.cosh()
    scaled_cutoff = x * material_radius
    if not (
        denominator > 0 and 3 * (26 * material_radius).exp() / denominator < majorant
    ):
        raise ArithmeticError("the material disk majorant is unresolved")
    rgamma = acb(arb(arb(1) / 2 + shift, radius), arb(0, radius)).rgamma().abs_upper()

    def moments(j):
        return sum((a + j + sign * radius).gamma() for sign in (-1, 1))

    def truncated_moments(j):
        return sum(
            (scaled_cutoff / 2).gamma_upper(a + j + sign * radius) for sign in (-1, 1)
        )

    near = 2 * majorant * moments(order + 1) / scaled_cutoff ** (order + 1)
    far = 3 * truncated_moments(0) + majorant * sum(
        truncated_moments(j) / scaled_cutoff**j for j in range(order + 1)
    )
    return (rgamma * (near + far) / (3 * 729**2)).abs_upper()


def material_tail(cutoff, z, coeffs, degree, shift=0, wide_disk=False):
    """Raw tail jets at s = 1/2 + shift + z, with an enclosure at that center."""
    x = arb(3 * cutoff + 2)
    a = arb(51) / 2 + shift
    phi = arb_series([1])
    total = arb_series([coeffs[0]])
    for j, b in enumerate(coeffs[1:]):
        phi *= (a + j + z) / x
        total += b * phi
    scale = arb_series([1])
    for j in range(25):
        scale *= arb(1) / 2 + shift + j + z
    u = scale * total / (3 * 729**2)
    error = tail_remainder(x, len(coeffs) - 1, shift, wide_disk)
    enclosed = arb_series([u[k] + arb(0, error * 4**k) for k in range(degree + 1)])
    return (-((a + z) * x.log())).exp() * enclosed, error


if __name__ == "__main__":
    ctx.prec = 8500
    ctx.cap = 421
    z = arb_series([0, 1])
    head, completion = head_and_factor(1200, z)
    print("head", flush=True)
    tail, rem = material_tail(1200, z, material_coefficients(1100), 420, wide_disk=True)
    log = (completion * (head + tail)).log()
    mom = [(-1) ** k * (k + 1) * log[2 * k + 2] for k in range(208)]
    with open(sys.argv[1], "w") as f:
        for x in mom:
            assert x.is_finite()
            print(x.str(2565), file=f)
    print("source", rem.str(10), mom[-1].str(10))
