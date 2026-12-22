"""Numerical check of (33)–(35) for a finite mixture of shell measures.

This tests only the spectral formulas. The chosen masses and weights
do not specify a field theory. Use Python with mpmath, installed by SymPy.
"""
from functools import lru_cache
from mpmath import mp

mp.dps = 48
# Atoms of theta_0 and theta_2 in (24), with their positive weights.
scalar = [(mp.mpf("1"), 9)]
spin = [(mp.mpf("1.6"), 1), (mp.mpf("3"), 4)]
edge = min(m for m, _ in spin)


@lru_cache(maxsize=None)
def readings(t):
    u = t + 2

    def moments(m):
        # Radial integration in |k| with the three weights 1, |k|^2, |k|^4.
        def integrate(j):
            def shell(k):
                e = mp.sqrt(m*m+k*k)
                return (k**(2+2*j)/e)*mp.exp(-u*k*k/(e+m))
            return 2*mp.pi*mp.exp((1-u)*m)*mp.quad(shell, [0, 1, mp.inf])
        return [integrate(j) for j in range(3)]

    # Integrate the two component formulas separately.
    b, c = mp.mpf(0), mp.mpf(0)
    for m, w in scalar:
        p4 = moments(m)[2]
        b += w*p4/15
        c += w*p4
    for m, w in spin:
        p0, p2, p4 = moments(m)
        b += w*(m**4*p0/2 + m**2*p2/3 + 2*p4/45)
        c += w*2*p4/3

    # Recompute with a different variable z = u (E - M) and only spin weight.
    y = mp.mpf(0)
    for m, w in spin:
        def integrand(z):
            return (mp.exp(-z)*mp.sqrt(z*(2*m+z/u))
                    *((m+z/u)**2 + m**2/2))
        y += (10*mp.pi*w*m**2 * mp.exp((1-u)*m) / mp.power(u, mp.mpf('1.5'))
              * mp.quad(integrand, [0, 1, mp.inf]))
    if not y > 0 or abs((15*b-c)/y-1) >= mp.mpf("1e-28"):
        raise ArithmeticError(f"Failed comparison at t={t}")
    return y, (15*b+c)/y


def main():
    print("Spin edge", edge)
    print("  t        raw ratio mass       corrected mass        (15B+C)/Y")
    prev = mp.inf
    for t in (0, 1, 2, 4, 8, 16, 32, 48):
        y, amplification = readings(t)
        raw = mp.log(y / readings(t+1)[0])
        corrected = raw - mp.mpf('1.5') * mp.log1p(mp.mpf(1)/(t+2))
        if not (edge <= corrected <= prev and corrected < raw):
            raise ArithmeticError(f"Failed upper bound or monotonicity at t={t}")
        prev = corrected
        numbers = (raw, corrected, amplification)
        print(f"{t:3d} " + " ".join(f"{mp.nstr(x, 12):>19s}" for x in numbers))
    print("PASS  independent radial integrals and finite-time estimates")


if __name__ == "__main__":
    main()
