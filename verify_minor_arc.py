"""Rigorous enclosures for J_N / N. Python 3 on 64-bit Linux with libmpfi and libmpfr.
Run: python3 verify_minor_arc.py
Only interval arithmetic and exact integer arithmetic enter the final enclosures.
"""
import ctypes as ct
from ctypes.util import find_library
from fractions import Fraction
from math import gcd, isqrt
import sys

BITS = 192
SHIFT = 40
SCALE = 1 << SHIFT
P = ct.c_void_p
I = ct.c_long
assert ct.sizeof(I) == 8
fi = ct.CDLL(find_library("mpfi"))
fr = ct.CDLL(find_library("mpfr"))

def bind(library, name, result, *args):
    fn = getattr(library, name)
    fn.restype = result
    fn.argtypes = args
    return fn

init = bind(fi, "mpfi_init2", None, P, I)
clear = bind(fi, "mpfi_clear", None, P)
setint = bind(fi, "mpfi_set_si", ct.c_int, P, I)
plus = bind(fi, "mpfi_add", ct.c_int, P, P, P)
times = bind(fi, "mpfi_mul", ct.c_int, P, P, P)
divide = bind(fi, "mpfi_div", ct.c_int, P, P, P)
mulint = bind(fi, "mpfi_mul_si", ct.c_int, P, P, I)
divint = bind(fi, "mpfi_div_si", ct.c_int, P, P, I)
logarithm = bind(fi, "mpfi_log", ct.c_int, P, P)
sine = bind(fi, "mpfi_sin", ct.c_int, P, P)
putpi = bind(fi, "mpfi_const_pi", ct.c_int, P)
getleft = bind(fi, "mpfi_get_left", ct.c_int, P, P)
getright = bind(fi, "mpfi_get_right", ct.c_int, P, P)
initfr = bind(fr, "mpfr_init2", None, P, I)
clearfr = bind(fr, "mpfr_clear", None, P)
scale2 = bind(fr, "mpfr_mul_2si", ct.c_int, P, P, I, ct.c_int)
integer = bind(fr, "mpfr_get_si", I, P, ct.c_int)
RNDU, RNDD = 2, 3

class Intervals:
    def __init__(self):
        self.buffers = []
        self.scratch = (I * 32)()
        initfr(self.scratch, BITS)

    def box(self, value=0):
        b = (I * 32)()
        init(b, BITS)
        setint(b, value)
        self.buffers.append(b)
        return b

    def limits(self, v):
        a = self.scratch
        getleft(a, v)
        scale2(a, a, SHIFT, RNDD)
        lo = integer(a, RNDD)
        getright(a, v)
        scale2(a, a, SHIFT, RNDU)
        hi = integer(a, RNDU)
        assert -(1 << 62) < lo <= hi < (1 << 62)
        return lo, hi

    def close(self):
        for b in self.buffers:
            clear(b)
        clearfr(self.scratch)

def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            for q in range(p*p, n+1, p):
                sieve[q] = 0
    return [p for p in range(2, n+1) if sieve[p]]

def moebius(n):
    value = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            value = -value
        p += 1
    return -value if n > 1 else value

def ramanujan(d, h):
    return sum(v * moebius(d//v) for v in range(1, gcd(d,h)+1)
               if d % v == 0 and h % v == 0)

def convolution(a, b):
    # Each input digit is nonnegative. Choose a radix large enough for every product coefficient.
    size = (min(len(a),len(b)) * max(a) * max(b)).bit_length()
    width = max(1, (size+7)//8)
    def pack(values):
        return int.from_bytes(b"".join(v.to_bytes(width,"little") for v in values),"little")
    n = len(a)+len(b)-1
    out = (pack(a)*pack(b)).to_bytes(n*width,"little")
    return [int.from_bytes(out[i*width:(i+1)*width],"little") for i in range(n)]

def enclose(n):
    assert n >= 100 and n % 2 == 0
    bank = Intervals()
    pi = bank.box()
    putpi(pi)
    ln = bank.box(n)
    logarithm(ln, ln)
    ln_lo, ln_hi = bank.limits(ln)
    qmax = ln_lo // SCALE
    assert qmax == ln_hi // SCALE and 2*ln_hi**2 < n*SCALE**2
    primes = primes_to(n)
    logs = {}
    logbounds = {}
    f = [[0]*(n+1) for _ in range(2)]
    pos = [[0]*(n+1) for _ in range(2)]
    neg = [[0]*(n+1) for _ in range(2)]
    rs = [r for r in primes if r**10 > n and r*r <= n]
    accum, work = bank.box(), bank.box()
    j = 0
    for q in primes:
        lq = bank.box(q)
        logarithm(lq, lq)
        logs[q] = lq
        logbounds[q] = bank.limits(lq)
        f[0][q], f[1][q] = logbounds[q]
        while j < len(rs) and rs[j]**2 < q:
            setint(work, 1)
            divint(work, work, rs[j])
            plus(accum, accum, work)
            j += 1
        times(work, accum, lq)
        pos[0][q], pos[1][q] = bank.limits(work)
    for r in rs:
        for s in primes:
            if r*s > n:
                break
            if s > r:
                neg[0][r*s], neg[1][r*s] = logbounds[s]

    lo = [v-w for v,w in zip(convolution(f[0],pos[0]), convolution(f[1],neg[1]))]
    hi = [v-w for v,w in zip(convolution(f[1],pos[1]), convolution(f[0],neg[0]))]
    angles = {}
    c = {}
    ker = [(0,0)] * (n+1)
    setint(accum,0)
    for d in range(1,qmax+1):
        c[d] = [ramanujan(d,h) for h in range(d)]
        mulint(work, ln, 2*c[d][0])
        divint(work, work, d*n)
        plus(accum, accum, work)
        angles[d] = bank.box()
        times(angles[d], pi, ln)
        mulint(angles[d], angles[d], 2)
        divint(angles[d], angles[d], d*n)
    ker[0] = bank.limits(accum)
    for h in range(1,n+1):
        setint(accum,0)
        for d in range(1,qmax+1):
            coeff = c[d][h % d]
            if coeff:
                mulint(work, angles[d], h)
                sine(work, work)
                mulint(work, work, coeff)
                plus(accum, accum, work)
        divide(work, accum, pi)
        divint(work, work, h)
        ker[h] = bank.limits(work)
    major_lo = major_hi = 0
    for k, (a,b) in enumerate(zip(lo,hi)):
        v,w = ker[abs(k-n)]
        products = (a*v,a*w,b*v,b*w)
        major_lo += min(products)
        major_hi += max(products)
    den = SCALE**3*n
    lower = Fraction(lo[n]*SCALE-major_hi,den)
    upper = Fraction(hi[n]*SCALE-major_lo,den)
    bank.close()
    return lower,upper

def decimal_bracket(lo,hi,digits):
    m = 10**digits
    a,b = (lo*m).__floor__(),(hi*m).__ceil__()
    def fmt(z):
        return ("-" if z<0 else "")+str(abs(z)//m)+"."+str(abs(z)%m).zfill(digits)
    return "["+fmt(a)+", "+fmt(b)+"]"

if __name__ == "__main__":
    choices = list(map(int,sys.argv[1:])) or [708,10000]
    for n in choices:
        a,b = enclose(n)
        print(n, decimal_bracket(a,b,8), flush=True)
