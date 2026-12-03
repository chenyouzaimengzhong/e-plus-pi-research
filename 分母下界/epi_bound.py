"""Rigorous lower bound for the denominator of e+pi, if e+pi were rational.

Lemma: if x = p/q with q >= 1, and integers a, b > 0 satisfy 0 < |x - a/b| < delta,
then q > 1/(b*delta).  (Since x != a/b, |pb - aq| >= 1, so |x - a/b| >= 1/(bq).)

x = e + pi is enclosed in an Arb ball; a/b runs over convergents of the ball's
midpoint.  For each candidate we check with ball arithmetic that 0 < |x - a/b| < delta.
"""
import sys, time
import flint, gmpy2
from gmpy2 import mpz

digits = int(sys.argv[1])
prec = int(digits * 3.33) + 64
flint.ctx.prec = prec
t0 = time.time()
x = flint.arb(1).exp() + flint.arb.pi()
mid = x.mid()
rad = x.rad()
# exact dyadic midpoint m = M / 2^E
man, exp = mid.man_exp()
M, E = mpz(int(man)), int(exp)
assert E < 0
num, den = M, mpz(1) << (-E)
print(f"enclosure computed: {time.time()-t0:.1f}s, radius ~ 2^{float(rad.log()/flint.arb(2).log()):.0f}" if rad != 0 else "exact?")

# continued fraction of num/den, convergents until b^2 exceeds 1/rad
target_bits = (-E) // 2 - 40
p0, q0, p1, q1 = mpz(0), mpz(1), mpz(1), mpz(0)
a_, b_ = num, den
best = None
steps = 0
while b_ != 0:
    t = a_ // b_
    a_, b_ = b_, a_ - t * b_
    p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
    steps += 1
    if q1.bit_length() > target_bits:
        break
print(f"CF steps: {steps}, time {time.time()-t0:.1f}s")

# check last few convergents rigorously
results = []
pp, qq, pc, qc = p0, q0, p1, q1
for (a, b) in [(pp, qq), (pc, qc)]:
    diff = x - flint.arb(flint.fmpz(int(a))) / flint.arb(flint.fmpz(int(b)))
    ad = abs(diff)
    lower = ad.lower()
    upper = ad.upper()
    if not (lower > 0):
        print("ball contains a/b; skip")
        continue
    # q > 1/(b*upper)
    bound = 1 / (flint.arb(flint.fmpz(int(b))) * flint.arb(upper))
    bl = bound.lower()
    log10 = (flint.arb(bl).log() / flint.arb(10).log()).lower()
    results.append(float(log10))
    print(f"b has {len(str(b))} digits; certified: q > 10^{float(log10):.2f}")
print(f"BEST: if e+pi = p/q then q > 10^{max(results):.2f}  (digits={digits}, total {time.time()-t0:.1f}s)")
