#!/usr/bin/env python3
"""Checker for GSI-R-0019, cyclic Hadamard difference sets (Python 3 standard library only).

A cyclic Hadamard difference set has parameters (v, k, lambda) = (4n - 1, 2n - 1, n - 1). If D is one in Z_v
and w divides v, its image b on Z_w (b(y) = number of elements of D congruent to y mod w) has entries in
[0, v/w], sum k, and autocorrelation sum_y b(y) b(y + s) = n + lambda v/w for s = 0 and lambda v/w otherwise.

[1] The seven values left open by Baumert and Gordon: candidates, and no Mann certificate at any divisor.
[2] v = 9215, completely: multiplier 2, the images fixed by 2 at Z_5, Z_97 and Z_485 enumerated from scratch,
    and the fibre condition at Z_485, which no image meets.
[3] v = 3439: the finite steps of the class-group argument (the class group itself: check3439.gp, PARI/GP).
[4] 10000 < v < 100000: the candidates, the ledger, and every Mann certificate in it. A ledger row has a
    Mann certificate (p w j) or is marked open: nothing is claimed for it.
[5] SHA-256 digests of the data files.
Exit status 0 only if every check passes.
"""
import csv, hashlib, math, os, sys, time
from collections import Counter

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  FAILED:", msg)
    return cond


LIMIT = 100000
SIEVE = bytearray([1]) * (LIMIT + 1)
SIEVE[0] = SIEVE[1] = 0
for i in range(2, int(LIMIT**0.5) + 1):
    if SIEVE[i]:
        SIEVE[i * i :: i] = bytearray(len(SIEVE[i * i :: i]))
isprime = lambda x: bool(SIEVE[x])


def factor(x):
    f, p = {}, 2
    while p * p <= x:
        while x % p == 0:
            f[p] = f.get(p, 0) + 1
            x //= p
        p += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def order(a, m):
    a %= m
    if math.gcd(a, m) != 1:
        return None
    o, x = 1, a
    while x != 1 % m:
        x = x * a % m
        o += 1
    return o


def divisors(x):
    return [d for d in range(1, x + 1) if x % d == 0]


def is_candidate(v):
    """v = 3 mod 4, not prime, not a product of twin primes, not 2^t - 1 (the three known families)."""
    if v % 4 != 3 or isprime(v) or (v + 1) & v == 0:
        return False
    p = math.isqrt(v + 1) - 1
    return not (p * (p + 2) == v and isprime(p) and isprime(p + 2))


def mann_certificate(v):
    """(p, w, j) with p^(2a+1) || n, w | v, w > 1 and p^j = -1 (mod w), or None (Mann's test)."""
    n = (v + 1) // 4
    for p, e in sorted(factor(n).items()):
        if e % 2 == 0:
            continue
        for w in divisors(v)[1:]:
            o = order(p, w)
            if o and o % 2 == 0 and pow(p, o // 2, w) == w - 1:
                return p, w, o // 2
    return None


def mann_ok(v, p, w, j):
    n = (v + 1) // 4
    e = factor(n).get(p, 0)
    return isprime(p) and e % 2 == 1 and v % w == 0 and w > 1 and pow(p, j, w) == w - 1


def autocorr_ok(b, w, n, lam_m):
    s0 = sum(x * x for x in b)
    if s0 != n + lam_m:
        return False
    return all(sum(b[y] * b[(y + s) % w] for y in range(w)) == lam_m for s in range(1, w // 2 + 1))


SEVEN = [3439, 4355, 8591, 8835, 9135, 9215, 9423]
print(f"Checker for GSI-R-0019 (cyclic Hadamard difference sets).  Python {sys.version.split()[0]}")
print("[1] the seven values")
for v in SEVEN:
    n = (v + 1) // 4
    cert = mann_certificate(v)
    check(is_candidate(v), f"{v} is not a candidate")
    check(cert is None, f"{v} has a Mann certificate {cert}")
    print(f"  v = {v} = {factor(v)}, n = {n} = {factor(n)}: candidate, no Mann certificate at any divisor")

print("[2] v = 9215, k = 4607, lambda = 2303, n = 2304")
v, k, lam, n = 9215, 4607, 2303, 2304
check(math.gcd(n, v) == 1 and n > lam, "hypotheses of the second multiplier theorem")
o2, o3 = order(2, v), order(3, v)
in_3 = any(pow(3, i, v) == 2 for i in range(o3))
check(in_3, "2 is not a power of 3 mod v")
print(f"  gcd(n, v) = 1, n = 2^8 3^2 > lambda; ord(2) = {o2}, ord(3) = {o3}, 3 = 2^{next(i for i in range(o2) if pow(2, i, v) == 3)} mod v:")
print("  2 is a power of every prime divisor of n, hence a multiplier; gcd(2 - 1, v) = 1, so one translate of D is fixed by 2")


def orbits(w, t=2):
    seen, out = set(), []
    for x in range(w):
        if x in seen:
            continue
        o, y = [], x
        while y not in o:
            o.append(y)
            y = y * t % w
        seen.update(o)
        out.append(o)
    return out


sizes = Counter(len(o) for o in orbits(v))
print(f"  orbits of x -> 2x on Z_9215: {sum(sizes.values())}, sizes {dict(sorted(sizes.items(), reverse=True))}")
check(sizes == Counter({144: 60, 48: 10, 36: 2, 18: 1, 4: 1, 1: 1}), "orbit sizes")


def images(w, lower, split=None):
    """All b on Z_w constant on the orbits of 2, entries in [0, v/w], with the right autocorrelation, whose
    projection to each lower level u is one of the vectors in lower[u] (complete lists of images fixed by 2).
    The orbit values are enumerated in two halves (split: orbits over 0 and over the orbit of 1 in Z_split,
    and the rest), each pruned by the linear conditions and the sum of squares, and joined on them."""
    m, orbs = v // w, orbits(w)
    orbs.sort(key=lambda o: (len(o), o[0]))
    lam_m = lam * m
    target_sq = n + lam_m
    L = len(orbs)
    sq_w = [len(o) for o in orbs]
    if split:
        near = {0} | set(next(o for o in orbits(split) if 1 in o))
        A = [i for i in range(L) if orbs[i][0] % split in near]
    else:
        A = list(range(L))
    B = [i for i in range(L) if i not in A]
    import cmath
    units = [j for j in range(1, w) if math.gcd(j, w) == 1]
    reps = sorted({min(j * pow(2, e, w) % w for e in range(order(2, w))) for j in units})
    g = [[sum(cmath.exp(2j * cmath.pi * jj * y / w) for y in o) for o in orbs] for jj in reps]
    found = []
    for combo in _product([lower[u] for u in sorted(lower)]):
        cons = []
        for u, img in zip(sorted(lower), combo):
            for o_u in orbits(u):
                c = o_u[0]
                cons.append(([sum(1 for y in o if y % u == c) for o in orbs], img[c]))
        cons.append((sq_w, k))

        def half(idx):
            other = [i for i in range(L) if i not in idx]
            out = {}
            x = {}

            def rec(t, part, sq):
                if t == len(idx):
                    out.setdefault((tuple(part), sq), []).append(dict(x))
                    return
                i = idx[t]
                rest = idx[t + 1 :] + other
                for val in range(m + 1):
                    p2 = [p + c[i] * val for p, (c, _) in zip(part, cons)]
                    if any(q > tt or q + m * sum(c[r] for r in rest) < tt for q, (c, tt) in zip(p2, cons)):
                        continue
                    s2 = sq + sq_w[i] * val * val
                    if s2 > target_sq or s2 + m * m * sum(sq_w[r] for r in rest) < target_sq:
                        continue
                    x[i] = val
                    rec(t + 1, p2, s2)
                    del x[i]

            rec(0, [0] * len(cons), 0)
            return out

        HA, HB = half(A), half(B)
        for (pa, sa), xs in HA.items():
            kb = (tuple(tt - p for p, (_, tt) in zip(pa, cons)), target_sq - sa)
            for xa in xs:
                for xb in HB.get(kb, []):
                    vals = [xa.get(i, xb.get(i)) for i in range(L)]
                    # characters of order w: |chi(b)|^2 = n is necessary; discard only if far from n
                    if w > 1 and any(abs(abs(sum(a * b for a, b in zip(vals, gg))) ** 2 - n) > 0.5 for gg in g):
                        continue
                    b = [0] * w
                    for o, val in zip(orbs, vals):
                        for y in o:
                            b[y] = val
                    if autocorr_ok(b, w, n, lam_m):
                        found.append(b)
    return found


def _product(lists):
    if not lists:
        yield ()
        return
    for a in lists[0]:
        for rest in _product(lists[1:]):
            yield (a,) + rest


L5 = images(5, {})
L97 = images(97, {})
L485 = images(485, {5: L5, 97: L97}, split=97)
print(f"  images fixed by 2: Z_5: {len(L5)} {[(b[0], b[1]) for b in L5]}; Z_97: {len(L97)} (b(0), b(squares), b(non-squares)) = "
      f"{[(b[0], b[1], b[5]) for b in L97]}; Z_485: {len(L485)}")
check((len(L5), len(L97), len(L485)) == (1, 1, 32), "numbers of images at 5, 97, 485")


oid = {}
for i, o in enumerate(orbits(v)):
    for x in o:
        oid[x] = i
allowed = {}
for y in range(485):
    pieces = Counter(oid[x] for x in range(y, v, 485)).values()
    mask = 1
    for s in pieces:
        mask |= mask << s
    allowed[y] = mask
    if y % 97:
        check(sorted(set(pieces)) == [1, 3] and Counter(pieces) == Counter({3: 6, 1: 1}), f"fibre pieces over {y}")
print("  over every y in Z_485 with y != 0 mod 97 the fibre (19 points) is cut into one fixed point and six orbits of")
print("  size 3 of the stabiliser <2^48> (11 = 2^48 has order 3 mod 19), so b(y) = 0 or 1 (mod 3) there")
bad = [b for b in L485 if all(allowed[y] >> b[y] & 1 for y in range(485))]
offvals = sorted({tuple(sorted({b[y] for y in range(485) if y % 97})) for b in L485})
print(f"  values of the 32 images off the subgroup of order 5: {offvals}")
print(f"  images that meet the fibre condition: {len(bad)} of {len(L485)}  => no cyclic (9215, 4607, 2303) difference set")
check(not bad, "an image at Z_485 meets the fibre condition")

print("[3] v = 3439 = 19 * 181, n = 860 = 4 * 5 * 43: finite steps")
p = 181
o = {q: order(q, p) for q in (2, 5, 43)}
H = {pow(5, a, p) * pow(43, b, p) % p for a in range(15) for b in range(9)}
check(o == {2: 180, 5: 15, 43: 9} and len(H) == 45 and p - 1 not in H, "orders mod 181")
print(f"  orders mod 181: {o}; H = <5, 43> has order {len(H)} (odd), so -1 is not in H and M = fixed field of H is a")
print("  cyclic quartic CM field; 2 is inert in Q(zeta_181); over M, 5 has 3 primes of K above each prime (f = 15)")
print("  and 43 has 5 (f = 9); complex conjugation on M is s^2 for a generator s of Gal(M/Q)")
# classes in Cl(M) = Z/25 of p, s p, s^2 p, s^3 p above 5 and above 43 (bnfinit + bnfcertify in check3439.gp)
C5, C43 = [15, 5, 10, 20], [6, 17, 19, 8]
check(all((C[i] + C[i + 2]) % 25 == 0 for C in (C5, C43) for i in (0, 1)), "conjugate classes sum to 0")
principal = 0
for a1 in range(4):
    for a2 in range(4):
        for c1 in range(6):
            for c2 in range(6):
                cls = 15 * (a1 * C5[0] + (3 - a1) * C5[2] + a2 * C5[1] + (3 - a2) * C5[3])
                cls += 9 * (c1 * C43[0] + (5 - c1) * C43[2] + c2 * C43[1] + (5 - c2) * C43[3])
                principal += cls % 25 == 0
print(f"  ideal patterns for N_K/M(x): 4 * 4 * 6 * 6 = 576, principal: {principal}  => no cyclic (3439, 1719, 859) difference set")
check(principal == 0, "a principal pattern")

print("[4] 10000 < v < 100000")
cand = [x for x in range(10001, 100000) if is_candidate(x)]
c20 = sum(1 for x in cand if x < 20000)
print(f"  candidates: {c20} with v < 20000, {len(cand) - c20} with 20000 < v < 100000")
check((c20, len(cand) - c20) == (1979, 16317), "candidate counts")
rows = list(csv.DictReader(open(os.path.join(HERE, "data", "ledger.csv"))))
check([int(r["v"]) for r in rows] == cand, "ledger rows are exactly the candidates")
tally = Counter()
for r in rows:
    vv = int(r["v"])
    check(int(r["n"]) == (vv + 1) // 4, f"n for {vv}")
    if r["argument"] == "mann":
        check(r["difference_set"] == "none", f"row {vv}")
        pp, ww, jj = map(int, r["data"].split())
        check(mann_ok(vv, pp, ww, jj), f"Mann certificate for {vv}")
    else:
        check(r["difference_set"] == "open" and r["argument"] == r["data"] == "", f"row {vv}")
    tally[("v < 20000" if vv < 20000 else "v > 20000", r["argument"] or "open")] += 1
for key in sorted(tally):
    print(f"  {key[0]}: {key[1]:>4}  {tally[key]}")
check(dict(tally) == {("v < 20000", "mann"): 1704, ("v < 20000", "open"): 275,
                      ("v > 20000", "mann"): 14481, ("v > 20000", "open"): 1836}, "ledger tallies")
print(f"  every Mann certificate re-checked; open: {sum(1 for r in rows if not r['argument'])}")

print("[5] SHA-256")
for l in open(os.path.join(HERE, "SHA256SUMS")):
    h, f = l.split()
    ok = hashlib.sha256(open(os.path.join(HERE, f), "rb").read()).hexdigest() == h
    check(ok, f"digest of {f}")
    print(f"  {f}: {'ok' if ok else 'MISMATCH'}")

print(f"total {time.time() - T0:.1f} s, " + ("ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} CHECKS FAILED"))
sys.exit(1 if FAIL else 0)
