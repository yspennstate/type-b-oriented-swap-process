"""Checks for "Joint last-swap times in the type B oriented swap process".

Run: python check.py            (all checks, n <= 5, standard library only)
     python check.py figure     (writes figure_data.dat for Figure 1)

Thresholds are fixed here, before any run: combinatorial checks must have zero
failures; linear-algebra residuals must be below 1e-12; each negative control
must fail.
"""
import itertools
import math
import random
import sys


def signed_words(n):
    for p in itertools.permutations(range(1, n + 1)):
        for sg in itertools.product((1, -1), repeat=n):
            yield tuple(s * a for s, a in zip(sg, p))


def ordinary_words(n):
    return itertools.permutations(tuple(range(-n, 0)))


def length(w, signed):
    n = len(w)
    inv = sum(1 for a in range(n) for b in range(a + 1, n) if w[a] > w[b])
    return inv + (sum(-x for x in w if x < 0) if signed else 0)


def get(w, p):
    return w[p - 1] if p > 0 else -w[-p - 1]


def reflect(w, p, q):
    """exchange the letters at line positions p < q (and at -q, -p)"""
    v = list(w)
    a, b = get(w, p), get(w, q)
    for pos, val in ((p, b), (q, a)):
        if pos > 0:
            v[pos - 1] = val
        else:
            v[-pos - 1] = -val
    if p == -q:
        v = list(w)
        v[q - 1] = -w[q - 1]
    return tuple(v)


def cover(w, tau, signed):
    v = reflect(w, *tau)
    return v if length(v, signed) == length(w, signed) + 1 else None


def L_list(k, n, signed):
    out = []
    if signed:
        out += [(-j, k) for j in range(n, 0, -1) if j != k]
        out += [(-k, k)]
    out += [(j, k) for j in range(1, k)]
    return out


def R_list(k, n):
    return [(k, q) for q in range(n, k, -1)]


def add(d, x, c):
    d[x] = d.get(x, 0) + c


def apply_F(d, tau, signed):
    out = dict(d)
    for x, c in d.items():
        v = cover(x, tau, signed)
        if v is not None:
            add(out, v, c)
    return out


def apply_product(d, taus, signed):
    for tau in taus:
        d = apply_F(d, tau, signed)
    return d


def apply_A(d, k, n, signed, lam, corrected=True):
    if signed and corrected:
        out = dict(d)
        for x, c in d.items():
            v = cover(x, (-k, k), signed)
            if v is not None:
                add(out, v, lam * c)
        d = out
    return apply_product(d, L_list(k, n, signed), signed)


def apply_R(d, k, n, signed):
    return apply_product(d, R_list(k, n), signed)


def J(w, k, signed, mu, corrected=True):
    n = len(w)
    lam = 1.0 / mu - 1.0
    a = apply_A({w: 1.0}, k, n, signed, lam, corrected)
    for x, c in apply_R({w: 1.0}, k, n, signed).items():
        add(a, x, -c)
    return {x: c for x, c in a.items() if abs(c) > 1e-14}


def pivots(w, signed):
    n = len(w)
    out = []
    for k in range(1, n + 1):
        left = [get(w, p) for p in range(-n if signed else 1, k) if p != 0]
        right = [get(w, p) for p in range(k + 1, n + 1)]
        if any(x < w[k - 1] for x in left) and any(x > w[k - 1] for x in right):
            out.append(k)
    return out


def bonds(n, signed):
    return range(0 if signed else 1, n)


def ring(x, i):
    """word after a ring at bond i (unchanged if the bond is idle)"""
    if i == 0:
        return (-x[0],) + x[1:] if x[0] > 0 else x
    if x[i - 1] < x[i]:
        v = list(x)
        v[i - 1], v[i] = v[i], v[i - 1]
        return tuple(v)
    return x


def identity(n, signed):
    return tuple(range(1, n + 1)) if signed else tuple(range(-n, 0))


def evolve(m, n, signed, mu, t):
    """law at time t by uniformization"""
    total = mu + n - 1 if signed else max(n - 1, 1)
    out, term = {}, dict(m)
    weight = math.exp(-total * t)
    j = 0
    mass = 0.0
    while True:
        for x, c in term.items():
            add(out, x, weight * c)
        mass += weight
        j += 1
        if mass > 1 - 1e-15 and j > total * t:
            break
        new = {}
        for x, c in term.items():
            used = 0.0
            for i in bonds(n, signed):
                r = mu if i == 0 else 1.0
                add(new, ring(x, i), c * r / total)
                used += r
            add(new, x, c * (total - used) / total)
        term = new
        weight *= total * t / j
        if j > 4000:
            break
    return out


def pair(m, J_):
    return sum(c * m.get(x, 0.0) for x, c in J_.items())


# ---------------------------------------------------------------- checks

def check_cover_rule(nmax):
    """Section 4: exchanging the pivot (negative letter v) with a smaller letter u
    on its left is a cover iff no letter strictly between u and v lies between."""
    count = fails = 0
    for n in range(1, nmax + 1):
        for w in signed_words(n):
            for k in range(1, n + 1):
                v = w[k - 1]
                if v > 0:
                    continue
                for p in range(-n, k):
                    if p == 0 or p == -k or get(w, p) >= v:
                        continue
                    u = get(w, p)
                    rule = not any(u < get(w, r) < v for r in range(p + 1, k) if r != 0)
                    count += 1
                    fails += (cover(w, (p, k), True) is not None) != rule
    return count, fails


def chain_images(w, taus, signed):
    """multiplicity of the end words of all nonempty chains"""
    d = apply_product({w: 1}, taus, signed)
    add(d, w, -1)
    return {x: c for x, c in d.items() if c}


def check_bijection(nmax, broken=False):
    """Lemma 4.1"""
    count = fails = 0
    for signed in (True, False):
        for n in range(1, nmax + 1):
            words = list(signed_words(n) if signed else ordinary_words(n))
            for k in range(1, n + 1):
                for c in range(-n, 0):
                    start = [w for w in words if w[k - 1] == c]
                    for side in ("L", "R"):
                        got = {}
                        for w in start:
                            taus = L_list(k, n, signed) if side == "L" else R_list(k, n)
                            if broken:
                                taus = taus[::-1]
                            for x, m in chain_images(w, taus, signed).items():
                                add(got, x, m)
                        want = {}
                        for x in words:
                            if side == "L":
                                left = [get(x, p) for p in range(-n if signed else 1, k) if p != 0]
                                ok = x[k - 1] < c and c in left
                            else:
                                ok = x[k - 1] > c and c in [x[p - 1] for p in range(k + 1, n + 1)]
                            if ok:
                                want[x] = 1
                        count += 1
                        fails += got != want
    return count, fails


def check_balance(nmax, mu=1.7, t=0.8, wrong_mu=None, corrected=True):
    """Proposition 3.6 for the law at time t"""
    worst = 0.0
    count = 0
    for signed in (True, False):
        for n in range(2, nmax + 1):
            m = evolve({identity(n, signed): 1.0}, n, signed, mu, t)
            words = signed_words(n) if signed else ordinary_words(n)
            for w in words:
                for k in pivots(w, signed):
                    worst = max(worst, abs(pair(m, J(w, k, signed, wrong_mu or mu, corrected))))
                    count += 1
    return count, worst


def eta(w):
    n = len(w)
    bits = [0] * (2 * n - 1)
    for k, x in enumerate(w, 1):
        if x < 0:
            bits[min(2 * k - 1, -2 * x) - 1] = 1
    return tuple(bits)


def caps(n):
    return [n - (l + 1) // 2 for l in range(2 * n)]


def capped_step(e, l, n, signed):
    """move of the capped process: l = 0 injection, else a jump from site l"""
    bits = list(e)
    if l == 0:
        if not signed or bits[0]:
            return e
        bits[0] = 1
    else:
        if not (bits[l - 1] and not bits[l]):
            return e
        bits[l - 1], bits[l] = 0, 1
    c = caps(n)
    if sum(bits[l:]) > c[l]:
        return e
    return tuple(bits)


def check_forward(nmax, mu=1.7, t=0.8, capped=True, start_word=None):
    """Proposition 4.2: the two generators agree on functions of eta"""
    worst = 0.0
    for signed in (True, False):
        for n in range(2, nmax + 1):
            start = start_word(n) if (start_word and signed) else identity(n, signed)
            m = evolve({start: 1.0}, n, signed, mu, t)
            left, right = {}, {}
            for x, p in m.items():
                for i in bonds(n, signed):
                    r = mu if i == 0 else 1.0
                    add(left, eta(ring(x, i)), r * p)
                    add(left, eta(x), -r * p)
                e = eta(x)
                for l in range(0 if signed else 1, 2 * n - 1):
                    r = mu if l == 0 else 1.0
                    if capped:
                        f = capped_step(e, l, n, signed)
                    else:
                        f = capped_step(e, l, 10 ** 6, signed) if l == 0 else e
                        if l and e[l - 1] and not e[l]:
                            b = list(e)
                            b[l - 1], b[l] = 0, 1
                            f = tuple(b)
                    add(right, f, r * p)
                    add(right, e, -r * p)
            for key in set(left) | set(right):
                worst = max(worst, abs(left.get(key, 0.0) - right.get(key, 0.0)))
    return worst


def check_joint(n, mu, times):
    """Theorem 1.1 with several deadlines: exact on both sides"""
    def side(kind):
        if kind == "word":
            state = {identity(n, True): 1.0}
        else:
            state = {(0,) * (2 * n - 1): 1.0}
        now = 0.0
        for t, i in sorted((t, i) for i, t in enumerate(times)):
            if kind == "word":
                state = evolve(state, n, True, mu, t - now)
                state = {x: p for x, p in state.items()
                         if sum(eta(x)[2 * i:]) == n - i}
            else:
                state = evolve_capped(state, n, mu, t - now)
                state = {e: p for e, p in state.items() if sum(e[2 * i:]) == n - i}
            now = t
        return sum(state.values())
    return side("word"), side("capped")


def evolve_capped(m, n, mu, t):
    total = mu + 2 * n - 2
    out, term = {}, dict(m)
    weight = math.exp(-total * t)
    mass, j = 0.0, 0
    while True:
        for x, c in term.items():
            add(out, x, weight * c)
        mass += weight
        j += 1
        if (mass > 1 - 1e-15 and j > total * t) or j > 4000:
            break
        new = {}
        for e, c in term.items():
            used = 0.0
            for l in range(2 * n - 1):
                r = mu if l == 0 else 1.0
                add(new, capped_step(e, l, n, True), c * r / total)
                used += r
            add(new, e, c * (total - used) / total)
        term = new
        weight *= total * t / j
    return out


# ---------------------------------------------------------------- figure data

def lpp_times(n, mu, rng):
    size = 2 * n - 1
    G = {}
    for a in range(size):
        for b in range(min(a, 2 * n - 2 - a) + 1):
            prev = 0.0
            if a > b:
                prev = G[(a - 1, b)]
            if b > 0:
                prev = max(prev, G[(a, b - 1)])
            G[(a, b)] = prev + rng.expovariate(mu if a == b else 1.0)
    return [G[(n - 1 + i, n - 1 - i)] for i in range(n)]


def joint_word(n, mu, times):
    """P(T_i <= times[i] for all i) for the swap chain, exact"""
    state = {identity(n, True): 1.0}
    now = 0.0
    for t, i in sorted((t, i) for i, t in enumerate(times)):
        if t > now:
            state = evolve(state, n, True, mu, t - now)
        state = {x: p for x, p in state.items() if sum(eta(x)[2 * i:]) == n - i}
        now = t
    return sum(state.values())


def figure_data(samples=200000, mu=0.7, seed=20261228):
    """P(T_i <= s(1+i/2) for all i): exact for the swap chain, simulated for passage times"""
    rng = random.Random(seed)
    rows = []
    ns = (2, 3, 4)
    sims = {n: sorted(max(v / (1 + i / 2) for i, v in enumerate(lpp_times(n, mu, rng)))
                      for _ in range(samples)) for n in ns}
    for step in range(0, 29):
        s = step * 0.5
        row = [s]
        for n in ns:
            row.append(joint_word(n, mu, [s * (1 + i / 2) for i in range(n)]))
        for n in ns:
            lo, hi = 0, samples
            while lo < hi:
                mid = (lo + hi) // 2
                if sims[n][mid] <= s:
                    lo = mid + 1
                else:
                    hi = mid
            row.append(lo / samples)
        rows.append(row)
    with open("figure_data.dat", "w", newline="\n") as fh:
        fh.write("s exact2 exact3 exact4 sim2 sim3 sim4\n")
        for row in rows:
            fh.write(" ".join("%.6f" % x for x in row) + "\n")
    gap = max(abs(r[j] - r[j + 3]) for r in rows for j in (1, 2, 3))
    print("largest gap between exact and simulated values: %.5f (samples %d, seed %d)"
          % (gap, samples, seed))
    print("verdict:", "PASS" if gap < 0.005 else "FAIL")


def verdict(name, ok, text):
    print("%-4s %s: %s" % ("PASS" if ok else "FAIL", name, text))
    return ok


def main():
    ok = True
    c, f = check_cover_rule(5)
    ok &= verdict("cover rule, n<=5", f == 0, "%d cases, %d failures" % (c, f))
    c, f = check_bijection(5)
    ok &= verdict("Lemma 4.1 bijection, n<=5", f == 0, "%d sets compared, %d failures" % (c, f))
    c, f = check_bijection(4, broken=True)
    ok &= verdict("control: factors reversed", f > 0, "%d failures" % f)
    c, w = check_balance(5)
    ok &= verdict("balance at t=0.8, n<=5", w < 1e-12, "%d identities, largest %.2e" % (c, w))
    c, w = check_balance(4, wrong_mu=1.0)
    ok &= verdict("control: wrong mu in the identity", w > 1e-4, "largest %.2e" % w)
    c, w = check_balance(4, corrected=False)
    ok &= verdict("control: correction dropped", w > 1e-4, "largest %.2e" % w)
    w = check_forward(5)
    ok &= verdict("forward equation, n<=5", w < 1e-12, "largest defect %.2e" % w)
    w = check_forward(4, capped=False)
    ok &= verdict("control: caps dropped", w > 1e-4, "largest defect %.2e" % w)
    w = check_forward(3, start_word=lambda n: (-1,) + tuple(range(2, n + 1)) if n < 2
                      else (2, -1) + tuple(range(3, n + 1)))
    ok &= verdict("control: unbalanced start word", w > 1e-4, "largest defect %.2e" % w)
    worst, ctrl, count = 0.0, 0.0, 0
    rng = random.Random(7)
    for n in (2, 3, 4):
        for _ in range(12):
            times = [rng.uniform(0.3, 7.0) for _ in range(n)]
            a, b = check_joint(n, 1.7, times)
            worst = max(worst, abs(a - b))
            ctrl = max(ctrl, abs(a - check_joint(n, 1.7, times[::-1])[1]))
            count += 1
    ok &= verdict("joint deadlines, n<=4", worst < 1e-12, "%d deadline vectors, largest gap %.2e" % (count, worst))
    ok &= verdict("control: deadlines reversed", ctrl > 1e-4, "largest gap %.2e" % ctrl)
    print("ALL PASS" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    if sys.argv[1:] == ["figure"]:
        figure_data()
    else:
        sys.exit(main())
