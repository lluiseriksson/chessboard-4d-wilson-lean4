#!/usr/bin/env python3
"""Independent finite checks for the site-plane manuscript.

Use free group words for ordered paths, exact finite sums for reflection
forms and integer powers for chessboard products. Only scalar examples use
rational intervals. Nothing here reads Lean output or simulates Haar measure.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path

AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def audit(source):
    nodes = tuple(ast.walk(ast.parse(source)))
    return (sum(isinstance(x, ast.Constant) and type(x.value).__name__
                in {"float", "complex"} for x in nodes),
            sum(isinstance(x, ast.Div) for x in nodes),
            sum(isinstance(x, ast.Call) and
                (getattr(x.func, "id", "") in {"float", "complex"} or
                 getattr(x.func, "attr", "") in {"float", "complex", "from_float"})
                for x in nodes))


def positive_int(x):
    return type(x) is int and x > 0


def log_bounds(x, terms=16):
    """Enclose log x by reducing to [1,2], then using the atanh series."""
    require(positive_int(x) and positive_int(terms), "positive log data")

    def series(p, q):
        t = Q(p-q, p+q)
        partial = 2 * sum((Q(t**(2*j+1), 2*j+1) for j in range(terms)), Q())
        tail = Q(2*t**(2*terms+1), (2*terms+1)*(1-t*t))
        return partial, partial + tail

    k = x.bit_length() - 1
    a, b = series(2, 1)
    c, d = series(x, 2**k)
    return k*a+c, k*b+d


def thresholds(n, delta, full=False):
    """The mesh and enclosures for the two terms in the maximum."""
    require(positive_int(n) and type(delta) in (Q, int) and delta > 0, "domain")
    square, prefactor, denom = (224, 32, 96) if full else (776, 128, 384)
    u = Q(2*n, delta)**2 * square
    mesh = isqrt(u.numerator // u.denominator) + 1
    require((mesh-1)**2 <= u < mesh**2, "mesh floor")
    entropy = tuple(Q(prefactor*2*n**3, delta**2)*v for v in log_bounds(2*mesh+1))
    choices = tuple(Q(denom*n, delta**2)*v for v in log_bounds(96))
    return mesh, entropy, choices


def check_constants(L, full=False):
    require(positive_int(L), "half-side")
    V = (2*L)**4
    m = V if full else 4*L**4
    faces, links = 6*V, 4*V
    radius_sq = Q(m, 32*(faces+1))  # in units of delta squared
    require(8*faces*radius_sq <= Q(m, 4), "partition comparison")
    require(radius_sq >= Q(1, 224 if full else 776), "radius floor")
    require(Q(8*links, m) == (32 if full else 128), "entropy multiplier")
    # Energy minus the comparison action and the entropy allowance.
    rate = (Q(1, 2) - Q(1, 4) - Q(1, 8))*Q(m, V)
    require(rate == Q(1, 8 if full else 32), "orientation")
    require(rate*Q(1, 6) == Q(1, 48 if full else 192), "face")
    require(rate*Q(1, 12) == Q(1, 96 if full else 384), "block")
    require(Q(2, 3)**2*Q(48, 3) == Q(8, 3)**2, "good cube")
    require(4*Q(8, 3) == Q(32, 3), "slope")
    return radius_sq


def integer_part(interval):
    a, b = interval
    r = a.numerator // a.denominator
    require(r < a <= b < r+1, "unresolved floor")
    return r


def examples():
    for full in (False, True):
        m, a, b = thresholds(3, Q(1, 12), full)
        require(b[1] < a[0], "entropy dominates choices")
        yield m, integer_part(a), integer_part(b)


def product_form():
    """Signed plus observables, nonuniform fixed coordinate, inversion mod 3."""
    weights = (1, 2, 1)
    vectors = ((2, -3, 5, 1, 0, -4, 3, 2, -2), tuple(range(-4, 5)), (0,)*9)
    gram = []
    for f, g in product(vectors, repeat=2):
        direct = sum(weights[c]*f[3*c+a]*g[3*c+(-b)%3]
                     for c, a, b in product(range(3), repeat=3))
        glued = sum(weights[c]*sum(f[3*c:3*c+3])*sum(g[3*c:3*c+3]) for c in range(3))
        require(direct == glued, "glued form")
        gram.append(Q(direct, 9*sum(weights)))
    for i, j in product(range(3), repeat=2):
        require(gram[3*i+i] >= 0 and gram[3*i+j] == gram[3*j+i], "symmetry")
        require(gram[3*i+j]**2 <= gram[3*i+i]*gram[3*j+j], "reflection CS")
    return tuple(gram)


def cell(t, m, N):
    return (2*m-1-t) % N


def mirror(seq, m, plus, flip):
    N = len(seq)
    return tuple(v if (m <= t < m+N//2) == plus else flip(seq[cell(t, m, N)])
                 for t, v in enumerate(seq))


def disseminate(N, t, v, flip):
    return tuple(v if (s-t)%2 == 0 else flip(v) for s in range(N))


def cycles(L):
    """Nonnegative trace functional. Transposition swaps two matrix labels."""
    require(positive_int(L), "half-side")
    N = 2*L
    mats = ((1, 2, 0, 1), (1, 0, 2, 1), (0, 0, 0, 0), (1, 0, 0, 2))
    flip = (1, 0, 2, 3).__getitem__

    @lru_cache(maxsize=None)
    def phi(seq):
        a, b, c, d = 1, 0, 0, 1
        for v in seq:
            p, q, r, s = mats[v]
            a, b, c, d = a*p+b*r, a*q+b*s, c*p+d*r, c*q+d*s
        return a+d

    strict = zeros = 0
    # A normalized label determines its whole dissemination.
    def labels(pattern):
        return Counter(flip(v) if s%2 else v for s, v in enumerate(pattern))

    for seq in product(range(len(mats)), repeat=N):
        for m in range(L):
            p, q = (mirror(seq, m, side, flip) for side in (True, False))
            require(phi(seq)**2 <= phi(p)*phi(q), "cycle CS")
            require(labels(p) + labels(q) == labels(seq*2), "weight identity")
        target = prod(phi(disseminate(N, t, v, flip)) for t, v in enumerate(seq))
        require(phi(seq)**N <= target, "cycle product")
        strict += phi(seq)**N < target
        zeros += target == 0
        run = seq
        for m in range(1, L):
            run = mirror(run, m, False, flip)
        require(mirror(run, 0, True, flip) == disseminate(N, 0, seq[0], flip), "run")
    require(strict and zeros, "nontrivial patterns")
    return len(mats)**N, strict, zeros


def boundary_cells(L):
    """Exhaust bottom/top occupancy, including double marks at a fixed site."""
    require(positive_int(L), "half-side")
    N = 2*L

    def swap(v):
        return v[::-1]

    def realize(seq, subset):
        return {(t+j)%N for t in subset for j in (0, 1) if seq[t][j]}

    for seq in product(tuple(product((0, 1), repeat=2)), repeat=N):
        for m in range(L):
            for side in (True, False):
                half = {t for t in range(N) if (m <= t < m+L) == side}
                sites = realize(seq, half)
                refl = {(2*m-x)%N for x in sites}
                require(realize(mirror(seq, m, side, swap), range(N)) == sites | refl,
                        "shared endpoint")
                require((sites if side else refl) <= set(range(m, m+L+1)), "closed half")
    for t in range(N):
        marks = realize(disseminate(N, t, (1, 0), swap), range(N))
        require(marks == set(range(t%2, N, 2)), "endpoint parity")
    return 4**N


def sites(N):
    return product(range(N), repeat=4)


def replace(x, k, v):
    return x[:k] + (v,) + x[k+1:]


def shift(x, k, N):
    return replace(x, k, (x[k]+1)%N)


def inverse(word):
    return tuple(-a for a in reversed(word))


def join(*words):
    out = []
    for word in words:
        for a in word:
            if out and out[-1] == -a:
                out.pop()
            else:
                out.append(a)
    return tuple(out)


def face(U, x, plane, N):
    i, j = plane
    return join(U[x, i], U[shift(x, i, N), j],
                inverse(U[shift(x, j, N), i]), inverse(U[x, j]))


def field(N):
    return {e: (i,) for i, e in enumerate(product(sites(N), AXES), 1)}


def geometry(L):
    """Check all reflections, ordered plaquettes, support and integer half-shares."""
    require(positive_int(L), "half-side")
    N = 2*L
    U = field(N)
    count = fixed = 0
    for k, m in product(AXES, range(L)):
        def refl(x, normal):
            return replace(x, k, (2*m-x[k]-normal)%N)

        def share(x, normal):
            if normal:
                return 2*int(m <= x[k] < m+L)
            return 2*int(m < x[k] < m+L) + int(x[k] in (m, m+L))

        theta = {}
        closed = set()
        for x, i in U:
            y = refl(x, i == k)
            require(refl(y, i == k) == x, "edge involution")
            require(share(x, i == k) + share(y, i == k) == 2, "edge side")
            require((x == y) == (share(x, i == k) == 1), "fixed links")
            theta[x, i] = inverse(U[y, i]) if i == k else U[y, i]
            if share(x, i == k):
                closed.add(U[x, i][0])
        for x, plane in product(sites(N), PLANES):
            y = refl(x, k in plane)
            a = face(theta, x, plane, N)
            b = face(U, y, plane, N)
            if k in plane:
                b = join(inverse(U[y, k]), inverse(b), U[y, k])
            require(a == b, "reflected holonomy")
            w = share(x, k in plane)
            require(w + share(y, k in plane) == 2, "density factor")
            if w:
                require(all(abs(u) in closed for u in face(U, x, plane, N)), "support")
            fixed += w == 1
            count += 1
    require(fixed == 4*L*6*N**3, "two fixed slices")
    return count, fixed


def spread(S, k, t, plane, N):
    layers = range(N) if k in plane else range(t%2, N, 2)
    return {replace(x, k, s) for x in S if x[k] == t for s in layers}


def four_steps(L):
    require(positive_int(L), "half-side")
    N = 2*L
    S = {x for x in sites(N) if sum((k+1)*v for k, v in enumerate(x)) % 5 == 0}
    for plane in PLANES:
        groups = {}
        for x in sites(N):
            key = tuple(x[k]%2 for k in AXES if k not in plane)
            groups.setdefault(key, set()).add(x)
        require(len(groups) == 4 and all(len(g) == 4*L**4 for g in groups.values()), "classes")
        tree = {(): S}
        for k in AXES:
            tree = {prefix+(t,): spread(A, k, t, plane, N)
                    for prefix, A in tree.items() for t in range(N)}
        for x, leaf in tree.items():
            key = tuple(x[k]%2 for k in AXES if k not in plane)
            require(leaf == (groups[key] if x in S else set()), "four spreads")
        require(sum(map(len, tree.values()))*4 == len(S)*N**4, "quarter power")
    return len(S)


def selection_check():
    """Enumerate all witness sets for zero, one and two specified blocks.

    Each block has two varying test radii and 94 fixed subthreshold faces.
    Equality should give a strict inclusion in the union of closed tests.
    """
    offsets = tuple(product((0, 1), repeat=4))
    families = [tuple((replace(x, 0, x[0]+2*y), plane)
                      for x in offsets for plane in PLANES) for y in range(2)]
    strict_gaps = []
    for b in range(3):
        slots = families[:b]
        choices = {frozenset(sel) for sel in product(*slots)}
        require(len(choices) == 96**b and all(len(sel) == b for sel in choices),
                "injective witnesses")
        marked = [face for row in slots for face in row[:2]]
        gaps = 0
        for radii in product((0, 1, 2), repeat=len(marked)):
            values = dict(zip(marked, radii, strict=True))
            closed = {p for p, r in values.items() if r >= 1}
            event = all(any(values.get(p, 0) > 1 for p in row) for row in slots)
            union = any(sel <= closed for sel in choices)
            require(not event or union, "witness implication")
            gaps += union and not event
        strict_gaps.append(gaps)
    require(strict_gaps == [0, 3, 39], "strict vs closed tests")
    return strict_gaps


def blocks_and_cubes(L):
    require(positive_int(L), "half-side")
    N = 2*L
    U = field(N)

    def base(x):
        return tuple(t//2 for t in x)

    counts = Counter(base(x) for x in sites(N) for _ in PLANES)
    require(counts == Counter({y: 96 for y in sites(L)}), "witness partition")
    V = {}
    for y, i in product(sites(L), AXES):
        z = tuple(2*t for t in y)
        V[y, i] = join(U[z, i], U[shift(z, i, N), i])
    # Rooted tree gauge, including the periodic seams at L=1.
    gauge = {}
    for x in sites(N):
        p = tuple(2*t for t in base(x))
        path = ()
        for i in AXES:
            if x[i]%2:
                path = join(path, U[p, i])
                p = shift(p, i, N)
        gauge[x] = path
    G = {(x, i): join(gauge[x], U[x, i], inverse(gauge[shift(x, i, N)])) for x, i in U}
    for y, plane in product(sites(L), PLANES):
        i, j = plane
        z = tuple(2*t for t in y)
        a, b = shift(z, i, N), shift(z, j, N)
        children = (a, shift(a, j, N), z, b)
        require({base(x) for x in children} == {y}, "child bases")
        require(join(*(face(G, x, plane, N) for x in children)) ==
                face(V, y, plane, L), "coarse word")
    slots, affected = Counter(), Counter()
    for y, axes in product(sites(L), combinations(AXES, 3)):
        for k in axes:
            plane = tuple(i for i in axes if i != k)
            slots[y, plane] += 1
            slots[shift(y, k, L), plane] += 1
        affected.update({y} | {shift(y, k, L) for k in axes})
    require(len(slots) == 6*L**4 and set(slots.values()) == {4}, "cube slots")
    require(len(affected) == L**4 and max(affected.values()) <= 16, "cube incidence")
    return max(affected.values())


# Signed words modulo cyclic rotation and adjoint represent real traces.
def trace_key(word):
    w = join(word)
    while len(w) > 1 and w[0] == -w[-1]:
        w = w[1:-1]
    return min((v[t:]+v[:t] for v in (w, inverse(w)) for t in range(len(v))), default=())


def cube_words():
    """Compare the six paths with the actual face and equator loops."""
    paths = ("0137", "0237", "0267", "0467", "0457", "0157")
    faces = ("02640", "15731", "04510", "23762", "01320", "46754")
    equators = ("0467310", "0267510", "0457320", "4623154")

    def walk(s):
        return tuple(8*a+b if a < b else -(8*b+a) for a, b in
                     zip(map(int, s[:-1]), map(int, s[1:])))

    h = tuple(map(walk, paths))
    edges = [h[i]+inverse(h[(i+1)%6]) for i in range(6)]
    diam = [h[i]+inverse(h[i+3]) for i in range(3)]
    alt = join(*(w if i%2 == 0 else inverse(w) for i, w in enumerate(h)))
    for words, loops in ((edges, faces), (diam+[alt], equators)):
        require(Counter(map(trace_key, words)) == Counter(trace_key(walk(s)) for s in loops),
                "cube words")


def check_trace_algebra():
    """Expand the appendix identities as formal real traces of free unitary words."""
    def add(*parts):
        out = Counter()
        for part in parts:
            out.update(part)
        return out

    def neg(a):
        return Counter({w: -v for w, v in a.items()})

    def sub(a, b):
        return add(a, neg(b))

    def adj(a):
        return Counter({inverse(w): v for w, v in a.items()})

    def mul(a, b, *rest):
        out = Counter()
        for u, i in a.items():
            for v, j in b.items():
                out[join(u, v)] += i*j
        return mul(out, *rest) if rest else out

    def inner(a, b):
        out = Counter()
        for w, i in mul(a, adj(b)).items():
            out[trace_key(w)] += i
        return out

    def norm(a):
        return inner(a, a)

    def tri(a, b, c):
        return mul(a, adj(b), c)

    def expressions(h):
        a, b, c, d, e, f = h
        u, t, w, l = sub(a, b), sub(c, b), sub(e, f), sub(e, d)
        v, m = sub(c, d), sub(a, f)
        D = sub(tri(u, b, t), tri(w, e, l))
        E = add(tri(b, u, w), tri(t, l, e))
        S = add(sub(tri(c, d, e), e), sub(tri(b, a, f), b))
        A, B = add(v, m), sub(v, m)
        z = add(u, v, w)
        W = mul(a, adj(b), c, adj(d), e, adj(f))
        cost2 = norm(sub(W, Counter({(): 1})))
        R = sub(cost2, norm(z))
        X, Y, Z = add(a, d), add(b, e), add(c, f)
        q = add(norm(sub(X, Y)), norm(sub(Y, Z)), norm(sub(Z, X)))
        f2 = add(*(norm(sub(h[i], h[i-1])) for i in range(6)))
        h2 = add(cost2, *(norm(sub(h[i], h[i+3])) for i in range(3)))
        require(sub(add(f2, f2), h2) == sub(q, R), "quadratic identity")
        require(inner(tri(u, b, t), tri(w, e, l)) ==
                inner(tri(b, u, w), tri(t, l, e)), "mixed products")
        return inner(D, A), inner(E, S), R, sub(norm(S), norm(B))

    h = tuple(Counter({(i,): 1}) for i in range(1, 7))
    d, e, r, _ = expressions(h)
    delta = add(*(expressions(h[t:]+h[:t])[3] for t in (2, 4)))
    require(add(d, d) == add(r, r, delta) and add(e, e) == neg(delta), "rotated terms")


def main():
    report = audit(Path(__file__).read_text(encoding="utf-8"))
    require(report == (0, 0, 0), "AST")
    print("AST=(%d,%d,%d)" % report)
    product_form()
    selection_check()
    cube_words()
    check_trace_algebra()
    for L in (1, 2, 3):
        for full in (False, True):
            check_constants(L, full)
        print(f"L={L}   faces/fixed={geometry(L)}   cycle/strict/zero={cycles(L)}"
              f"   endpoints={boundary_cells(L)}   seeds={four_steps(L)}"
              f"   max cubes={blocks_and_cubes(L)}")
    for mode, row in zip(("parity", "conditional"), examples(), strict=True):
        print(f"{mode}   mesh, floor(face threshold), floor(choice threshold) = {row}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
