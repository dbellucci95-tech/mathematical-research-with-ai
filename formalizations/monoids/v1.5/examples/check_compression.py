"""Finite tests for compression and the conormal exact sequence.
Homogeneous congruences are computed by connectivity, with no compression
on the original side. Direct ideal and lifted annihilator spans are calculated
over F_2, F_3 independently of the predicted exact sequence. No random tests.
"""
from functools import lru_cache
from itertools import product, combinations
from collections import Counter


def insist(test, *details):
    if not test:
        raise AssertionError(details)


class Components:
    def __init__(self, words):
        self.parent = {w: w for w in words}

    def find(self, w):
        p = self.parent
        while p[w] != w:
            p[w] = p[p[w]]
            w = p[w]
        return w

    def merge(self, u, v):
        self.parent[self.find(u)] = self.find(v)

    def classes(self):
        return {w: self.find(w) for w in self.parent}


def parse(r, w):
    ends = [i + len(r) for i in range(len(w)) if w.startswith(r, i)]
    insist(ends[0] == len(r) and ends[-1] == len(w), r, w)
    return tuple(w[a:b] for a, b in zip(ends, ends[1:]))


@lru_cache(None)
def strings(n):
    return tuple(map(''.join, product('ab', repeat=n)))


def original(rels, bound):
    groups = []
    for n in range(bound + 1):
        g = Components(strings(n))
        for u, v in rels:
            insist(len(u) == len(v))
            for a in range(n - len(u) + 1):
                for l in strings(a):
                    for t in strings(n - len(u) - a):
                        g.merge(l + u + t, l + v + t)
        groups.append(g.classes())
    return groups


def compressed(rels, r, bound):
    code = [(parse(r, u), parse(r, v)) for u, v in rels]
    letters = sorted({x for pair in code for word in pair for x in word})
    weights = Counter(map(len, letters))
    words, dims = [[()]], [1]
    for n in range(1, bound + 1):
        words.append([(x,) + t for x in letters if len(x) <= n for t in words[n - len(x)]])
        g = Components(words[n])
        for u, v in code:
            for a in range(n - sum(map(len, u)) + 1):
                for l in words[a]:
                    for t in words[n - sum(map(len, u)) - a]:
                        g.merge(l + u + t, l + v + t)
        dims.append(len(set(g.classes().values())))
    return [weights[i] for i in range(bound + 1)], dims


def conv(a, b):
    return [sum(a[i]*b[j - i] for i in range(j + 1)) for j in range(len(a))]


def quotient(a, b):
    insist(b[0] == 1)
    q = []
    for j, u in enumerate(a):
        q.append(u - sum(q[i]*b[j - i] for i in range(j)))
    return q


def minus(a, b):
    return [x - y for x, y in zip(a, b)]


class SparseSpan:
    def __init__(self, p):
        self.rows = {}
        self.p = p

    def square(self, ww):
        p = self.p
        row = {}
        for w, c in zip(ww, [1, -1, -1, 1]):
            row[w] = (row.get(w, 0) + c) % p
        row = {w: c for w, c in row.items() if c}
        while row:
            pivot = min(row)
            if pivot not in self.rows:
                inv = pow(row[pivot], -1, p)
                self.rows[pivot] = {w:(c*inv) % p for w, c in row.items()}
                return
            a = row[pivot]
            for w, c in self.rows[pivot].items():
                row[w] = (row.get(w, 0) - a*c) % p
                if row[w] == 0:
                    del row[w]


def products(rels, n):
    # All products l (u-v) m (s-t) q, in the uncompressed free algebra.
    for u, v in rels:
        for s, t in rels:
            extra = n - len(u) - len(s)
            for i in range(extra + 1):
                for j in range(extra - i + 1):
                    for l, m, q in product(strings(i), strings(j), strings(extra - i - j)):
                        yield (l + u + m + s + q, l + v + m + s + q, l + u + m + t + q, l + v + m + t + q)


def outer(groups, r, left):
    # Choose one actual spelling per class. Take differences within each
    # fibre of multiplication by r. This is a basis over Z, not just mod p.
    out = []
    for i in range(len(groups) - len(r)):
        pairs = []
        fibres = {}
        for w in sorted(set(groups[i].values())):
            y = groups[i + len(r)][w + r if left else r + w]
            if y in fibres:
                pairs.append((w, fibres[y]))
            else:
                fibres[y] = w
        out.append(pairs)
    return out


def lifts(left, right, r, m):
    for i in range(m + 1):
        for (u, v), (s, t) in product(left[i], right[m - i]):
            yield (u + r + s, v + r + s, u + r + t, v + r + t)


summary = Counter()
example = None


def check(rels, r, bound, kind):
    global example
    d = len(r)
    groups = original(rels, bound)
    R = [len(set(g.values())) for g in groups]
    R2 = conv(R, R)
    J = [R[n] - R2[n] + (2*R2[n - 1] if n else 0) for n in range(bound + 1)]
    # U,V below have degrees shifted down by d. A_l,A_r inherit the
    # grading of R. A common copy of r is inserted by alpha.
    left = outer(groups, r, True)
    right = outer(groups, r, False)
    Al, Ar = list(map(len, left)), list(map(len, right))
    U, V = minus(R, Al), minus(R, Ar)
    m = bound - d
    z = [1] + [0]*m
    E = [int(i < d and (i == 0 or r[i:] == r[:-i])) for i in range(m + 1)]
    alphabet, B = compressed(rels, r, m)
    # H_(W0/W0^2)/B^2 = alphabet - 1 + 1/B.
    normalized = minus(alphabet, minus(z, quotient(z, B)))
    target = conv(conv(U, V), normalized)
    raw = conv(Al, Ar)
    correction = quotient(raw, E)
    summary[kind] += 1
    summary["bordered"] += int(sum(E) > 1)
    for n in range(bound + 1):
        ref = (rels, r, n)
        a = correction[n - d] if n >= d else 0
        b = target[n - d] if n >= d else 0
        insist(a >= 0 and b >= 0 and J[n] == a + b, ref, J[n], a, b)
        summary["degrees"] += 1
        summary["nonzero corrections"] += int(a > 0)
        if n >= d and a != raw[n - d]:
            summary["incorrect unbalanced predictions"] += 1
            if example is None:
                example = ref, a, raw[n - d]
        for p in (2, 3):
            span = SparseSpan(p)
            for row in products(rels, n):
                span.square(row)
            j2 = len(span.rows)
            insist(2**n - R[n] - j2 == J[n], ref, p, "J/J^2", j2)
            for row in lifts(left, right, r, n - d):
                span.square(row)
            insist(len(span.rows) - j2 == a, ref, p, "image of alpha", a)
            insist(2**n - R[n] - len(span.rows) == b, ref, p, "cokernel", b)
            summary["degree-field pairs"] += 1
            summary["nonzero square over field"] += int(j2 != 0)


def all_tests():
    for length in range(1, 7):
        for u, v in combinations(strings(length), 2):
            for d in range(1, length):
                r = u[:d]
                if all(t.startswith(r) and t.endswith(r) for t in (u, v)):
                    check(((u, v),), r, 10, "single relation through length 6")
    # Two distinct equations with one side shared, all three choices of centre.
    for a in "ab":
        for triple in combinations([a + w + a for w in strings(2)], 3):
            for u in triple:
                check(tuple((u, v) for v in triple if u != v), a, 10, "two relations on a triple")
    for r in ("aa", "ab", "aba", "aaa", "aab", "abab"):
        check(((r + "a" + r, r + "b" + r),), r, 13, "longer probes")
    for r in ("a", "aa", "aba"):
        check(((r + "a" + r, r + "b" + r), (r + "ab" + r, r + "ba" + r)), r, 13, "mixed degrees")
    for key in sorted(summary):
        print(f"{key}: {summary[key]}")
    print("first incorrect unbalanced prediction ((relations,seal,degree),actual,raw):", example)
    print("All equalities passed. Bounded rank tests do not establish exactness over Z.")


if __name__ == "__main__":
    all_tests()
