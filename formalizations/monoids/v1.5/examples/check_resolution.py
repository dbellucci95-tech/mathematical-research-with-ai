"""Integral checks for the two-periodic resolution of aba = aca."""

from functools import lru_cache
from itertools import product


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def add(v, w, a=1):
    for k, b in w.items():
        c = v.get(k, 0) + a*b
        if c:
            v[k] = c
        else:
            v.pop(k, None)
    return v


def linear(terms):
    v = {}
    for key, coefficient in terms:
        add(v, {key: coefficient})
    return v


def scaled(v, a):
    return add({}, v, a)


class Lattice:
    """Sparse integral echelon basis by unimodular Euclidean row operations."""
    def __init__(self, rows=()):
        self.pivots = {}
        for v in rows:
            self.insert(v)

    def __len__(self):
        return len(self.pivots)

    def insert(self, v):
        v = v.copy()
        while v:
            p = min(v)
            if p not in self.pivots:
                self.pivots[p] = v if v[p] > 0 else scaled(v, -1)
                return
            w = self.pivots[p]
            add(v, w, -(v[p] // w[p]))
            if p in v:                           # Euclidean remainder
                self.pivots[p], v = v, w.copy()

    def saturated(self):
        # Sufficient criterion: the indicated triangular minor is a unit.
        return all(v[p] == 1 for p, v in self.pivots.items())


@lru_cache(None)
def words(A, n):
    return tuple(map(''.join, product(A, repeat=n))) if n >= 0 else ()


def splits(n, k):
    if n < 0:
        return
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in splits(n-i, k-1):
                yield (i,)+rest


def contexts(A, n, k):
    for lengths in splits(n, k):
        yield from product(*(words(A, i) for i in lengths))


def apply(matrix, v):
    result = {}
    for key, a in v.items():
        add(result, matrix[key], a)
    return result


def exact(lower, upper, at):
    """Integral exactness via a primitive image, zero composite and rank."""
    for k, col in upper.items():
        check(not apply(lower, col), 'nonzero composite', at, k)
    image = Lattice(upper.values())
    rank = len(Lattice(lower.values()))
    check(image.saturated(), 'no unit minor found', at)
    check(rank+len(image) == len(lower), 'rank defect', at)
    return len(image)


def check_resolution(bound):
    """Finite congruence classes via all contextual replacements, no oracle."""
    A, u, v = "abc", "aba", "aca"
    k = len(u)
    check(k == len(v) and k > 0)
    parent = {}
    def nf(x):
        while x in parent:
            x = parent[x]
        return x
    for n in range(k, bound+1):
        for a, b in contexts(A, n-k, 2):
            x, y = nf(a+u+b), nf(a+v+b)
            if x != y:
                parent[max(x, y)] = min(x, y)
    def normal(i):
        return (w for w in words(A, i) if nf(w) == w)
    def pairs(d):
        for i in range(d+1):
            yield from product(normal(i), normal(d-i))
    def derivative(w, x='', y=''):
        return linear(((nf(x+w[:i]), c, nf(w[i+1:]+y)), 1)
                      for i, c in enumerate(w))
    def dq(x, y):
        return add(derivative(u, x, y), derivative(v, x, y), -1)
    def alt(j, n):
        sign = (-1)**j
        def col(x, y):
            return linear([((nf(x+'ab'), y), 1), ((nf(x+'ac'), y), -1),
                           ((x, nf('ba'+y)), sign), ((x, nf('ca'+y)), -sign)])
        return {(x, y): col(x, y) for x, y in pairs(n-k-2*(j-2))}
    print(f'COMPLEX {A} {u}={v} through {bound}')
    print('  n   rank R   rank d1  rank d2   rank K   ranks d3,d4,... (nonempty domains)')
    for n in range(bound+1):
        mu = {(x, y): {nf(x+y): 1} for x, y in pairs(n)}
        d1 = {(x, c, y): linear([((nf(x+c), y), 1), ((x, nf(c+y)), -1)])
              for x, y in pairs(n-1) for c in A}
        d2 = {(x, y): dq(x, y) for x, y in pairs(n-k)}
        dimension = sum(1 for _ in normal(n))
        check(len(Lattice(mu.values())) == dimension)
        for w in words(A, n):
            dw = derivative(w)
            check(apply(d1, dw) == linear([((nf(w), ''), 1), (('', nf(w)), -1)]))
            for i in range(n+1):
                check(dw == add(derivative(w[:i], y=w[i:]),
                                derivative(w[i:], x=w[:i])))
        d1rank = exact(mu, d1, 'mu')
        d2rank = exact(d1, d2, 'd1')
        kernel = len(d2)-d2rank
        higher = []
        j, prev = 3, d2
        while prev:
            nxt = alt(j, n)
            rank = exact(prev, nxt, f'd{j-1}')
            if nxt:
                higher.append(rank)
            j, prev = j+1, nxt
        print(f'{n:3} {dimension:8} {d1rank:9} {d2rank:8} {kernel:8}   {higher}')


if __name__ == "__main__":
    check_resolution(8)
