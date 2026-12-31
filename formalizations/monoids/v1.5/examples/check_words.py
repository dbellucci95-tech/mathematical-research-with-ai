"""Tests for overlapping occurrences and two homogeneous presentations.
Uses literal overlapping positions and the direct ideal generators in
check_compression.py. No quotient reduction strategy is assumed."""
from check_compression import strings, SparseSpan, insist, conv, minus, quotient
from collections import Counter
from functools import lru_cache
from itertools import chain, product


def words(n):
    return tuple(chain.from_iterable(map(strings, range(n + 1))))


def factor():
    count = Counter()
    for r in words(6)[1:]:
        d = len(r)
        @lru_cache(None)
        def read(w):
            i = w.index(r)
            first = w[:i]
            out = []
            while True:
                j = w.find(r, i + 1)
                if j < 0:
                    return first, tuple(out), w[i + d:]
                out.append(w[i + d:j + d])
                i = j
        for j in range(d):
            suffix = r[d - j:]
            expected = [suffix] if r[j:] == r[:d - j] else []
            insist([t for t in strings(j) if (r + t).endswith(r)] == expected)
            count['short'] += 1
        for j in range(d, 10):
            for t in strings(j):
                insist((r + t).endswith(r) == t.endswith(r))
                count['connector'] += 1
        middles = [t for t in words(7) if (r + t).endswith(r)]
        for a, b in product(words(4), repeat=2):
            l, left, _ = read(a + r)
            _, right, q = read(r + b)
            for t in middles:
                insist(read(a + r + t + b) == (l, left + read(r + t)[1] + right, q), r, a, t, b)
                count['surround'] += 1
                if not t:
                    count['empty'] += 1
                elif len(t) < d:
                    count['overlap'] += 1
        mid = [t for t in middles if len(t) <= 6]
        for a, b in product(words(2), repeat=2):
            conn = read(r + b + a + r)[1]
            for p, q in product(mid, repeat=2):
                insist(read(r + p + b + a + r + q) == ('', read(r + p)[1] + conn + read(r + q)[1], ''), r, p, b, a, q)
                count['product'] += 1
        read.cache_clear()
    for k in sorted(count):
        print(k, count[k])
    insist(count == Counter(short=642, connector=123564, surround=1585650,
        empty=121086, overlap=109554, product=851718))


def ranks(r, rels, limit, code):
    # Work in expanded words. The code monoid is tested by a literal suffix.

    def legal(w):
        return not code or (r + w).endswith(r)
    Wds = [tuple(w for w in strings(i) if legal(w)) for i in range(limit + 1)]
    h = [len(x) for x in Wds]
    j = []
    j2 = []
    for n in range(limit + 1):
        parent = {}
        def root(w):
            while w in parent:
                w = parent[w]
            return w
        for u, v in rels:
            for i in range(n - len(u) + 1):
                for a, b in product(Wds[i], Wds[n - len(u) - i]):
                    x, y = root(a + u + b), root(a + v + b)
                    if x != y:
                        parent[x] = y
        j.append(len(parent))
        sp = SparseSpan(2)
        for u, v in rels:
            for s, t in rels:
                m = n - len(u) - len(s)
                for i in range(m + 1):
                    for k in range(m - i + 1):
                        for l, b, a in product(Wds[i], Wds[k], Wds[m - i - k]):
                            sp.square((l + u + b + s + a, l + v + b + s + a, l + u + b + t + a, l + v + b + t + a))
        j2.append(len(sp.rows))
    return h, j, j2


def example(r, pairs, n, expected):
    d = len(r)
    S, J, J2 = ranks(r, [(r + u, r + v) for u, v in pairs], n, False)
    T, W, W2 = ranks(r, pairs, n - d, True)
    hE = [t if i < d else 0 for i, t in enumerate(T)]
    l = quotient(S[:n - d + 1], T)
    block = conv(l, quotient(W, T))
    kernel = [0]*d + conv(hE, conv(block, block))
    target = [0]*d + conv(conv(l, l), minus(W, W2))
    for k in range(n + 1):
        insist(J[k] - J2[k] == kernel[k] + target[k], r, k)
    values = J[n], J2[n], kernel[n], target[n]
    print(r, n, *values)
    insist(values == expected, values, expected)


if __name__ == "__main__":
    factor()
    example('aa', [('aaa', 'baa'), ('baaa', 'bbaa'), ('baaa', 'abaa')], 16, (26984, 2925, 4563, 19496))
    example('aba', [('baaba', 'ababa'), ('ababa', 'bbaba')], 19, (46752, 320, 2048, 44384))
    print("All word checks and both graded examples passed.")
