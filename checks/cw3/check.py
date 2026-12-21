"""Finite checks for the graphs G_n and the sentence Phi."""

from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Enable assertions.")


def v(x, i=0):
    return ('v', x, i)


def union(a, b):
    return ('union', a, b)


def join(t, i, j):
    return ('join', t, i, j)


def rename(t, i, j):
    return ('rename', t, i, j)


def edge(x, y):
    assert x != y
    return frozenset([x, y])


def evaluate(t, k, keep=None):
    if t[0] == 'v':
        _, x, i = t
        assert 0 <= i < k
        return ({x: i} if keep is None or x in keep else {}), set()
    a, e = evaluate(t[1], k, keep)
    if t[0] == 'union':
        b, f = evaluate(t[2], k, keep)
        assert not a.keys() & b.keys()
        return a | b, e | f
    op, _, i, j = t
    assert 0 <= i < k and 0 <= j < k and i != j
    if op == 'rename':
        return {x: j if c == i else c for x, c in a.items()}, e
    assert op == 'join'
    return a, e | {edge(x, y) for x in a if a[x] == i for y in a if a[y] == j}


def subsets(xs):
    xs = list(xs)
    for i in range(len(xs) + 1):
        for sub in combinations(xs, i):
            yield set(sub)


def induced(a, e, sub):
    return {x:a[x] for x in sub}, {z for z in e if z <= sub}


def host(n):
    t = union(v("r"), v("x1", 1))
    for z in ("a", "b"):
        t = union(t, v(z, 2))
    t = rename(join(join(t, 2, 0), 2, 1), 2, 0)
    for i in range(1, n):
        t = rename(join(join(union(t, v(f"y{i}", 2)), 2, 0), 2, 1), 2, 0)
        t = rename(rename(join(union(t, v(f"x{i + 1}", 2)), 2, 1), 1, 0), 2, 1)
    return join(union(union(t, v("d", 2)), v("e", 2)), 2, 1)


def expected_host(n):
    seed = {"r", "x1", "a", "b"}
    e = {edge(x, y) for x in ("r", "x1") for y in ("a", "b")}
    for i in range(1, n):
        e.add(edge(f"x{i}", f"x{i + 1}"))
        for z in (seed | {f"x{h}" for h in range(1, i + 1)} | {f"y{h}" for h in range(1, i)}):
            e.add(edge(z, f"y{i}"))
    return e | {edge(f"x{n}", z) for z in ("d", "e")}


def graph(xs, e):
    adj = {x: set() for x in xs}
    for x, y in e:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def witnesses(adj):
    # Ordered (s,a,r,b) around the square. Only the independent neighbours
    # are treated as an unordered set.
    for s, a in permutations(adj, 2):
        if a not in adj[s]:
            continue
        for r in adj[a] - adj[s] - {s}:
            for b in (adj[r] & adj[s]) - adj[a] - {a}:
                for z in adj[s] - adj[r] - {s, a, r, b}:
                    for t in adj.keys() - {s, a} - adj[s] - adj[a]:
                        for tri in combinations(adj[t], 3):
                            if all(y not in adj[x] for x, y in combinations(tri, 2)):
                                yield s, a, r, b, z, t, frozenset(tri)


def conditions(adj, p):
    """Evaluate A and B separately for one witness tuple for P."""
    s, a, r, b, z, t, tri = p
    Y = adj[s] & adj[a]
    X = adj.keys() - Y
    cross = {y: set() for y in Y}
    inc, out = set(), set()
    guard = not (adj[t] & Y)
    for u in X:
        for v in adj[u] & X:
            if len((adj[u] ^ adj[v]) & Y) > 1:
                guard = False
            for y in (adj[u] - adj[v]) & Y:
                cross[y].add(v)
                inc.add(v)
                out.add(u)
    guard = guard and all(len(heads) <= 1 for heads in cross.values())
    consequent = (s in out and (inc - {t}) <= out)
    return guard, consequent


def test_sentence(n, a, e, mandatory):
    ps = set(witnesses(graph(a, e)))
    assert ps == {('x1', u, 'r', w, 'x2', f'x{n}', frozenset({'d', 'e', f'x{n - 1}'}))
                for u, w in [('a', 'b'), ('b', 'a')]}, (n, ps)
    for p in ps:
        assert set(p[:-1]) | p[-1] == mandatory
    for x in a:
        b, f = induced(a, e, set(a) - {x})
        adj = graph(b, f)
        for z in witnesses(adj):
            assert conditions(adj, z) == (True, False)
    tested = 0
    for extra in subsets(a.keys() - mandatory) if n <= 9 else [a.keys() - mandatory]:
        tested += 1
        b, f = induced(a, e, mandatory | extra)
        adj = graph(b, f)
        for z in ps:
            assert conditions(adj, z) == (True, len(b) == len(a)), (n, extra, z)
    if n <= 5:
        checked = valid = 0
        for hood in subsets(a):
            adj = graph(set(a) | {'new'}, e | {edge(x, 'new') for x in hood})
            for z in ps:
                guard, consequent = conditions(adj, z)
                assert (not guard) or consequent, (n, hood, z)
                checked += 1
                valid += guard
        print(f'n={n}: {checked} anchored one-vertex extension tests, {valid} satisfying the guard')

    return tested


def twin(a, e, n):
    bags = {x: {x} for x in a}

    def merge(x, y, expected):
        bags[x] |= bags.pop(y)
        red = set()
        for u, w in combinations(bags, 2):
            colors = {edge(i, j) in e for i in bags[u] for j in bags[w]}
            if len(colors) > 1:
                red.add(edge(u, w))
        assert red == expected, (n, x, y, red, expected)
    merge('d', 'e', set())
    merge('a', 'b', set())
    merge('r', 'x1', {edge('r', 'x2')})
    merge('r', 'a', {edge('r', 'x2')})
    for i in range(1, n):
        merge('r', f'y{i}', {edge('r', f'x{i + 1}')})
        merge('r', f'x{i + 1}', {edge('r', f'x{i + 2}' if i < n - 1 else 'd')})
    merge('r', 'd', set())
    assert len(bags) == 1


def main():
    restrictions = deletions = 0
    for n in range(3, 14):
        term = host(n)
        a, e = evaluate(term, 3)
        assert len(a) == 2*n + 4 and e == expected_host(n)
        twin(a, e, n)
        mandatory = {"x1", "r", "a", "b", "x2", f"x{n}", "d", "e", f"x{n - 1}"}
        count = test_sentence(n, a, e, mandatory)
        if n <= 9:
            restrictions += count
        for x in a:
            sub = set(a) - {x}
            assert evaluate(term, 3, sub) == induced(a, e, sub)
            deletions += 1
    print(f"n=3..13: 11 hosts and contraction sequences, {deletions} single deletions")
    print(f"n=3..9: {restrictions} restrictions retaining the witnesses, including the hosts")


if __name__ == "__main__":
    main()
