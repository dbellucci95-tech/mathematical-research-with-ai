"""Static source plan for the companion. Kernel checks are separate."""
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit('Enable Python assertions for the arithmetic and source checks')
if sys.version_info < (3, 10):
    sys.exit('Python 3.10 or later is required')

ising = Path("Analysis/IsingRelease.lean").is_file()
directories = ["Proofs", "Analysis", "Extension"] + (["Spectral"] if ising else [])
files = {}
levels = {}
for d in directories:
    for source in sorted(Path(d).rglob("*.lean")):
        if ".lake" in source.parts:
            continue
        name = ".".join(source.relative_to(d).with_suffix("").parts)
        assert name not in files, name
        files[name] = source
        levels[name] = directories.index(d)

def imports(path):
    return set(re.findall(r"^import (\S+)", path.read_text(), re.M))

graph = {}
for name, path in files.items():
    deps = imports(path)
    for dep in deps:
        if dep in files:
            assert levels[dep] <= levels[name], (name, dep)
        else:
            assert dep.split(".")[0] in {"Init", "Std", "Lean", "Mathlib"}, (name, dep)
    graph[name] = deps & files.keys()

order = list(TopologicalSorter(graph).static_order())
assert len(order) == len(files)
root = "IsingVI" if ising else "MonoidVIDirect"
assert imports(Path("VIClient.lean")) == {root}
if ising:
    assert imports(Path("FloorClient.lean")) == {"VIExtremes"}
    spectral = sys.argv[1:]
    assert len(spectral) == len(set(spectral)) == 49
    assert set(spectral) == {m for m in files if levels[m] == 3}
    seen = set(files) - set(spectral)
    for m in spectral:
        assert graph[m] <= seen, (m, graph[m] - seen)
        seen.add(m)
    rank = {s.split()[1].removesuffix(".lean") for s in Path("scripts/rank.sources").read_text().splitlines()}
    assert len(rank) == 29
    for m in rank:
        assert levels[m] == 2 and all(levels[x] < 2 or x in rank for x in graph[m]), m

reached = set()
pending = [root] + (["VIExtremes"] if ising else [])
while pending:
    name = pending.pop()
    if name not in reached:
        reached.add(name)
        pending.extend(graph[name] - reached)
assert set(files) == reached, sorted(set(files) - reached)

for d,n in zip(directories, [39,111,46,49] if ising else [28,53,49]):
    actual = sum(1 for m in order if levels[m] == directories.index(d))
    assert actual == n, (d, n, actual)
    print(d, actual, "modules")
assert len(json.loads(Path("Analysis/mathlib-manifest.json").read_text())["packages"]) > 0
print("Source dependency plan checked.")
