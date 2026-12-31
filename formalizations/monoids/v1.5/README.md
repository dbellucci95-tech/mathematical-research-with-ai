# Compression and two-sided homological finiteness of one-relator monoids

Lean 4 proof companion · Version 1.5 · [Reading guide](GUIDE.md) · [License note](LICENSE-NOTE.txt)

Start with [VIClient.lean](VIClient.lean), which imports `MonoidVIDirect` and exercises the theorem interfaces. The principal result gives type bi-FP∞ over the integral enveloping ring for every pair of words on a finite alphabet. The conclusion includes equal words, empty words and unused letters.

## Scope

- [MonoidVIComplete.lean](Extension/MonoidVIComplete.lean) exports `Integral.one_relator` and `Integral.biFP_infinity`. The former gives the coordinate and ordinary module formulations together. In the client, the application of `Integral.combined` shows the two comparison witnesses and the two bases explicitly.
- [MonoidVIDirect.lean](Extension/MonoidVIDirect.lean) proves `Integral.direct` by the three-case induction. The two derivations share the comparison and ordered-action arguments. `Integral.resolution` gives a compatible free resolution of the regular integral bimodule. The conclusion imposes no finite bound on projective dimension.
- For the special branch, [Cycle.lean](Extension/Cycle.lean), [Split.lean](Extension/Split.lean) and [Refine.lean](Extension/Refine.lean) are the key files for proper prefixes and ordered actions. Inspect the primitive root separately from its positive powers.

The formal comparison covers a single relation with the shortest nonempty seal under the conditions in the declarations. General finite families with arbitrary common seals, the converse at that level of generality and the topological classifying-space corollary are outside the completed proof. Some files develop conditional statements used along the way. The types at the end of `VIClient.lean` distinguish these from the theorem with all four inputs supplied.

## Finite examples

Run `make finite` to reproduce the derivative table and the compression, resolution and word tests using Python's standard library. For the relation `aaaaa = aabaa` at seal `aa` in degree nine, compare the kernel dimension five with the unbalanced dimension six. The example detects the missing balancing relation. The finite computations are separate from the proof for arbitrary words.

## Reproduce the proofs

Use a fresh extraction on Linux, Bash 4 or later, GNU Make, GNU coreutils, awk and Python 3.10 or later with assertions enabled. Use paths without spaces or colons. The recorded toolchain is Lean 4.19.0 (commit `6caaee842e94`), Lake 5.0.0-6caaee8 and mathlib v4.19.0. The dependency revisions are in [Analysis/mathlib-manifest.json](Analysis/mathlib-manifest.json).

From the companion root, `bash inspect.sh` checks the supplied digests and verifies the local source dependency plan without compiling Lean. Compare the downloaded archive digest against the separately published record before relying on its contents.

Use a built mathlib checkout with its dependency libraries. To prepare one on a networked machine with the pinned Lean toolchain installed, run the following from the parent directory of the companion.

```bash
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
lake exe cache get
export MATHLIB_ROOT="$PWD"
cd ..
```

Return to the companion root in the same shell and run

```bash
set -euo pipefail
ulimit -s 262144
out="$PWD/../monoids-results"
make OUT="$out"
```

The commands compare the pinned toolchain and dependency manifests. `Proofs/` builds first with the bundled libraries. `Analysis/` then uses mathlib. `Extension/` supplies the final theorem interfaces. The checks run the clients, kernel replay over the named bases, theorem inventories, transitive axiom audits and negative tests. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A passing run still depends on the interpretation of the formal definitions.

The output directory contains `types.log`, `std.tsv`, `analysis.tsv` and their closure and replay logs. Read `extension/types.log` for the main client and `extension/closure.log` and `extension/theorems.tsv` for the corresponding dependencies and theorem records. Build products are generated in the source tree. Allow several GB of memory and substantial compilation time. On a constrained machine use `JOBS=1 EXT_JOBS=1 make OUT="$out"` and run one project at a time.

## Additional checking

The proof sources passed standard Lean checks in stages. An additional unmodified Lean4Lean check against imported environments accepted the 49 extension modules. Fresh dependency replay stopped at `Nat.gcd`. A separate experimental checker accepted the transitive slice for this development. The public verification command relies on the standard Lean kernel. It includes deliberate type errors interchanging the two comparisons and omitting mathematical premises.

## Provenance

Davide Bellucci initiated and directed the investigation. ChatGPT (OpenAI) developed the mathematical arguments, Lean proofs and accompanying computations. Bellucci has not independently verified the proofs and does not assume scholarly responsibility for their correctness. The paper gives the full contribution statement. Independent expert review remains outstanding.
