# Exact microscopic observability by local clock control in reversible Ising rings

Lean 4 proof companion · Version 1.5 · [Reading guide](GUIDE.md) · [License note](LICENSE-NOTE.txt)

Start with [VIClient.lean](VIClient.lean) for the observation algebra and the two six-site designs. [FloorClient.lean](FloorClient.lean) checks the quantitative results for the revised 79-word experiment. These clients import the public theorem roots, exercise the interfaces and print the hypotheses and axiom lists.

## Scope

- [IsingAdjoin.lean](Analysis/IsingAdjoin.lean) proves `Kinetic.Layer.algebra_identity` for every ring size at least six under the rate, coupling, contrast and time assumptions.
- [VIRanks.lean](Extension/VIRanks.lean) gives `Kinetic.Uniform.Grid.Fast.endpoint_ranks` and `attained`. Both exponential parameter pairs, (3/2, 400) and (1, 1340), yield rank 40 for the 30-word experiment and rank 64 for the 79-word experiment. The design selector and the menu selector have different roles. The observation identifies masses of reflection orbits in the first case and the prepared distribution in the second.
- [VIBoth.lean](Spectral/VIBoth.lean) and [VIExtremes.lean](Spectral/VIExtremes.lean) prove the six-place roundings 0.002040 for the normalized minimum and 0.018129 and 17.794923 for the raw extrema. They prove attainment. [VIFloor.lean](Spectral/VIFloor.lean) establishes the rank guarantee with a maximum absolute row-sum perturbation of 0.000424 per generator, with fixed preparations, deterministic readout and the stated sampling interval.

Five further singular-value roundings use an external rational computation. The statistical fits, design search and empirical summaries have separate numerical evidence. The companion covers selected results. It makes no claim of complete formalization or laboratory validation.

## Witnesses

The 28 selected minors and integer matrices are in [data/minors.json](data/minors.json). Regeneration reproduces the four batches in `Proofs/Evidence` and checks the rounded kernels, vectors and comparisons against the Lean source. For the spectral bounds it regenerates the 553 outcome rows, integer factors and trial directions. Each row has 64 states. The generator searches for witnesses. Lean checks the inequalities and their connection to the real endpoint matrices.

Run `make regenerate` to compare these files without compiling Lean. Run `make finite` for the separate rational implementations of the mirror, word order, rank and spectral checks. Both commands use temporary directories and Python's standard library. The main proof command also regenerates the witnesses.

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
out="$PWD/../ising-results"
make OUT="$out"
```

The commands compare the pinned toolchain and dependency manifests. `Proofs/` builds first with the bundled libraries. `Analysis/` then uses mathlib. `Extension/` supplies the final theorem interfaces. The checks run the clients, kernel replay over the named bases, theorem inventories, transitive axiom audits and negative tests. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A passing run still depends on the interpretation of the formal definitions.

The output directory contains `types.log`, `std.tsv`, `analysis.tsv` and their closure and replay logs. Read `extension/types.log` for the main client and `extension/closure.log` and `extension/theorems.tsv` for the corresponding dependencies and theorem records. Build products are generated in the source tree. Allow several GB of memory and substantial compilation time. On a constrained machine use `JOBS=1 EXT_JOBS=1 make OUT="$out"` and run one project at a time.

## Staged checks

`make extension OUT="$out"` stops after the all-size results and finite rank proofs. After that stage succeeds, `bash spectral.sh "$out"` runs the quantitative supplement. The default `make` runs both stages. The quantitative replay is split into six groups. See `spectral/client.log`, `spectral/closure.log` and `spectral/theorems.tsv` under the output directory. The negative tests include wrong tag locations, altered integer data, word order, omitted parameter assumptions and two false Gram inequalities.

The proof sources passed standard Lean checks in stages. An additional unmodified Lean4Lean check against imports accepted 35 of 46 extension modules and 32 of 49 spectral modules. The other attempts encountered reduction or recursion failures. Fresh dependency replay stopped at `Nat.gcd`. Independent end-to-end checking remains incomplete.

## Provenance

Davide Bellucci initiated and directed the investigation. ChatGPT (OpenAI) developed the mathematical arguments, Lean proofs and accompanying computations. Bellucci has not independently verified the proofs and does not assume scholarly responsibility for their correctness. The paper gives the full contribution statement. Independent expert review remains outstanding.
