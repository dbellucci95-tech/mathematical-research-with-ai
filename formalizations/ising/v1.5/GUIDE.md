# Checking the Ising observability theorem

Theorem 1 concerns the distribution used to prepare a ring. It describes what equality of the observed laws across a family of experiments implies about that distribution. Individual hidden trajectories need not be recoverable.

## Read the statements first

Start with `VIClient.lean` for the general result and both six-spin designs, and `FloorClient.lean` for the quantitative bounds. This small client tests the rank conclusion.

```lean
import IsingVI

open Kinetic.Uniform.Grid Kinetic.Uniform.Grid.Fast

example (z : Bool) (b k : ℝ) (nk : k ≠ 0) (p : params z b k) :
    endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 :=
  endpoint_ranks z b k nk p

#print axioms Kinetic.Layer.algebra_identity
#print axioms Kinetic.Uniform.Grid.Fast.endpoint_ranks
```

In `Analysis/Model.lean`, `Kinetic.Rates` imposes positivity and detailed balance at each attainable neighbour sum. The all-size theorem covers rings of size at least six, a nonzero coupling of either sign, positive sampling intervals and a positive tagged multiplier different from one.

| Check | Declaration | Source in Analysis/ |
|---|---|---|
| Algebra of magnetization and two sampled kernels | `Kinetic.Layer.algebra_identity` | `IsingAdjoin.lean` |
| Commutation with reflection and identification of orbit masses | `Kinetic.reflection_commutant`, `Kinetic.identification` | `Universality.lean` |
| One insertion and finite history lengths | `Kinetic.Layer.insertion`, `Kinetic.Layer.bounded_identification` | `LayerFinal.lean` |
| Effect of a second tagged site | `Kinetic.pulse_descent` | `Pulse.lean` |

## Three useful tests

1. **Distinguish the two selectors.** In `Analysis/SampleMenu.lean`, `params` chooses the design. In the order `(exp(2b), exp(4κ))`, false selects (3/2, 400) and true selects (1, 1340). The final argument of `endpointRank` chooses the menu. False selects 30 words with one column per reflection orbit. True selects 79 words with all 64 configurations. In `Extension/VIRanks.lean`, `attained` gives actual admissible parameters for each design. The two computations used in `endpoint_ranks` are `VI.checkedO` and `VI.checkedR` in `VIFinalO.lean` and `VIFinalR.lean`.
2. **Check the physical order.** The interval is 3/20. All frequencies are one except that B raises site 0 to 12 and C raises site 1 to 12. Words have length one through four, with C allowed at most once in the larger menu and forbidden in the smaller. Reversing every word can preserve both ranks. For the revised design, `VI.orientation` in `Extension/VIOrder.lean` gives a strictly smaller probability of all minuses after AB than BA, starting from a single positive spin at site 0. In `Extension/VIMirror.lean`, `VI.revised_mirror` compares sites 1 and 5 under C. The signed difference rounds to 0.663358 before rounding the two probabilities.
3. **Keep the initial count.** In `Spectral/VIModel.lean`, `VI.fullA_endpoint` ties the entries to the word and both endpoint counts. For the revised 79-word experiment divide by the square root of 79. In `Spectral/VIBoth.lean` and `Spectral/VIExtremes.lean`, `VI.both_bins` and `VI.maximum_bin` certify the normalized minimum 0.002040 and raw extrema 0.018129 and 17.794923, rounded to six decimals.

## Limits

In `Spectral/VIFloor.lean`, `VI.calibrated_rank` and `VI.calibrated_floor` allow one fixed Markov generator per letter, each within 0.000424 in maximum absolute row sum. Rank remains 64 and the normalized minimum is at least 0.0000043. These bounds assume exact preparations and deterministic count readout.

The other five spectral values use external rational bounds in `scripts/endpoint_enclosures.py`. The fitted allocations, numerical divergences and simulation errors are separate numerical evidence. No hardware experiment is reported.
