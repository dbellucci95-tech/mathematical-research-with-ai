# Checking the one-relator theorem

Theorem 1 concerns any two words on a finite alphabet. For the monoid they present, the integral monoid algebra admits a free bimodule resolution with finitely many generators in every degree. Its length may be infinite.

## Read the statement first

After the build, start with the examples in `VIClient.lean`. The following client tests the resolution statement directly.

```lean
import MonoidVIDirect

universe u

example {A : Type u} (h : Mono.Listed A) (x y : List A) :
    FPH.Resolution (Integral.E x y) (Integral.R x y) :=
  Integral.resolution h x y

#print axioms Integral.one_relator
#print axioms Integral.resolution
```

In `Proofs/MonoidPaper/Spec.lean`, `Mono.Listed` asks for a list containing every letter. The words may be empty or equal and may omit letters. In `Analysis/MonoEnvelope.lean`, `Integral.R` is the algebra of the quotient by contextual replacements. The second coordinate of a pair acts on the right, with multiplication reversed. The isomorphism `Integral.tensorIso` in `Analysis/MonoTensor.lean` identifies `Integral.E` with the enveloping algebra. The paper uses the letter $E$ for a different ring, the ring of short returns.

## Where to look

The files below are in `Extension/` unless a directory is specified.

| Check | Declaration | Source |
|---|---|---|
| Theorem 1 in word and module form | `Integral.one_relator` | `MonoidVIComplete.lean` |
| One compatible free resolution | `Integral.resolution`, `FPH.all_iff_resolution` | `MonoidVIDirect.lean`, `Analysis/MonoResolution.lean` |
| Strict decrease under compression | `Mono.compress` | `Proofs/MonoidPaper/Compression.lean` |
| Identification of the conormal module | `Integral.deriv_exact`, `Integral.deriv_zero` | `Analysis/MonoConormal.lean` |
| Side and middle comparison maps | `Integral.Chart.sides`, `Integral.Chart.middle` | `MonoVIFrameSides.lean`, `MonoVIFrameMiddle.lean` |
| Compression in both directions for one relation, a shortest seal and distinct compressed words | `Integral.Chart.finite`, `Integral.Chart.compatible` | `MonoVIFrameTransfer.lean` |
| Incompressible case | `Mono.Signed.incompressible_resolution` | `MonoVIBaseIncompressible.lean` |
| Ordered action for a primitive root | `Mono.Power.Lift.all_states`, `Mono.Power.Lift.states_full` | `MonoidVIComplete.lean`, `Refine.lean` |
| Periodic resolution for powers | `Integral.special_kernel`, `Mono.Power.kernel_resolution` | `MonoidVIComplete.lean`, `MonoVIBaseCyclic.lean` |

## Three useful tests

1. Compress `a = aba` along `a`. The new relation identifies the return letter `ba` with the identity. Sending that letter to zero would fail. Check the separate treatment of an empty compressed side.
2. In `aa = 1`, apply the ordered-action argument to the primitive root `a`. The exponent two enters the periodic resolution. Check that the construction separates prefixes at every starting point.
3. For the seal `aa`, the class of the short return `a` is nonzero and squares to zero. See `Integral.Short.Double.nonzero` and `Integral.Short.Double.square` in `MonoVIFrameDouble.lean`. Run `python3 -B examples/check_compression.py` from the package root to repeat the finite-field tests. For `aaaaa = aabaa`, the comparison kernel in degree nine has dimension five over both $\mathbb F_2$ and $\mathbb F_3$. Tensoring without the balancing relation predicts six.

The calculation in the third test diagnoses the need for balancing. The Lean proof of Theorem 1 uses a shortest seal and needs no computational input from that example. The full finite-family comparison for arbitrary seals, its converse in that generality and the topological construction in Corollary 9 remain outside the scope of the completed proofs.
