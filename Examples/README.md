# Reusable libraries and examples

[Contents](../README.md) · [From the paper to Lean](../Wormholes/README.md) · [Checking the proof](../verification/README.md)

Each library can be imported without importing `Wormholes`.
The repository includes no license granting [permission to reuse the code](../references/README.md#permission-to-reuse-the-code).

The first column links to its mathematical introduction. The example
in each row uses the indicated library as its only import. The last
column includes applications beyond the proof of Theorem 1.1.
For the examples of QFTs in §6, see [the paper](https://arxiv.org/pdf/2607.01322v1#page=44).

| Mathematical subject | Import | Example | Use in the formalization |
| --- | --- | --- | --- |
| [Hilbert spaces from positive kernels](../HilbertKernel/README.md) | [`HilbertKernel`](../HilbertKernel.lean) | [Gram data](HilbertKernel.lean) | [Action of a unitary isomorphism](../Wormholes/UnitaryIsoAction.lean#L42-L75) |
| [Hilbert sums and normal maps](../HilbertSum/README.md) | [`HilbertSum`](../HilbertSum.lean) | [Orthogonal subfamilies](HilbertSum.lean) | [Sums in the baby universe category](../Wormholes/BUSums.lean) |
| [Parity and unitary involutions](../SuperHilbert/README.md) | [`SuperHilbert`](../SuperHilbert.lean) | [Approximation by even vectors](SuperHilbert.lean) | [Grading of the extended Hilbert spaces](../Wormholes/BUExtendedGrade.lean) |
| [Unitary comparisons of chosen duals](../UnitaryDuality/README.md) | [`UnitaryDuality`](../UnitaryDuality.lean) | [Comparing explicit pairings](UnitaryDuality.lean) | [Conjugation and duality](../Wormholes/BUMateConjugation.lean) |
| [Bosonization](../Bosonization/README.md) | [`Bosonization`](../Bosonization.lean) | [Exchange of two odd objects](Bosonization.lean) | [Symmetry on the completion](../Wormholes/BUCompletedBosonization.lean) |
| [W*-categories, projections and operator families](../WStar/README.md) | [`WStar`](../WStar.lean) | [A predual for intertwiners](WStar.lean) | [Preduals in the baby universe category](../Wormholes/BUPredual.lean) |
| [Euclidean semigroups](../EuclideanSemigroup/README.md) | [`EuclideanSemigroup`](../EuclideanSemigroup.lean) | [Dense range at every positive time](EuclideanSemigroup.lean) | [Strong convergence for cylinders](../Wormholes/Cylinders.lean#L73-L91) |
| [Spectral obstructions from moments](../SpectralMoments/README.md) | [`SpectralMoments`](../SpectralMoments.lean) | [Paired moment bounds](SpectralMoments.lean) | [Invariant states in Theorem 1.1(c)](../Wormholes/InvariantStates.lean#L78-L101) |

## Using a library

After [cloning the repository](../verification/README.md#obtaining-the-project),
you can check one example without building the full formalization.
For Euclidean semigroups, run these commands from the repository root.

```sh
lake exe cache get
lake --wfail build Examples.EuclideanSemigroup
```

The [example](EuclideanSemigroup.lean) starts with `import EuclideanSemigroup`.
This imports the entire library. For just the criterion for strong
convergence at zero and its dependencies use `import EuclideanSemigroup.Continuity`.
The [import file](../EuclideanSemigroup.lean) lists the other modules.

Two libraries use others here. [HilbertKernel](../HilbertKernel/README.md)
uses [HilbertSum](../HilbertSum/README.md) to conjugate Hilbert coordinates.
[WStar](../WStar/README.md) uses HilbertSum for diagonal operators
and [SuperHilbert](../SuperHilbert/README.md) for unitary representations.
For the external dependencies see [versions](../references/README.md#dependencies)
and the [note on Tau Ceti](../docs/TauCeti.md).
