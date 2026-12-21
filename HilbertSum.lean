module

public import HilbertSum.Operator
public import HilbertSum.Sigma
public import HilbertSum.Antiunitary
public import HilbertSum.AntiunitaryTransport
public import HilbertSum.Orthogonal
public import HilbertSum.Transport
public import HilbertSum.Nuclear

/-!
# Hilbert sums and normal maps

`HilbertSum.lpMap` assembles a uniformly bounded family of operators,
`HilbertSum.lpSigma` flattens dependent families, and `HilbertSum.lpAntiunitary`
sums conjugate-linear isometric equivalences. `HilbertSum.continuous_sum_through_dual`
tests normality of a diagonal action using the given realization of its domain as a dual.
None of the index types need be countable or nonempty.
-/
