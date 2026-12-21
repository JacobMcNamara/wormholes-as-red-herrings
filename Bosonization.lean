module

public import Bosonization.Functor
public import Bosonization.Mathlib

/-!
# Bosonization of complex-linear symmetric monoidal categories

Use `Bosonization.symmetry` with Mathlib instances or give a tensor presentation.
`Bosonization.TensorPresentation.bosonSymmetric` changes the exchange by the sign on
the tensor of the two odd projectors. The tensor and the associativity and unit maps
stay fixed. `Bosonization.TensorPresentation.exchange_iff_image_sign` transports this
correction through a complex-linear additive strong monoidal functor.
-/
