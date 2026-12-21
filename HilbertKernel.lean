module

public import HilbertKernel.PositiveKernel
public import HilbertKernel.Extension
public import HilbertKernel.Continuity
public import HilbertKernel.MinimalRealization
public import HilbertKernel.Antiunitary

/-!
# Positive kernels and minimal Hilbert space realizations

For a kernel `K`, the vectors `K.ket` span a dense subspace of `K.Hilbert`
and realize the prescribed inner products. Use
`HilbertKernel.existsUnique_minimalRealizationEquiv` to identify another
total realization. Reversing the Gram matrix instead gives the antiunitary
extension `HilbertKernel.exists_antiunitary_of_gram`.
-/
