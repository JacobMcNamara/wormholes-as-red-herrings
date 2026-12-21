# Unitary comparisons of chosen duals

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import UnitaryDuality`](../UnitaryDuality.lean) · [Example](../Examples/UnitaryDuality.lean)

The library works in a monoidal category with specified pairings.
The [examples](../Examples/UnitaryDuality.lean) show that a coevaluation determines
the comparison and that unitarity transfers to the adjoint left comparison.

## Comparing two pairings

Mathlib's `ExactPairing X Y` has coevaluation `𝟙_ K ⟶ X ⊗ Y` and evaluation
`Y ⊗ X ⟶ 𝟙_ K`. Given two right duals of `X`, the canonical comparison
carries one coevaluation to the other. [Comparison](Comparison.lean)
gives these equations for coevaluations and evaluations on both sides.

In a Tau Ceti dagger category, suppose the dagger preserves tensor products
and each right evaluation has the corresponding left coevaluation as its adjoint.
If the right comparison is unitary, `UnitaryDuality.dualIso_eq` identifies
it with the left comparison. Taking the dagger of the evaluation equation gives
the left coevaluation equation, which determines the morphism.

[Dagger](Dagger.lean) proves that the adjoint relation
persists under tensor products when left unitors and associators are unitary.
Then `dualTensor_eq` gives agreement of the two tensor comparisons, again
assuming unitarity of the right comparison. For the canonical pairing of
the tensor unit, `unit_adjoint` needs only unitarity of right unitors.

## Tensor products and mates

[TensorPairing](TensorPairing.lean) expands
`ExactPairing.tensor_coevaluation` and `tensor_evaluation` into unitors
and associators. The dual of a tensor has the factors in reverse order.
[NestedCups](NestedCups.lean) describes insertion and
reassociation of arbitrary coevaluations without assuming a braiding.

Tau Ceti's `Monoidal.Rigid.Mate` supplies comparison equations and `ExactPairing.leftHom_ext`.
For arrows **out of** a right dual, `cancel_right_coev` uses Mathlib's
`tensorLeftHomEquiv`. Tau Ceti's `rightHom_ext` tests arrows into a right
dual by evaluation. [Coherence](Coherence.lean) uses
`DualFunctor` and `LeftDualFunctor` for naturality, and rewrites right
associativity and unit laws for mates of the inverse structure maps.
`UnitaryDuality.rightDualUnitIso` needs a chosen dual of the unit alone,
whereas `TauCeti.rightDualUnitIso` uses a right rigid structure.

## Use in the formalization

[MonoidalDaggerLaws.dualTensor_eq](../Wormholes/BUDaggerDualTensor.lean)
compares Mathlib's left and right dual isomorphisms for `ExactPairing`.
It needs monoidal dagger laws, adjoint cups and caps, and a unitary right
comparison. [finite_rightDualTensor_unitary](../Wormholes/BUUnitaryTensorDual.lean)
establishes the last condition using normalized pairings in the finite category.

[`BUDaggerDualTensor`](../Wormholes/BUDaggerDualTensor.lean)
uses `MonoidalDaggerLaws` to give a local `TauCeti.DaggerCategory`
and `Iso.isUnitary_hom_iff` to pass to inverses.
[`BUFiniteDualAgreement`](../Wormholes/BUFiniteDualAgreement.lean)
proves `finite_ev_adjoint` and combines this with the tensor and unit
unitarity results. Under the [inclusion of the full subcategory](../Wormholes/BUForgetPair.lean)
the pairings and tensor comparisons agree with the ambient ones by
definitional equality. See [conjugation by mates](../Wormholes/BUMateConjugation.lean).

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
