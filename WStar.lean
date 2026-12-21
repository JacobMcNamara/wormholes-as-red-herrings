module

public import WStar.Category
public import WStar.Comparison
public import WStar.Completion
public import WStar.Presentation
public import WStar.NormalFunctor
public import WStar.NormalHilbert
public import WStar.NormalRestriction
public import WStar.Projection
public import WStar.Matrix
public import WStar.Family
public import WStar.FullEmbedding
public import WStar.Positivity
public import WStar.Dagger
public import WStar.Grouped
public import WStar.HomNorm
public import WStar.Transport
public import WStar.WeakLimit
public import WStar.NormalSum
public import WStar.MatrixProduct
public import WStar.Squaring
public import WStar.SumPair
public import WStar.SumBound
public import WStar.SumMap
public import WStar.SumFunctor
public import WStar.Generation
public import WStar.CauchyLift
public import WStar.CauchyMap
public import WStar.Extension
public import WStar.CauchyExtension
public import WStar.ExtensionLift
public import WStar.ExtensionComparison
public import WStar.UnitaryExtension
public import WStar.CStarTensor
public import WStar.TensorNormal
public import WStar.TensorGenerators
public import WStar.Tensorator
public import WStar.TensoratorExtension
public import WStar.TensoratorCoherence
public import WStar.HilbertPresentation
public import WStar.HilbertLimit
public import WStar.HilbertCompletion
public import WStar.ExtensionFaithful
public import WStar.NormalDensity
public import WStar.TensoratorDensity
public import WStar.MonoidalComparison
public import WStar.FullSubcategory
public import WStar.FullTensorator
public import WStar.FullExtension
public import WStar.FullComparison
public import WStar.OppositeCategory
public import WStar.BoundedTransformation
public import WStar.FiniteNormal
public import WStar.HilbertPairing
public import WStar.HilbertMatrixTest
public import WStar.HilbertYoneda
public import WStar.Fullness
public import WStar.HilbertFullness
public import WStar.HilbertTotal
public import WStar.HilbertPresheaf
public import WStar.HilbertRealization
public import WStar.HilbertSymmetry
public import WStar.HilbertSymmetryFull
public import WStar.HilbertSymmetryRealization
public import WStar.HilbertActionContinuous
public import WStar.UnitaryPreimage
public import WStar.HilbertPresheafCategory
public import WStar.HilbertRepresentation
public import WStar.NormalFaithful
public import WStar.UnitaryRepCStar
public import WStar.UnitaryRepPresentation
public import WStar.CauchyEquivalence
public import WStar.MonoidalTransport
public import WStar.UnitaryTransport
public import WStar.HilbertPresheafNorm
public import WStar.HilbertPresheafPresentation
public import WStar.LiftedPresentation
public import WStar.Diagonal
public import WStar.HilbertPresheafComplete
public import WStar.HilbertRestriction
public import WStar.OppositeCStar
public import WStar.OppositeGeneration
public import WStar.TransportLaws
public import WStar.BoundedExtension
public import WStar.BoundedPresheaf
public import WStar.RestrictedYoneda
public import WStar.RestrictedEquivalence
public import WStar.RestrictedNorm
public import WStar.RestrictedPresentation

/-!
# W*-categories and operator families

* `WStar.WStarCategory` is the Banach predual property over a Tau Ceti C*-category.
* `WStar.Presentation` records chosen hom preduals and separate normality.
  A jointly separating family of normal composites tests normality of a bounded linear map.
* `WStar.Projection` splits self-adjoint idempotents in a dagger category.
* `WStar.IsOrthogonalSum.matrix_criterion` tests bounded matrices on finite rectangles.
* `WStar.OperatorFamily` realizes uniform norms by Hilbert sums.
* `WStar.OperatorPredual` constructs preduals and proves normality by testing
  matrix coefficients. In particular `dualEquiv` needs a proof that the
  reconstructed operators belong to the chosen subspace.
-/
