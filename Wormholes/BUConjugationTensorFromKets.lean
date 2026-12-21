module

public import Wormholes.BUTensorCoevIdentity
public import Wormholes.BUFoldProduct
public import Wormholes.BUOrderedTensorMatch

/-!
# Conjugation of tensor products in 𝒞_BU^fd

For X and Y finite-dimensional, rigidity gives an isomorphism
Ȳ ⊗ X̄ ≅ overline{X ⊗ Y}. Compatibility of |N⟩_Bord with
disjoint union identifies this isomorphism with the geometric
one, first on images of minimal projectors and then on arbitrary
finite-dimensional objects. Apply the symmetry to get the formula
with X̄ first.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 25000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry
  h.conjugateTensorAfterSwap (fun f g => h.conjugateTensorAfterSwap_natural f g)

include b

theorem tensorCoevIdentity_of_ketLaws (a : A.HSProjector) (v : B.HSProjector) :
    TensorCoevIdentity.{w} symmetricLaws boundaryGeometry h.conjugateTensorAfterSwap (fun f g =>
      h.conjugateTensorAfterSwap_natural f g) a v :=
  (tensorCoevIdentity_iff_ketBordism symmetricLaws boundaryGeometry _ _ a v).mpr
    (symmetricLaws.ketTensor_eq_ketHomUnitary h b partitionFunction traceFolds a.ket v.ket)

theorem finiteBarTensor_of_ketLaws (hx : IsFiniteDimensional cylinders X)
    (hy : IsFiniteDimensional cylinders Y) :
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom = (Φ X Y).hom :=
  (finiteBarTensor_geometric_iff.{w} symmetricLaws boundaryGeometry h.conjugateTensorAfterSwap
    (fun f g => h.conjugateTensorAfterSwap_natural f g) partitionFunction traceFolds).mpr
    (fun A B ha hb => tensorCoevIdentity_of_ketLaws symmetricLaws boundaryGeometry h b (A.hsProjector cylinders
      ha) (B.hsProjector cylinders hb)) hx hy

theorem finiteOrderedBar_of_ketLaws (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) X Y).hom =
      (barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator (fun f g =>
        h.monoidal f g) X.obj Y.obj).hom :=
  finiteOrderedBar_match symmetricLaws boundaryGeometry h.conjugationTensorator (fun f g => h.monoidal f g) X Y
    (finiteBarTensor_of_ketLaws symmetricLaws boundaryGeometry h b X.property Y.property)

end Wormholes.TracePairingData.CBU
