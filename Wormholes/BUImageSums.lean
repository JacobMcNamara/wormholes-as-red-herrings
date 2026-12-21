module

public import Wormholes.BUOrder
public import Wormholes.BUInducedEquiv

/-!
# Comparing the two orders of completion in Section 7

Families of one-boundary projection images are realized as sums in the
completion. Morphisms are supported bounded matrices in that realization.
The comparison is fully faithful. The inverse uses an orthogonal resolution
by images of minimal projectors, and both directions use unitary comparison maps.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

structure ProjectionFamily (bordisms : TracePairingData reflection) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) where
  Index : Type w
  term : Index → ProjectorImage bordisms partitionFunction traceFolds

abbrev ProjectionFamily.objects (A : ProjectionFamily.{w} bordisms partitionFunction traceFolds) (i : A.Index) :
    CBU.{w} bordisms partitionFunction traceFolds := ofProjector (A.term i)

def ProjectionFamily.realize (A : ProjectionFamily.{w} bordisms partitionFunction traceFolds) :
    CBU.{w} bordisms partitionFunction traceFolds :=
  sum A.objects

abbrev ImageSums (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :=
  InducedCategory (CBU.{w} bordisms partitionFunction traceFolds) ProjectionFamily.realize

def imageSumFunctor : ImageSums.{w} bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms partitionFunction
    traceFolds :=
  inducedFunctor ProjectionFamily.realize

def imageSumFullyFaithful : (imageSumFunctor.{w} (bordisms := bordisms) (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds)).FullyFaithful :=
  fullyFaithfulInducedFunctor ProjectionFamily.realize

variable (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 700000 in
include cylinders in
theorem exists_imageSum (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    ∃ A : ProjectionFamily.{max v r t} bordisms partitionFunction traceFolds, ∃ e : A.realize ≅ X, e.inv =
      dagger e.hom := by
  obtain ⟨I,V,_,e,he⟩ := geometric_sum.{t} cylinders X
  exact ⟨⟨I,V⟩,e,he⟩

def imageFamily (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :=
    (exists_imageSum.{t} cylinders X).choose

def imageComparison (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (imageFamily.{t} cylinders X).realize ≅ X :=
  (exists_imageSum.{t} cylinders X).choose_spec.choose

theorem imageComparison_unitary (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (imageComparison.{t} cylinders X).inv = dagger (imageComparison.{t} cylinders X).hom :=
  (exists_imageSum.{t} cylinders X).choose_spec.choose_spec

/-- Direct sums of images and images on direct sums are equivalent. -/
def completionEquivalence :
    ImageSums.{max v r t} bordisms partitionFunction traceFolds ≌ CBU.{max v r t} bordisms partitionFunction
      traceFolds :=
  Resolution.inducedEquiv ProjectionFamily.realize (imageFamily.{t} cylinders) (imageComparison.{t} cylinders)

theorem completionEquivalence_functor :
    (completionEquivalence.{t} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) cylinders).functor = imageSumFunctor := rfl

theorem completionEquivalence_counit (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (completionEquivalence.{t} cylinders).counitIso.inv.app X =
      dagger ((completionEquivalence.{t} cylinders).counitIso.hom.app X) :=
  WStar.Comparison.counit_inv ProjectionFamily.realize (imageFamily.{t} cylinders)
    (imageComparison.{t} cylinders)
    (imageComparison_unitary.{t} cylinders) X

set_option maxHeartbeats 900000 in
theorem completionEquivalence_unit (A : ImageSums.{max v r t} bordisms partitionFunction traceFolds) :
    ((completionEquivalence.{t} cylinders).unitIso.inv.app A).hom =
      dagger ((completionEquivalence.{t} cylinders).unitIso.hom.app A).hom :=
  WStar.Comparison.unit_inv ProjectionFamily.realize (imageFamily.{t} cylinders) (imageComparison.{t} cylinders)
    (imageComparison_unitary.{t} cylinders) A

end Wormholes.TracePairingData.CBU
