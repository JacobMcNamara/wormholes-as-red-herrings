module

public import Wormholes.BUBarSector

/-!
# Changing the target of conjugation on embedded projections

The identification of the two conjugated support projections induces a
unitary comparison. A map implementing geometric conjugation in the
double commutant intertwines these comparisons after embedding.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

private theorem eqToIso_hom_natural_of_heq {C : Type*} [Category* C]
    {X Y X' Y' : C} (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : HEq f g) : f ≫ (eqToIso hy).hom = (eqToIso hx).hom ≫ g := by
  subst X' Y'
  simpa using eq_of_heq h

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A B : ProjectorImage bordisms partitionFunction traceFolds}

private theorem eqToIso_unitary {X Y : CBU.{w} bordisms partitionFunction traceFolds} (h : X = Y) :
    (eqToIso h).inv = dagger (eqToIso h).hom := by
  subst Y
  simp

/-- Transport along the equality of the conjugated support projections. -/
def imageBarIso (a : A.HSProjector) :
    barObject symmetricLaws unitorLaws (ofProjector.{w} A) ≅ ofProjector (symmetricLaws.dualObj a) :=
  eqToIso (barObject_ofProjector symmetricLaws unitorLaws a)

theorem imageBarIso_unitary (a : A.HSProjector) :
    (imageBarIso.{w} symmetricLaws unitorLaws a).inv = dagger (imageBarIso.{w} symmetricLaws unitorLaws a).hom :=
  eqToIso_unitary (barObject_ofProjector symmetricLaws unitorLaws a)

/-- The comparison is natural whenever the underlying morphism
is the conjugate of the original arrow in the double commutant. -/
theorem imageBarIso_natural (a : A.HSProjector) (b : B.HSProjector) (f : A ⟶ B)
    (g : symmetricLaws.dualObj a ⟶ symmetricLaws.dualObj b)
    (h : baseMap g = (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (baseMap f)) :
    barMap symmetricLaws unitorLaws (imageMap.{w} f) ≫ (imageBarIso symmetricLaws unitorLaws b).hom =
      (imageBarIso symmetricLaws unitorLaws a).hom ≫ imageMap g := by
  refine eqToIso_hom_natural_of_heq (barObject_ofProjector.{w} symmetricLaws unitorLaws a)
    (barObject_ofProjector.{w} symmetricLaws unitorLaws b) (barMap symmetricLaws unitorLaws (imageMap f))
      (imageMap g) ?_
  refine heq_of_val_heq (barObject_ofProjector symmetricLaws unitorLaws a)
    (barObject_ofProjector symmetricLaws unitorLaws b)
    _ _ (heq_of_eq ?_)
  change barSumMap symmetricLaws unitorLaws (BUSum.amplify.{w} (baseMap f)) = BUSum.amplify.{w} (baseMap g)
  rw [barSumMap_amplify, h]
  rfl

end Wormholes.TracePairingData.CBU
