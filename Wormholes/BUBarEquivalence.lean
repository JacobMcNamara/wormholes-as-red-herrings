module

public import Wormholes.BUBarCoherence
public import Wormholes.BUBarNormal
public import Wormholes.BUBarSquare
public import Wormholes.BUBarSector

/-!
# Conjugation as a self-equivalence of 𝒞_BU

Restrict the identification with the double conjugate to the
images of the projections. This gives the unit X → X̄̄ of the
equivalence. Its inverse gives the counit.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Classical Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

/-- The geometric identification of every object with its double conjugate. -/
def geometricBarSquare :
    𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ≅ barFunctor symmetricLaws unitorLaws ⋙ barFunctor
      symmetricLaws unitorLaws :=
  barSquareIso symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds)

/-- The support-restricted component of the geometric square. -/
def geometricBarComponent (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶
    barObject symmetricLaws unitorLaws (barObject symmetricLaws unitorLaws X) :=
  barUnitary symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws partitionFunction
    traceFolds) X

theorem geometricBarSquare_val (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (geometricBarComponent symmetricLaws unitorLaws X).val = X.projector ≫ barSumUnitary symmetricLaws
      X.ambient := rfl

theorem geometricBarSquare_unitary (X : CBU.{w} bordisms partitionFunction traceFolds) :
    geometricBarComponent symmetricLaws unitorLaws X ≫ dagger (geometricBarComponent symmetricLaws unitorLaws
      X) = 𝟙 X :=
  barUnitary_dagger symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds) X

theorem geometricBarSquare_natural (f : X ⟶ Y) :
    f ≫ geometricBarComponent symmetricLaws unitorLaws Y =
      geometricBarComponent symmetricLaws unitorLaws X ≫ barMap symmetricLaws unitorLaws (barMap symmetricLaws
        unitorLaws f) :=
  barUnitary_natural symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds) f

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

include boundaryGeometry in
theorem geometricBarSquare_coherent (X : CBU.{w} bordisms partitionFunction traceFolds) :
    barMap symmetricLaws unitorLaws (geometricBarComponent symmetricLaws unitorLaws X) =
      geometricBarComponent symmetricLaws unitorLaws (barObject symmetricLaws unitorLaws X) :=
  barUnitary_coherent symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds)
    (hsConjugation_post_double symmetricLaws unitorLaws partitionFunction traceFolds boundaryGeometry) X

include boundaryGeometry in
theorem geometricBar_triangle (X : CBU.{w} bordisms partitionFunction traceFolds) :
    barMap symmetricLaws unitorLaws (geometricBarComponent symmetricLaws unitorLaws X) ≫
      dagger (geometricBarComponent symmetricLaws unitorLaws (barObject symmetricLaws unitorLaws X)) =
        𝟙 (barObject symmetricLaws unitorLaws X) := by
  rw [geometricBarSquare_coherent symmetricLaws unitorLaws boundaryGeometry]
  exact barUnitary_dagger symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds) (barObject symmetricLaws unitorLaws X)

/-- The functor on the underlying category is its own quasi-inverse,
with the prescribed comparison in both directions. Its action on hom
spaces is conjugate-linear as expressed by barHomEquiv, and preserves
and detects weak-star convergence by tendsto_barMap_iff. -/
def geometricBarEquivalence (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry :
    boundaryOps.BoundaryGeometry) :
    CBU.{w} bordisms partitionFunction traceFolds ≌ CBU.{w} bordisms partitionFunction traceFolds where
  functor := barFunctor symmetricLaws boundaryGeometry.unitorLaws
  inverse := barFunctor symmetricLaws boundaryGeometry.unitorLaws
  unitIso := geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws
  counitIso := (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).symm
  functor_unitIso_comp X := by
    dsimp only [geometricBarSquare, Iso.symm_hom, barSquareIso_hom_app,
      barSquareIso_inv_app, barFunctor]
    exact geometricBar_triangle symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry X

theorem geometricBarEquivalence_functor :
    (geometricBarEquivalence symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).functor = barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws := rfl

theorem geometricBarEquivalence_inverse :
    (geometricBarEquivalence symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).inverse = barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws := rfl

theorem geometricBarEquivalence_dagger (f : X ⟶ Y) :
    (geometricBarEquivalence symmetricLaws boundaryGeometry).functor.map (dagger f) =
      dagger ((geometricBarEquivalence symmetricLaws boundaryGeometry).functor.map f) := by
  dsimp only [geometricBarEquivalence, barFunctor]
  exact barMap_dagger symmetricLaws boundaryGeometry.unitorLaws f

end Wormholes.TracePairingData.CBU
