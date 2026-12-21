module

public import Wormholes.BUBosonizedPivotal
public import Wormholes.BUCompletedDoubleComparison

/-!
# Extension of the bosonized double comparison

The geometric double is the unique natural extension of the symmetric
pivotal comparison calculated with the auxiliary symmetry. For the
original symmetry the ratio remains the full parity involution.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 21000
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


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors

attribute [local irreducible] completedTwist finiteTwist

attribute [local irreducible] bosonizedPivotal daggerPivotal symmetricPivotal

local notation "conjugationFunctor" => barFunctor symmetricLaws boundaryGeometry.unitorLaws ⋙ barFunctor symmetricLaws
  boundaryGeometry.unitorLaws

private theorem pivot_map (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (bosonizedPivotal symmetricLaws boundaryGeometry sectors X).hom.hom =
      (daggerPivotal symmetricLaws boundaryGeometry X).hom.hom :=
  congrArg (fun e => e.hom.hom) (bosonizedPivotal_eq_dagger symmetricLaws boundaryGeometry sectors X)

theorem bosonizedPivotal_geometric (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (bosonizedPivotal symmetricLaws boundaryGeometry sectors X).hom.hom = geometricBarComponent symmetricLaws
      boundaryGeometry.unitorLaws X.obj :=
  (pivot_map symmetricLaws boundaryGeometry sectors X).trans (daggerPivotal_geometric symmetricLaws
    boundaryGeometry X)

theorem extends_bosonizedPivotal_iff (p : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ⟶ conjugationFunctor) :
    (∀ X : CBUfd.{w} cylinders partitionFunction traceFolds, p.app X.obj =
      (bosonizedPivotal symmetricLaws boundaryGeometry sectors X).hom.hom) ↔
      p = (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).hom := by
  exact ⟨fun h => geometricBarSquare_unique symmetricLaws boundaryGeometry p
    (fun X => (h X).trans (pivot_map symmetricLaws boundaryGeometry sectors X)), by
      rintro rfl X
      exact (bosonizedPivotal_geometric symmetricLaws boundaryGeometry sectors X).symm⟩

theorem bosonizedPivotal_ratio (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (symmetricPivotal symmetricLaws boundaryGeometry X).hom.hom ≫ dagger (bosonizedPivotal symmetricLaws
      boundaryGeometry sectors X).hom.hom =
      θ X.obj := by
  have ha := (symmetricBarComponent_eq symmetricLaws boundaryGeometry sectors X.obj).trans
    (symmetricBarSquare_finite symmetricLaws boundaryGeometry sectors X)
  have he := congrArg₂ (fun f g => f ≫ dagger g) ha.symm (bosonizedPivotal_geometric symmetricLaws
    boundaryGeometry sectors X)
  exact he.trans (symmetricBarSquare_ratio symmetricLaws boundaryGeometry sectors X.obj)

end Wormholes.TracePairingData.CBU
