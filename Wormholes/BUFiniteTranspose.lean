module

public import Wormholes.BUFiniteDimensional
public import Wormholes.BUDaggerNormal

/-!
# The contravariant functor on finite objects

The transpose is an isometric linear equivalence on hom spaces.
Both the dagger and the geometric conjugation are conjugate linear.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 65000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y V : CBUfd.{w} cylinders partitionFunction traceFolds}

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

/-- The contravariant map obtained by taking the geometric conjugate of the dagger. -/
def finiteTranspose (f : X ⟶ Y) : finiteBar symmetricLaws boundaryGeometry Y ⟶
    finiteBar symmetricLaws boundaryGeometry X :=
  ObjectProperty.homMk (barMap symmetricLaws boundaryGeometry.unitorLaws (dagger f.hom))

def transposeIsometry (A B : CBU.{w} bordisms partitionFunction traceFolds) :
    (A ⟶ B) ≃ₗᵢ[ℂ] (barObject symmetricLaws boundaryGeometry.unitorLaws B ⟶
      barObject symmetricLaws boundaryGeometry.unitorLaws A) :=
  (daggerIsometry A B).trans (barHomEquiv symmetricLaws boundaryGeometry.unitorLaws B A)

theorem finiteTranspose_hom (f : X ⟶ Y) :
    (finiteTranspose symmetricLaws boundaryGeometry f).hom = transposeIsometry symmetricLaws boundaryGeometry
      X.obj Y.obj f.hom := rfl

theorem finiteTranspose_id (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    finiteTranspose symmetricLaws boundaryGeometry (𝟙 X) = 𝟙 (finiteBar symmetricLaws boundaryGeometry X) := by
  apply ObjectProperty.hom_ext
  change barMap symmetricLaws boundaryGeometry.unitorLaws (dagger (𝟙 X.obj)) =
    𝟙 (barObject symmetricLaws boundaryGeometry.unitorLaws X.obj)
  rw [dagger_id, barMap_id]

theorem finiteTranspose_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    finiteTranspose symmetricLaws boundaryGeometry (f ≫ g) = finiteTranspose symmetricLaws boundaryGeometry g ≫
      finiteTranspose symmetricLaws boundaryGeometry f := by
  apply ObjectProperty.hom_ext
  change barMap symmetricLaws boundaryGeometry.unitorLaws (dagger (f.hom ≫ g.hom)) =
    barMap symmetricLaws boundaryGeometry.unitorLaws (dagger g.hom) ≫
      barMap symmetricLaws boundaryGeometry.unitorLaws (dagger f.hom)
  rw [dagger_comp, barMap_comp]

theorem finiteTranspose_dagger (f : X ⟶ Y) :
    (finiteTranspose symmetricLaws boundaryGeometry (ObjectProperty.homMk (P := finiteObjects cylinders)
      (X := Y) (Y := X) (dagger f.hom))).hom = dagger (finiteTranspose symmetricLaws boundaryGeometry f).hom :=
  barMap_dagger symmetricLaws boundaryGeometry.unitorLaws (dagger f.hom)

def finiteDualFunctor : (CBUfd.{w} cylinders partitionFunction traceFolds)ᵒᵖ ⥤ CBUfd.{w} cylinders
    partitionFunction traceFolds where
  obj X := finiteBar symmetricLaws boundaryGeometry X.unop
  map f := finiteTranspose symmetricLaws boundaryGeometry f.unop
  map_id X := finiteTranspose_id symmetricLaws boundaryGeometry X.unop
  map_comp f g := finiteTranspose_comp symmetricLaws boundaryGeometry g.unop f.unop

end Wormholes.TracePairingData.CBU
