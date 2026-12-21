module

public import Wormholes.BUBarSumEquiv
public import Wormholes.BUCornerNorm

/-!
# Conjugation on the baby universe category

Conjugate the actual support projection and each supported operator.
Full faithfulness on Hilbert sums reflects both support equations, so the
inverse on hom spaces also restricts to the projection completion.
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

def barObject (X : CBU.{w} bordisms partitionFunction traceFolds) : CBU.{w} bordisms partitionFunction
    traceFolds where
  ambient := barSum kets X.ambient
  projector := barSumMap symmetricLaws unitorLaws X.projector
  idempotent := by rw [← barSumMap_comp, X.idempotent]
  self := by rw [← barSumMap_dagger, X.self]

def barMap (f : X ⟶ Y) : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws Y :=
  ⟨barSumMap symmetricLaws unitorLaws f.val, by
    change barSumMap symmetricLaws unitorLaws X.projector ≫ barSumMap symmetricLaws unitorLaws f.val = _
    rw [← barSumMap_comp, f.property.1], by
    change barSumMap symmetricLaws unitorLaws f.val ≫ barSumMap symmetricLaws unitorLaws Y.projector = _
    rw [← barSumMap_comp, f.property.2]⟩

theorem barMap_val (f : X ⟶ Y) : (barMap symmetricLaws unitorLaws f).val = barSumMap symmetricLaws unitorLaws
    f.val := rfl

theorem barMap_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    barMap symmetricLaws unitorLaws (𝟙 X) = 𝟙 (barObject symmetricLaws unitorLaws X) := rfl

theorem barMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    barMap symmetricLaws unitorLaws (f ≫ g) = barMap symmetricLaws unitorLaws f ≫
      barMap symmetricLaws unitorLaws g :=
  hom_ext (barSumMap_comp symmetricLaws unitorLaws f.val g.val)

theorem barMap_dagger (f : X ⟶ Y) :
    barMap symmetricLaws unitorLaws (dagger f) = dagger (barMap symmetricLaws unitorLaws f) :=
  hom_ext (barSumMap_dagger symmetricLaws unitorLaws f.val)

theorem barMap_add (f g : X ⟶ Y) : barMap symmetricLaws unitorLaws (f + g) = barMap symmetricLaws unitorLaws
    f + barMap symmetricLaws unitorLaws g :=
  hom_ext (barSumMap_add symmetricLaws unitorLaws f.val g.val)

theorem barMap_smul (c : ℂ) (f : X ⟶ Y) :
    barMap symmetricLaws unitorLaws (c • f) = star c • barMap symmetricLaws unitorLaws f :=
  hom_ext (barSumMap_smul symmetricLaws unitorLaws c f.val)

theorem barMap_norm (f : X ⟶ Y) : ‖barMap symmetricLaws unitorLaws f‖ = ‖f‖ :=
    barSumMap_norm symmetricLaws unitorLaws f.val

def unbarMap (f : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws Y) : X ⟶ Y := by
  let g : barSum kets X.ambient ⟶ barSum kets Y.ambient := f.val
  have h : Function.Injective (barSumMap symmetricLaws unitorLaws (X := X.ambient) (Y := Y.ambient)) :=
    (barSumEquiv symmetricLaws unitorLaws X.ambient Y.ambient).injective
  refine ⟨unbarSumMap symmetricLaws unitorLaws g, h ?_, h ?_⟩
  · rw [barSumMap_comp, barSumMap_unbarSumMap]
    exact f.property.1
  · rw [barSumMap_comp, barSumMap_unbarSumMap]
    exact f.property.2

theorem unbarMap_barMap (f : X ⟶ Y) : unbarMap symmetricLaws unitorLaws (barMap symmetricLaws unitorLaws f) =
    f :=
  hom_ext (unbarSumMap_barSumMap symmetricLaws unitorLaws f.val)

theorem barMap_unbarMap (f : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws Y) :
    barMap symmetricLaws unitorLaws (unbarMap symmetricLaws unitorLaws f) = f :=
  hom_ext (barSumMap_unbarSumMap symmetricLaws unitorLaws (X := X.ambient) (Y := Y.ambient) f.val)

def barHomEquiv (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ⋆[ℂ] (barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws Y) where
  toFun := barMap symmetricLaws unitorLaws
  invFun := unbarMap symmetricLaws unitorLaws
  left_inv := unbarMap_barMap symmetricLaws unitorLaws
  right_inv := barMap_unbarMap symmetricLaws unitorLaws
  map_add' := barMap_add symmetricLaws unitorLaws
  map_smul' := barMap_smul symmetricLaws unitorLaws
  norm_map' := barMap_norm symmetricLaws unitorLaws

def barFunctor : CBU.{w} bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms partitionFunction
    traceFolds where
  obj := barObject symmetricLaws unitorLaws
  map := barMap symmetricLaws unitorLaws
  map_id := barMap_id symmetricLaws unitorLaws
  map_comp := barMap_comp symmetricLaws unitorLaws

def barFullyFaithful :
    (barFunctor.{w} symmetricLaws unitorLaws (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).FullyFaithful where
  preimage f := unbarMap symmetricLaws unitorLaws f
  map_preimage := barMap_unbarMap symmetricLaws unitorLaws
  preimage_map := unbarMap_barMap symmetricLaws unitorLaws

end Wormholes.TracePairingData.CBU
