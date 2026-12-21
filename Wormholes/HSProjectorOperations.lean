module

public import Wormholes.HSProjectorLaws
public import Wormholes.RestrictedNaturality

/-!
# Operations on regular representatives of supported arrows

Applying an arrow to its source witness recovers a ket. These kets
remember the entire arrow and respect the linear operations, dagger,
composition, disjoint union and boundary relabeling.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

namespace ProjectorImage.HSProjector

variable (x : X.HSProjector) (cylinders : bordisms.CylinderSemigroup) (y : Y.HSProjector)

include cylinders in
theorem outKet_id : x.outKet (𝟙 X) = x.ket := x.fix cylinders

include cylinders in
theorem outKet_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    x.outKet (f ≫ g) = compose partitionFunction traceFolds X.obj Y.obj V.obj (y.outKet g) (x.outKet f) := by
  apply regularL_injective partitionFunction traceFolds cylinders
  rw [regularL_compose, x.outKet_regular, y.outKet_regular, x.outKet_regular]
  rfl

include cylinders in
theorem outKet_dagger (f : X ⟶ Y) :
    y.outKet (imageDagger partitionFunction traceFolds f) = bordisms.dagger partitionFunction (x.outKet f) := by
  rw [y.outKet_eq_inKet cylinders x, inKet, imageDagger_invol]

@[simp] theorem outKet_zero : x.outKet (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem outKet_add (f g : X ⟶ Y) :
    x.outKet (f + g) = x.outKet f + x.outKet g := rfl

@[simp] theorem outKet_smul (c : ℂ) (f : X ⟶ Y) :
    x.outKet (c • f) = c • x.outKet f := rfl

/-- The linear map on the supported hom-space obtained from the source witness. -/
def outKetLinear (Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗ[ℂ] bordisms.HSHom partitionFunction X.obj Y.obj where
  toFun := x.outKet
  map_add' := x.outKet_add
  map_smul' := x.outKet_smul

theorem outKet_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    x.outKet (∑ i ∈ s, f i) = ∑ i ∈ s, x.outKet (f i) :=
  map_sum (x.outKetLinear Y) f s

theorem outKet_injective : Function.Injective (x.outKet (Y := Y)) := by
  intro f g h
  apply Subtype.ext
  rw [← x.outKet_regular f, ← x.outKet_regular g, h]

end ProjectorImage.HSProjector

namespace BoundaryOps.SymmetricLaws

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)
  (x : X.HSProjector) (y : Y.HSProjector)

theorem outKet_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    (symmetricLaws.prodHSProjector x y).outKet (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
      partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing f g) =
      disjointUnion.tensor partitionFunction X.obj X'.obj Y.obj Y'.obj (x.outKet f) (y.outKet g) := by
  apply regularL_injective partitionFunction traceFolds cylinders
  rw [(symmetricLaws.prodHSProjector x y).outKet_regular]
  exact (symmetricLaws.regularL_tensorHom (x.outKet_regular f) (y.outKet_regular g)).symm

theorem outKet_post (u : boundaryOps.Iso X.obj Y.obj) (f : X ⟶ Y)
    (hf : f.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A).comp
      (X.projector A)) :
    x.outKet f = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X.obj u x.ket := by
  rw [ProjectorImage.HSProjector.outKet, hf, ContinuousLinearMap.comp_apply,
    x.fix cylinders, symmetricLaws.ketBoundaryIsos.postFamily_apply]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
