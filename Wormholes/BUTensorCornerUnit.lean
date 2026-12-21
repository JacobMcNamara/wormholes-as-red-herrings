module

public import Wormholes.BUTensorGlue
public import Wormholes.BUAmbientMap
public import Wormholes.BUTensorSumUnit

/-!
# The tensor unit on projection images

The empty boundary gives the tensor unit with full support. Naturality
of the two insertions on Hilbert sums, applied to the support itself,
allows each insertion to restrict to a unitary. Their inverses give the
left and right unitors on all projection images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
    (X : CBU.{w} bordisms partitionFunction traceFolds)

/-- The empty boundary included with identity support. -/
abbrev tensorUnit (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :
    CBU.{w} bordisms partitionFunction traceFolds :=
  ofSum (BUSum.tensorUnit spatial partitionFunction traceFolds)

/-- Insert the empty boundary to the left of a projection image. -/
def insertL : X ≅ tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
    (tensorUnit spatial partitionFunction traceFolds) X :=
  restrictUnitary (X := X)
    (Y := tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
      (tensorUnit spatial partitionFunction traceFolds) X)
    (BUSum.insertL symmetricLaws X.ambient) (BUSum.insertL_dagger symmetricLaws X.ambient)
    (BUSum.dagger_insertL symmetricLaws X.ambient) (BUSum.insertL_natural symmetricLaws unitorLaws X.projector)

/-- Insert the empty boundary to the right of a projection image. -/
def insertR : X ≅ tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue X
    (tensorUnit spatial partitionFunction traceFolds) :=
  restrictUnitary (X := X)
    (Y := tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue X
      (tensorUnit spatial partitionFunction traceFolds))
    (BUSum.insertR symmetricLaws X.ambient) (BUSum.insertR_dagger symmetricLaws X.ambient)
    (BUSum.dagger_insertR symmetricLaws X.ambient) (BUSum.insertR_natural symmetricLaws unitorLaws X.projector)

theorem insertL_unitary : (insertL symmetricLaws unitorLaws X).inv = dagger (insertL symmetricLaws unitorLaws
    X).hom := rfl

theorem insertR_unitary : (insertR symmetricLaws unitorLaws X).inv = dagger (insertR symmetricLaws unitorLaws
    X).hom := rfl

theorem ambient_insertL :
    AmbientMap (insertL symmetricLaws unitorLaws X).hom (BUSum.insertL symmetricLaws X.ambient) :=
  ⟨rfl, BUSum.insertL_natural symmetricLaws unitorLaws X.projector⟩

theorem ambient_insertR :
    AmbientMap (insertR symmetricLaws unitorLaws X).hom (BUSum.insertR symmetricLaws X.ambient) :=
  ⟨rfl, BUSum.insertR_natural symmetricLaws unitorLaws X.projector⟩

theorem ambient_removeL :
    AmbientMap (insertL symmetricLaws unitorLaws X).inv (BUSum.dagger (BUSum.insertL symmetricLaws X.ambient)) :=
  (ambient_insertL symmetricLaws unitorLaws X).dagger

theorem ambient_removeR :
    AmbientMap (insertR symmetricLaws unitorLaws X).inv (BUSum.dagger (BUSum.insertR symmetricLaws X.ambient)) :=
  (ambient_insertR symmetricLaws unitorLaws X).dagger

variable {X} {Y : CBU.{w} bordisms partitionFunction traceFolds}

theorem insertL_natural (f : X ⟶ Y) :
    f ≫ (insertL symmetricLaws unitorLaws Y).hom = (insertL symmetricLaws unitorLaws X).hom ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue (𝟙
        (tensorUnit spatial partitionFunction traceFolds)) f := by
  have hf : AmbientMap f f.val := ⟨(source_support f).symm, (target_support f).symm⟩
  exact (hf.comp (ambient_insertL symmetricLaws unitorLaws Y)).eq ((ambient_insertL symmetricLaws unitorLaws
    X).comp
    ((AmbientMap.id (tensorUnit spatial partitionFunction traceFolds)).tensor hf
      symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue))
    (BUSum.insertL_natural symmetricLaws unitorLaws f.val)

theorem insertR_natural (f : X ⟶ Y) :
    f ≫ (insertR symmetricLaws unitorLaws Y).hom = (insertR symmetricLaws unitorLaws X).hom ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue f (𝟙
        (tensorUnit spatial partitionFunction traceFolds)) := by
  have hf : AmbientMap f f.val := ⟨(source_support f).symm, (target_support f).symm⟩
  exact (hf.comp (ambient_insertR symmetricLaws unitorLaws Y)).eq ((ambient_insertR symmetricLaws unitorLaws
    X).comp
    (hf.tensor (AmbientMap.id (tensorUnit spatial partitionFunction traceFolds))
      symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue))
    (BUSum.insertR_natural symmetricLaws unitorLaws f.val)

/-- Naturality in the direction of the left unitor. -/
theorem removeL_natural (f : X ⟶ Y) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue (𝟙
      (tensorUnit spatial partitionFunction traceFolds)) f ≫
      (insertL symmetricLaws unitorLaws Y).inv = (insertL symmetricLaws unitorLaws X).inv ≫ f := by
  apply (cancel_epi (insertL symmetricLaws unitorLaws X).hom).mp
  rw [← Category.assoc, ← insertL_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Naturality in the direction of the right unitor. -/
theorem removeR_natural (f : X ⟶ Y) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue f (𝟙
      (tensorUnit spatial partitionFunction traceFolds)) ≫
      (insertR symmetricLaws unitorLaws Y).inv = (insertR symmetricLaws unitorLaws X).inv ≫ f := by
  apply (cancel_epi (insertR symmetricLaws unitorLaws X).hom).mp
  rw [← Category.assoc, ← insertR_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end Wormholes.TracePairingData.CBU
