module

public import Wormholes.TensoratorComponents

/-!
# Factoring through products of representative simple objects

Compression by a product of two minimal projections factors through the
tensor product of their chosen representatives. The equality is stated
on multiplier families, so no transport between identity projection
objects is needed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Compression by a product of minimal projections factors through a pair
of representative sectors and columns into the original boundaries. -/
theorem product_factor {A B : Obj}
    (leftFamily₁ : bordisms.LeftFamily partitionFunction A A) (hp : MinimalProjector partitionFunction
      traceFolds leftFamily₁)
    (leftFamily₂ : bordisms.LeftFamily partitionFunction B B) (hq : MinimalProjector partitionFunction
      traceFolds leftFamily₂)
    {m : sectors.Index} (f : sectors.rep m ⟶ identityProjector partitionFunction traceFolds
      (disjointUnion.obj A B)) :
    ∃ (i j : sectors.Index)
      (a : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A)
      (b : sectors.rep j ⟶ identityProjector partitionFunction traceFolds B)
      (g : sectors.rep m ⟶ symmetricLaws.pairObj sectors i j),
      (g ≫ symmetricLaws.tensorMap a b).val =
        fun X => (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction leftFamily₁
          leftFamily₂ X).comp (f.val X) := by
  let X : ProjectorImage bordisms partitionFunction traceFolds := ⟨A, leftFamily₁, hp.1⟩
  let Y : ProjectorImage bordisms partitionFunction traceFolds := ⟨B, leftFamily₂, hq.1⟩
  obtain ⟨i, e, _⟩ := sectors.covers X hp
  obtain ⟨j, d, _⟩ := sectors.covers Y hq
  let a : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A := e.hom ≫
    imageι partitionFunction traceFolds X
  let b : sectors.rep j ⟶ identityProjector partitionFunction traceFolds B := d.hom ≫
    imageι partitionFunction traceFolds Y
  let g : sectors.rep m ⟶ symmetricLaws.pairObj sectors i j :=
    f ≫ imageπ partitionFunction traceFolds (symmetricLaws.prod X Y) ≫ symmetricLaws.tensorMap e.inv d.inv
  have he : symmetricLaws.tensorMap e.inv d.inv ≫ symmetricLaws.tensorMap a b =
      symmetricLaws.tensorMap (imageι partitionFunction traceFolds X) (imageι partitionFunction traceFolds
        Y) := by
    change symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing _ _ ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing _ _ = _
    rw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
    simp only [a, b, Iso.inv_hom_id_assoc]
  refine ⟨i, j, a, b, g, ?_⟩
  change (f ≫ imageπ partitionFunction traceFolds (symmetricLaws.prod X Y) ≫ symmetricLaws.tensorMap e.inv
    d.inv ≫
    symmetricLaws.tensorMap a b).val = _
  rw [he]
  funext T
  apply ContinuousLinearMap.ext
  intro x
  exact (symmetricLaws.prod X Y).isProjector.idem T (f.val T x)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
