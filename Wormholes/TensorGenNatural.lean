module

public import Wormholes.FiberTensor
public import Wormholes.FiberMap

/-!
# Naturality of the tensor product on column generators
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (tensorators :
    symmetricLaws.TensoratorMatrices sectors)

/-- Applying a product of supported arrows to a tensor generator is
postcomposition in each input. -/
theorem tensoratorOnBasis_natural {i j : sectors.Index}
    {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (u : X ⟶ X') (v : Y ⟶ Y') :
    sectors.fiberMap cylinders (symmetricLaws.tensorMap u v).val (symmetricLaws.tensorMap u v).property.1
        (symmetricLaws.tensoratorOnBasis sectors tensorators a b f g) =
      symmetricLaws.tensoratorOnBasis sectors tensorators a b (f ≫ u) (g ≫ v) := by
  let L : sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj) →L[ℂ]
      sectors.extendedHilbert cylinders (disjointUnion.obj X'.obj Y'.obj) :=
    sectors.fiberMap cylinders (symmetricLaws.tensorMap u v).val (symmetricLaws.tensorMap u v).property.1
  change L (∑ r, (symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators •
    symmetricLaws.fusionSummandVector sectors f g r) = _
  unfold tensoratorOnBasis
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact (sectors.fiberMap_basisTensor cylinders r.2
    ((symmetricLaws.resolution sectors i j).incl r.1 ≫ symmetricLaws.tensorMap f g)
      (symmetricLaws.tensorMap u v)).trans
      (congrArg (sectors.basisTensor cylinders r.2)
        ((Category.assoc ((symmetricLaws.resolution sectors i j).incl r.1)
          (symmetricLaws.tensorMap f g) (symmetricLaws.tensorMap u v)).trans
            (congrArg ((symmetricLaws.resolution sectors i j).incl r.1 ≫ ·)
              (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds
                cylinders symmetricLaws.coherent.gluing f g u v).symm)))

/-- Multipliers send basic input vectors to basic vectors, and their product
has the corresponding action on the prescribed tensor product. -/
theorem tensorBasic_natural {A B C E : Obj}
    (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
      bordisms.LeftFamily partitionFunction C E)
    (hu : InBicommutant partitionFunction traceFolds leftFamily₁) (hv : InBicommutant partitionFunction
      traceFolds leftFamily₂)
    (x : sectors.BasisTensorIndex cylinders A) (y : sectors.BasisTensorIndex cylinders C) :
    ∃ (x' : sectors.BasisTensorIndex cylinders B) (y' : sectors.BasisTensorIndex cylinders E),
      sectors.fiberMap cylinders leftFamily₁ hu (sectors.basic cylinders A x) = sectors.basic cylinders B x' ∧
      sectors.fiberMap cylinders leftFamily₂ hv (sectors.basic cylinders C y) = sectors.basic cylinders E y' ∧
      sectors.fiberMap cylinders (symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction
        leftFamily₁ leftFamily₂)
          (symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant partitionFunction traceFolds
            cylinders symmetricLaws.coherent.gluing hu hv)
          (symmetricLaws.tensorBasic sectors tensorators A C x y) =
        symmetricLaws.tensorBasic sectors tensorators B E x' y' := by
  let u' : identityProjector partitionFunction traceFolds A ⟶ identityProjector partitionFunction traceFolds B :=
    ⟨leftFamily₁, hu, fun _ _ => rfl, fun _ _ => rfl⟩
  let v' : identityProjector partitionFunction traceFolds C ⟶ identityProjector partitionFunction traceFolds E :=
    ⟨leftFamily₂, hv, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨⟨x.1, x.2.1, x.2.2 ≫ u'⟩, ⟨y.1, y.2.1, y.2.2 ≫ v'⟩, ?_, ?_, ?_⟩
  · exact sectors.fiberMap_basisTensor cylinders x.2.1 x.2.2 u'
  · exact sectors.fiberMap_basisTensor cylinders y.2.1 y.2.2 v'
  · exact symmetricLaws.tensoratorOnBasis_natural sectors tensorators x.2.1 y.2.1 x.2.2 y.2.2 u' v'

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
