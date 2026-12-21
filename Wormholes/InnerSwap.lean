module

public import Wormholes.InnerUnitPaths
public import Wormholes.TensoratorComponentSymmetry
public import Wormholes.SectorDecompositionSum

/-!
# Exchanging the factors of an intermediate channel

The change of basis of the multiplicity space is made before the outer channel is
applied. Linearity in the inclusion allows the inner exchange law to
be used even when the two index sets for the summands are unrelated.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws : boundaryOps.UnitorLaws)
  (twistLaws : boundaryOps.TwistLaws)
  (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)

include ht

theorem pathL_swap_inner (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators i j k a b c m z ≫ symmetricLaws.tensorMap (symmetricLaws.swapSector
      sectors i j).hom (𝟙 (sectors.rep k)) =
      symmetricLaws.exchangeSign sectors twistLaws i j • symmetricLaws.pathL sectors tensorators j i k b a
        c m z := by
  rw [symmetricLaws.pathL_expand, symmetricLaws.pathL_expand]
  refine Eq.trans ?_ ((symmetricLaws.fusionDecomposition sectors i j).sum_transport cylinders
    (symmetricLaws.fusionDecomposition sectors j i)
    (symmetricLaws.swapSector sectors i j).hom (symmetricLaws.exchangeSign sectors twistLaws i j)
      (sectors.d cylinders)
    (fun p r => (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun p r => (symmetricLaws.entryIndex sectors j i p r b a).eval tensorators)
    (symmetricLaws.tensoratorComponent_exchange sectors tensorators unitorLaws twistLaws ht i j a b)
    (fun l r => symmetricLaws.extendL sectors tensorators (symmetricLaws.pairObj sectors j i) l k r c m z))
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [Linear.smul_comp, Category.assoc]
  unfold tensorMap
  erw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Category.id_comp]
  rfl

omit ht in
theorem extendR_apply (X : ProjectorImage bordisms partitionFunction traceFolds) (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m)
    (f : sectors.rep j ⟶ X) :
    symmetricLaws.extendR sectors tensorators X i j a b m z f =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap (𝟙
        (sectors.rep i)) f := rfl

omit ht in
theorem right_transport {X Y : ProjectorImage bordisms partitionFunction traceFolds} (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m)
    (f : sectors.rep j ⟶ X) (g : X ⟶ Y) :
    (symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap (𝟙
      (sectors.rep i)) f) ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) g =
    symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap (𝟙
      (sectors.rep i)) (f ≫ g) := by
  rw [Category.assoc]
  exact congrArg (fun k => symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ k)
    ((symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (𝟙 (sectors.rep i)) f (𝟙 (sectors.rep i)) g).symm.trans (by rw [Category.id_comp]))

theorem pathR_swap_inner (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators i j k a b c m z ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i))
      (symmetricLaws.swapSector sectors j k).hom =
      symmetricLaws.exchangeSign sectors twistLaws j k • symmetricLaws.pathR sectors tensorators i k j a c
        b m z := by
  rw [symmetricLaws.pathR_expand, symmetricLaws.pathR_expand]
  have he := (symmetricLaws.fusionDecomposition sectors j k).sum_transport cylinders
    (symmetricLaws.fusionDecomposition sectors k j)
    (symmetricLaws.swapSector sectors j k).hom (symmetricLaws.exchangeSign sectors twistLaws j k)
      (sectors.d cylinders)
    (fun p r => (symmetricLaws.entryIndex sectors j k p r b c).eval tensorators)
    (fun p r => (symmetricLaws.entryIndex sectors k j p r c b).eval tensorators)
    (symmetricLaws.tensoratorComponent_exchange sectors tensorators unitorLaws twistLaws ht j k b c)
    (fun l r => symmetricLaws.extendR sectors tensorators (symmetricLaws.pairObj sectors k j) i l a r m z)
  simp only [symmetricLaws.extendR_apply] at he
  refine Eq.trans ?_ he
  simp only [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Linear.smul_comp]
  exact congrArg (fun v => (symmetricLaws.entryIndex sectors j k p r b c).eval tensorators • v)
    (symmetricLaws.right_transport sectors tensorators i (symmetricLaws.outputSector sectors j k p) a r m z
      ((symmetricLaws.fusionDecomposition sectors j k).incl p) (symmetricLaws.swapSector sectors j k).hom)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
