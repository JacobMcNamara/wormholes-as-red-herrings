module

public import Wormholes.FusionIsos
public import Wormholes.TensoratorComponents

/-!
# Three cyclic permutations of represented tensor products

The associator followed by the swap moves the first of three factors to
the end. Its restricted multiplier is the geometric cyclic identification
composed with the source projection. The geometric order-three law then
passes to the three successive restricted maps.
-/

@[expose] public noncomputable section

open CategoryTheory

set_option maxHeartbeats 800000

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

/-- Move the first factor of a left-associated triple to the end. -/
def cyclic (boundaryOps : BoundaryOps kets) (A B C : Obj) :
    boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj A B) C) (disjointUnion.obj (disjointUnion.obj B
      C) A) :=
  boundaryOps.comp (boundaryOps.swap A (disjointUnion.obj B C)) (boundaryOps.assoc A B C)

/-- Three successive cyclic boundary identifications give the identity. -/
def CyclicLaw (boundaryOps : BoundaryOps kets) : Prop :=
  ∀ A B C, boundaryOps.comp (boundaryOps.cyclic C A B) (boundaryOps.comp (boundaryOps.cyclic B C A)
    (boundaryOps.cyclic A B C)) =
    boundaryOps.ident (disjointUnion.obj (disjointUnion.obj A B) C)

namespace SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
  SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The cyclic map on three chosen simple representatives, obtained from
the restricted associator and the restricted swap. -/
def cyclicSector (i j k : sectors.Index) :
    symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k) ⟶ symmetricLaws.prod
      (symmetricLaws.pairObj sectors j k) (sectors.rep i) :=
  (symmetricLaws.assocSector sectors i j k).hom ≫
    (symmetricLaws.swapIso (repHSProjector cylinders sectors i) (symmetricLaws.pairHSProjector sectors j k)).hom

/-- The underlying family is the restriction of the geometric cyclic map. -/
theorem cyclicSector_val (i j k : sectors.Index) :
    (symmetricLaws.cyclicSector sectors i j k).val = fun A =>
      (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.cyclic (sectors.rep i).obj
        (sectors.rep j).obj (sectors.rep k).obj) A).comp
        ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A) := by
  have he := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.swap (sectors.rep i).obj (disjointUnion.obj (sectors.rep j).obj (sectors.rep k).obj))
    (boundaryOps.assoc (sectors.rep i).obj (sectors.rep j).obj (sectors.rep k).obj)
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction
      (boundaryOps.swap (sectors.rep i).obj (disjointUnion.obj (sectors.rep j).obj (sectors.rep k).obj)) A
      ((symmetricLaws.prod (sectors.rep i) (symmetricLaws.pairObj sectors j k)).projector A
        ((symmetricLaws.assocSector sectors i j k).hom.val A v)) =
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.cyclic (sectors.rep i).obj
      (sectors.rep j).obj (sectors.rep k).obj) A
      ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A v)
  rw [(symmetricLaws.assocSector sectors i j k).hom.property.2.1]
  exact DFunLike.congr_fun (congrFun he.symm A)
    ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A v)

theorem cyclicSector_apply (i j k : sectors.Index) (A : Obj)
    (v : bordisms.HSHom partitionFunction A (symmetricLaws.prod (symmetricLaws.pairObj sectors i j)
      (sectors.rep k)).obj) :
    (symmetricLaws.cyclicSector sectors i j k).val A v =
      symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.cyclic (sectors.rep i).obj
        (sectors.rep j).obj (sectors.rep k).obj) A
        ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A v) := by
  rw [symmetricLaws.cyclicSector_val]
  rfl

/-- The order-three law descends to the cyclic maps on the simple sectors. -/
theorem cyclicSector_three (hc : boundaryOps.CyclicLaw) (i j k : sectors.Index) :
    symmetricLaws.cyclicSector sectors i j k ≫ symmetricLaws.cyclicSector sectors j k i ≫
      symmetricLaws.cyclicSector sectors k i j =
      𝟙 (symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)) := by
  have he := congrArg
    (fun u : boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj)
      (sectors.rep k).obj)
      (disjointUnion.obj (disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj) (sectors.rep k).obj) =>
        symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u)
    (hc (sectors.rep i).obj (sectors.rep j).obj (sectors.rep k).obj)
  rw [symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts,
    symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts,
    symmetricLaws.ketBoundaryIsos.postFamily_ident partitionFunction symmetricLaws.posts] at he
  apply Subtype.ext
  funext A
  ext v
  change (symmetricLaws.cyclicSector sectors k i j).val A
      ((symmetricLaws.cyclicSector sectors j k i).val A ((symmetricLaws.cyclicSector sectors i j k).val A v)) =
    (symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A v
  erw [symmetricLaws.cyclicSector_apply sectors k i j, (symmetricLaws.cyclicSector sectors j k i).property.2.1,
    symmetricLaws.cyclicSector_apply sectors j k i, (symmetricLaws.cyclicSector sectors i j k).property.2.1,
    symmetricLaws.cyclicSector_apply sectors i j k]
  exact DFunLike.congr_fun (congrFun he A)
    ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector A v)

end SymmetricLaws
end Wormholes.TracePairingData.BoundaryOps
