module

public import Wormholes.FiberAction
public import Wormholes.FiberPure
public import Wormholes.FiberInduction
public import Wormholes.FiberPost
public import Wormholes.TensorGenNatural

/-!
# Tensor naturality for regular multipliers, bordisms and boundary identifications
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

variable {A B C E : Obj}

theorem fiberPure_map (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E)
    (hu : InBicommutant partitionFunction traceFolds leftFamily₁) (hv : InBicommutant partitionFunction
      traceFolds leftFamily₂)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders C) :
    sectors.fiberMap cylinders _ (symmetricLaws.ketBoundaryIsos.partialComposition.product_inBicommutant
      partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing hu hv)
      (symmetricLaws.fiberPure sectors tensorators A C x y) =
    symmetricLaws.fiberPure sectors tensorators B E (sectors.fiberMap cylinders leftFamily₁ hu x)
      (sectors.fiberMap cylinders leftFamily₂ hv y) := by
  induction x using sectors.fiber_induction cylinders with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero, zero_apply]
  | hadd x z hx hz => simp only [map_add, add_apply, hx, hz]
  | hsmul c x hx => simp only [map_smul, smul_apply, hx]
  | hbasic d =>
    induction y using sectors.fiber_induction cylinders with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp only [map_zero]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul c y hy => simp only [map_smul, hy]
    | hbasic e =>
      obtain ⟨d',e',hd,he,h⟩ := symmetricLaws.tensorBasic_natural sectors tensorators leftFamily₁ leftFamily₂
        hu hv d e
      rw [hd, he, symmetricLaws.fiberPure_basic, symmetricLaws.fiberPure_basic]
      exact h

private theorem fiberMap_congr {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A B}
    {hu : InBicommutant partitionFunction traceFolds leftFamily₁} {hv : InBicommutant partitionFunction
      traceFolds leftFamily₂} (h : leftFamily₁ = leftFamily₂) :
    sectors.fiberMap cylinders leftFamily₁ hu = sectors.fiberMap cylinders leftFamily₂ hv := by
  subst leftFamily₂
  rfl

theorem fiberPure_natural (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders C) :
    sectors.fiberOp cylinders (disjointUnion.pair f g) (symmetricLaws.fiberPure sectors tensorators A C x y) =
    symmetricLaws.fiberPure sectors tensorators B E (sectors.fiberOp cylinders f x)
      (sectors.fiberOp cylinders g y) := by
  unfold SectorRepresentatives.fiberOp
  rw [← symmetricLaws.fiberPure_map]
  exact DFunLike.congr_fun (fiberMap_congr sectors
    (symmetricLaws.ketBoundaryIsos.partialComposition.product_ket partitionFunction traceFolds
      symmetricLaws.coherent.gluing f g).symm) _

theorem fiberPure_pair (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders C) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.pair u v)
      (symmetricLaws.fiberPure sectors tensorators A C x y) =
    symmetricLaws.fiberPure sectors tensorators B E (sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos
      symmetricLaws.glue u x)
      (sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue v y) := by
  rw [sectors.fiberPost_apply, sectors.fiberPost_apply, sectors.fiberPost_apply, ← symmetricLaws.fiberPure_map]
  exact DFunLike.congr_fun (fiberMap_congr sectors
    (symmetricLaws.ketBoundaryIsos.postFamily_pair partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts symmetricLaws.coherent u v)) _

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
