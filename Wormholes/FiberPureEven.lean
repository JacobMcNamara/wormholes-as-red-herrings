module

public import Wormholes.FiberPure
public import Wormholes.FiberParity
public import Wormholes.FiberInduction

/-!
# Parity of pure tensors

Every occurrence in a fusion resolution has the product of the two input
signs. Consequently the tensor product is even for any choice of unitary
tensorators, before imposing the coherence equations.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (twistLaws : boundaryOps.TwistLaws)
  {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

theorem fiberGrade_basic (A : Obj) (d : sectors.BasisTensorIndex cylinders A) :
    (symmetricLaws.fiberGrade sectors twistLaws A).parity (sectors.basic cylinders A d) =
      symmetricLaws.sign twistLaws sectors d.1 • sectors.basic cylinders A d :=
  symmetricLaws.fiberGrade_basisTensor sectors twistLaws d.2.1 d.2.2

theorem fiberGrade_fusionSummandVector (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y)
    (r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing i j) :
    (symmetricLaws.fiberGrade sectors twistLaws (disjointUnion.obj X.obj Y.obj)).parity
      (symmetricLaws.fusionSummandVector sectors f g r) =
      (symmetricLaws.sign twistLaws sectors i * symmetricLaws.sign twistLaws sectors j) •
        symmetricLaws.fusionSummandVector sectors f g r := by
  rw [← symmetricLaws.sign_fusion twistLaws sectors i j (symmetricLaws.resolution sectors i j) r.1]
  exact symmetricLaws.fiberGrade_basisTensor sectors twistLaws r.2 ((symmetricLaws.resolution sectors i
    j).incl r.1 ≫ symmetricLaws.tensorMap f g)

theorem fiberGrade_tensoratorOnBasis (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) :
    (symmetricLaws.fiberGrade sectors twistLaws (disjointUnion.obj X.obj Y.obj)).parity
      (symmetricLaws.tensoratorOnBasis sectors tensorators a b f g) =
      (symmetricLaws.sign twistLaws sectors i * symmetricLaws.sign twistLaws sectors j) •
        symmetricLaws.tensoratorOnBasis sectors tensorators a b f g := by
  unfold tensoratorOnBasis
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, symmetricLaws.fiberGrade_fusionSummandVector]
  exact smul_comm _ _ _

/-- Parity commutes with the continuous tensor product on all fibers. -/
theorem fiberPure_even (A B : Obj) (x : sectors.extendedHilbert cylinders A)
    (y : sectors.extendedHilbert cylinders B) :
    (symmetricLaws.fiberGrade sectors twistLaws (disjointUnion.obj A B)).parity (symmetricLaws.fiberPure
      sectors tensorators A B x y) =
      symmetricLaws.fiberPure sectors tensorators A B ((symmetricLaws.fiberGrade sectors twistLaws A).parity x)
        ((symmetricLaws.fiberGrade sectors twistLaws B).parity y) := by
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
      rw [symmetricLaws.fiberGrade_basic, symmetricLaws.fiberGrade_basic, map_smul (symmetricLaws.fiberPure
        sectors tensorators A B), smul_apply,
        map_smul, smul_smul, symmetricLaws.fiberPure_basic]
      exact symmetricLaws.fiberGrade_tensoratorOnBasis sectors tensorators twistLaws d.2.1 e.2.1 d.2.2 e.2.2

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
