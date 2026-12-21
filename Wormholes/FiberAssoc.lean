module

public import Wormholes.FiberPath
public import Wormholes.GenStructuralPost
public import Wormholes.FiberInduction
public import Wormholes.FiberReassoc
public import Wormholes.TensoratorAssociativityTests

/-!
# Associativity on arbitrary completed state spaces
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
set_option maxHeartbeats 1400000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors unitorLaws twistLaws)
attribute [local irreducible] fiberPure SectorRepresentatives.fiberPost
set_option allowUnsafeReducibility true
attribute [local reducible] identityProjector TensorData.PartialComposition.tensorObj
local notation "post₀" => sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
local notation "π₀" => symmetricLaws.fiberPure sectors tensorators

include hT

theorem fiberPure_assoc_basisTensor {k : sectors.Index} {V : ProjectorImage bordisms partitionFunction
    traceFolds}
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (h : sectors.rep k ⟶ V) :
    post₀ (boundaryOps.assoc X.obj Y.obj V.obj)
      (π₀ (disjointUnion.obj X.obj Y.obj) V.obj (π₀ X.obj Y.obj (sectors.basisTensor cylinders a f)
        (sectors.basisTensor cylinders b g)) (sectors.basisTensor cylinders c h)) =
    π₀ X.obj (disjointUnion.obj Y.obj V.obj) (sectors.basisTensor cylinders a f)
      (π₀ Y.obj V.obj (sectors.basisTensor cylinders b g) (sectors.basisTensor cylinders c h)) := by
  let s := Finset.univ.image (symmetricLaws.leftLabel sectors i j k) ∪ Finset.univ.image
    (symmetricLaws.rightLabel sectors i j k)
  have hl : ∀ p : symmetricLaws.LeftPaths sectors i j k, symmetricLaws.leftLabel sectors i j k p ∈ s :=
    fun p => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  have hr : ∀ p : symmetricLaws.RightPaths sectors i j k, symmetricLaws.rightLabel sectors i j k p ∈ s :=
    fun p => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  have ha := (symmetricLaws.associates_iff sectors tensorators i j k).mpr
    (((symmetricLaws.mem_coherentTensorators_iff sectors unitorLaws twistLaws tensorators).mp hT).2.2.2 i j k)
  rw [symmetricLaws.fiberPure_pathL sectors tensorators a b c f g h s hl, symmetricLaws.fiberPure_pathR
    sectors tensorators a b c f g h s hr]
  erw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  erw [symmetricLaws.post_assoc_basisTensor sectors z f g h, ← Category.assoc, ha a b c m z]

theorem fiberPure_assoc (A B C : Obj) (x : sectors.extendedHilbert cylinders A)
    (y : sectors.extendedHilbert cylinders B) (z : sectors.extendedHilbert cylinders C) :
    post₀ (boundaryOps.assoc A B C) (π₀ (disjointUnion.obj A B) C (π₀ A B x y) z) =
      π₀ A (disjointUnion.obj B C) x (π₀ B C y z) := by
  induction x using sectors.fiber_induction cylinders with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero, zero_apply]
  | hadd x x' hx hx' => simp only [map_add, add_apply, hx, hx']
  | hsmul c x hx => simp only [map_smul, smul_apply, hx]
  | hbasic d =>
    induction y using sectors.fiber_induction cylinders with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp only [map_zero, zero_apply]
    | hadd y y' hy hy' => simp only [map_add, add_apply, hy, hy']
    | hsmul c y hy => simp only [map_smul, smul_apply, hy]
    | hbasic e =>
      induction z using sectors.fiber_induction cylinders with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp only [map_zero]
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hsmul c z hz => simp only [map_smul, hz]
      | hbasic l =>
        exact symmetricLaws.fiberPure_assoc_basisTensor sectors tensorators unitorLaws twistLaws
          hT d.2.1 e.2.1 l.2.1 d.2.2 e.2.2 l.2.2

theorem fiberPure_reassoc (A B C : Obj) (x : sectors.extendedHilbert cylinders A)
    (y : sectors.extendedHilbert cylinders B) (z : sectors.extendedHilbert cylinders C) :
    post₀ (boundaryOps.reassoc A B C) (π₀ A (disjointUnion.obj B C) x (π₀ B C y z)) =
      π₀ (disjointUnion.obj A B) C (π₀ A B x y) z := by
  apply (post₀ (boundaryOps.assoc A B C)).injective
  rw [symmetricLaws.fiberPost_assoc_reassoc, symmetricLaws.fiberPure_assoc sectors tensorators unitorLaws
    twistLaws hT]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
