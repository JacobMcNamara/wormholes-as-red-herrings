module

public import Wormholes.InnerUnitPaths
public import Wormholes.OuterUnitPaths
public import Wormholes.NonunitTriples

/-!
# Associativity of all triples that include the unit

Only three geometric identities about the genuine empty boundary enter
the proof. After restriction to finite projections and transport to the
chosen unit representative they express exactly the equalities of paths
remaining after the intermediate unit coordinates have been summed.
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

namespace BoundaryOps

/-- Inserting an empty component at any of the three positions commutes
with changing parentheses. -/
structure Triangles (boundaryOps : BoundaryOps kets) : Prop where
  left : ∀ A B, boundaryOps.comp (boundaryOps.assoc spatial.empty A B) (boundaryOps.pair (boundaryOps.unitL A)
    (boundaryOps.ident B)) =
    boundaryOps.unitL (disjointUnion.obj A B)
  middle : ∀ A B, boundaryOps.comp (boundaryOps.assoc A spatial.empty B)
    (boundaryOps.pair (boundaryOps.unitR A) (boundaryOps.ident B)) =
    boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitL B)
  right : ∀ A B, boundaryOps.comp (boundaryOps.assoc A B spatial.empty)
    (boundaryOps.unitR (disjointUnion.obj A B)) =
    boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitR B)

namespace SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (ht : tensorators ∈ symmetricLaws.linearSolutions
    sectors unitorLaws twistLaws)

include tri ht

theorem associates_left_unit (i j : sectors.Index) : symmetricLaws.Associates sectors tensorators
    (sectors.unitIndex spatial) i j := by
  intro e a b m z
  rw [unitBasis_unique sectors e, symmetricLaws.pathL_left sectors tensorators unitorLaws twistLaws ht,
    symmetricLaws.pathR_left sectors tensorators unitorLaws twistLaws ht,
    Category.assoc]
  exact congrArg (fun f => symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ f)
    (symmetricLaws.leftInsert_tensor sectors unitorLaws tri.left (repHSProjector cylinders sectors i)
      (repHSProjector cylinders sectors j))

theorem associates_middle_unit (i j : sectors.Index) : symmetricLaws.Associates sectors tensorators i
    (sectors.unitIndex spatial) j := by
  intro a e b m z
  rw [unitBasis_unique sectors e, symmetricLaws.pathL_middle sectors tensorators unitorLaws twistLaws ht,
    symmetricLaws.pathR_middle sectors tensorators unitorLaws twistLaws ht,
    Category.assoc]
  exact congrArg (fun f => symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ f)
    (symmetricLaws.middleInsert_tensor sectors unitorLaws tri.middle (repHSProjector cylinders sectors i)
      (repHSProjector cylinders sectors j))

theorem associates_right_unit (i j : sectors.Index) : symmetricLaws.Associates sectors tensorators i j
    (sectors.unitIndex spatial) := by
  intro a b e m z
  rw [unitBasis_unique sectors e, symmetricLaws.pathL_right sectors tensorators unitorLaws twistLaws ht,
    symmetricLaws.pathR_right sectors tensorators unitorLaws twistLaws ht,
    Category.assoc]
  exact congrArg (fun f => symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ f)
    (symmetricLaws.rightInsert_tensor sectors unitorLaws tri.right (repHSProjector cylinders sectors i)
      (repHSProjector cylinders sectors j))

theorem associates_unit (i j k : sectors.Index)
    (h : i = sectors.unitIndex spatial ∨ j = sectors.unitIndex spatial ∨ k = sectors.unitIndex spatial) :
    symmetricLaws.Associates sectors tensorators i j k := by
  rcases h with rfl | rfl | rfl
  · exact symmetricLaws.associates_left_unit sectors unitorLaws twistLaws tri tensorators ht _ _
  · exact symmetricLaws.associates_middle_unit sectors unitorLaws twistLaws tri tensorators ht _ _
  · exact symmetricLaws.associates_right_unit sectors unitorLaws twistLaws tri tensorators ht _ _

omit ht in
theorem coherentTensorators_iff_finite_nonunit :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      symmetricLaws.FiniteNonunit sectors unitorLaws twistLaws :=
  symmetricLaws.coherentTensorators_iff_finite_nonunit_of_unit sectors unitorLaws twistLaws
    (symmetricLaws.associates_unit sectors unitorLaws twistLaws tri)

end SymmetricLaws
end BoundaryOps
end Wormholes.TracePairingData
