module

public import Wormholes.BURepresentation
public import Wormholes.OperatorPredual

/-!
# The canonical matrix-coefficient predual of each baby universe hom space

The span in the operator-space dual is closed in norm. Evaluation on this
Banach space is an isometric isomorphism, since the Riesz reconstruction
satisfies every right-commutation and support equation.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace
open Wormholes.OperatorPredual

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (X Y : CBU.{w} bordisms partitionFunction traceFolds)

/-- The range of the corner representation inside bounded operator families. -/
def operatorSpace : Submodule ℂ (Family X.ambient.overlapSpace Y.ambient.overlapSpace) := matrices X Y

/-- The coefficient predual with its norm topology. -/
def Predual : Type _ := ↥(space (operatorSpace X Y))

instance predualGroup : NormedAddCommGroup (Predual X Y) :=
  normedSpaceGroup (operatorSpace X Y)

instance predualSpace : NormedSpace ℂ (Predual X Y) :=
  normedSpaceComplex (operatorSpace X Y)

instance complete_predual : CompleteSpace (Predual X Y) :=
  spaceComplete (operatorSpace X Y)

theorem reconstruct_mem (φ : StrongDual ℂ (Predual X Y)) :
    reconstruct (operatorSpace X Y) φ ∈ operatorSpace X Y := by
  refine reconstruct_mem_of_coefficients (operatorSpace X Y) φ ?_
  intro T h
  refine mem_matrices_of_coefficients (X := X) (Y := Y) T ?_
  intro A B x y z v he
  apply h A B x y z v
  intro f
  obtain ⟨g, hg⟩ := (show f.val ∈ matrices X Y from f.property)
  change represent X Y g = f.val at hg
  change inner ℂ y ((show BUSum.Family X.ambient Y.ambient from f.val) A x) =
    inner ℂ v ((show BUSum.Family X.ambient Y.ambient from f.val) B z)
  rw [← hg]
  exact he g

/-- Every functional on the predual comes from a unique arrow of the same norm. -/
def homDual : (X ⟶ Y) ≃ₗᵢ[ℂ] StrongDual ℂ (Predual X Y) :=
  let L : (X ⟶ Y) ≃ₗᵢ[ℂ] matrices X Y := matrixEquiv X Y
  let R : (matrices X Y) ≃ₗᵢ[ℂ] StrongDual ℂ (Predual X Y) :=
    dualEquiv (operatorSpace X Y) (reconstruct_mem X Y)
  L.trans R

theorem homDual_apply (f : X ⟶ Y) (A : Obj) (x : X.ambient.overlapSpace A) (y : Y.ambient.overlapSpace A) :
    homDual X Y f (matrixCoeff (operatorSpace X Y) A x y) =
      inner ℂ y (f.val.val A x) := rfl

end Wormholes.TracePairingData.CBU
