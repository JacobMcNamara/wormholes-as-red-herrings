module

public import Wormholes.VonNeumannSectorAction
public import Wormholes.LpOperator

/-!
# The action of the regular double commutant on the boundary Hilbert sums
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

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

variable (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (hT : InBicommutant partitionFunction
  traceFolds leftFamily₁)

/-- Uniform boundedness over the source objects controls the entire Hilbert sum. -/
def fiberMap (hT : InBicommutant partitionFunction traceFolds leftFamily₁) :
    sectors.extendedHilbert cylinders A →L[ℂ] sectors.extendedHilbert cylinders B :=
  lpMap (fun d : sectors.SectorFiberIndex cylinders => sectors.hsSectorMap cylinders d.1 leftFamily₁ hT)
    (sectors.hsSectorMap_bound cylinders leftFamily₁ hT)

@[simp] theorem fiberMap_apply (x : sectors.extendedHilbert cylinders A) (d : sectors.SectorFiberIndex cylinders) :
    sectors.fiberMap cylinders leftFamily₁ hT x d = sectors.hsSectorMap cylinders d.1 leftFamily₁ hT (x d) := rfl

theorem fiberMap_norm_le {M : ℝ} (hm : 0 ≤ M) (hb : ∀ X, ‖leftFamily₁ X‖ ≤ M) :
    ‖sectors.fiberMap cylinders leftFamily₁ hT‖ ≤ M :=
  lpMap_norm_le _ _ hm (fun d => (sectors.hsSectorMap_norm_le cylinders d.1 leftFamily₁ hT).trans (hb _))

theorem fiberMap_single (d : sectors.SectorFiberIndex cylinders) (x : sectors.HSFromSector cylinders d.1 A) :
    sectors.fiberMap cylinders leftFamily₁ hT (lp.single 2 d x) =
      (lp.single 2 d (sectors.hsSectorMap cylinders d.1 leftFamily₁ hT x) : sectors.extendedHilbert cylinders
        B) :=
  lpMap_single (E := fun d : sectors.SectorFiberIndex cylinders => sectors.HSFromSector cylinders d.1 A)
    (targetSpaces := fun d : sectors.SectorFiberIndex cylinders => sectors.HSFromSector cylinders d.1 B)
    (fun d : sectors.SectorFiberIndex cylinders => sectors.hsSectorMap cylinders d.1 leftFamily₁ hT)
      (sectors.hsSectorMap_bound cylinders leftFamily₁ hT) d x

theorem fiberMap_comp (leftFamily₂ : bordisms.LeftFamily partitionFunction B C)
    (hV : InBicommutant partitionFunction traceFolds leftFamily₂) :
    sectors.fiberMap cylinders (fun X => (leftFamily₂ X).comp (leftFamily₁ X))
      (inBicommutant_comp partitionFunction traceFolds hT hV) =
      (sectors.fiberMap cylinders leftFamily₂ hV).comp (sectors.fiberMap cylinders leftFamily₁ hT) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem fiberMap_id (A : Obj) :
    sectors.fiberMap cylinders _ (inBicommutant_id partitionFunction traceFolds A) = ContinuousLinearMap.id ℂ
      (sectors.extendedHilbert cylinders A) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem fiberMap_smul (z : ℂ) :
    sectors.fiberMap cylinders (z • leftFamily₁) (inBicommutant_smul partitionFunction traceFolds z hT) =
      z • sectors.fiberMap cylinders leftFamily₁ hT := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem fiberMap_adjoint :
    (sectors.fiberMap cylinders leftFamily₁ hT).adjoint = sectors.fiberMap cylinders (leftFamilyAdjoint
      partitionFunction leftFamily₁)
      (inBicommutant_adjoint partitionFunction traceFolds hT) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  simp only [fiberMap, lpMap_adjoint, lpMap_apply, hsSectorMap_adjoint]

/-- On generators the new action is postcomposition of supported arrows. -/
theorem fiberMap_basisTensor (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) (g : X ⟶ Y) :
    sectors.fiberMap cylinders g.val g.property.1 (sectors.basisTensor cylinders a f) =
      sectors.basisTensor cylinders a (f ≫ g) := by
  rw [basisTensor, basisTensor, fiberMap_single, map_smul]
  rfl

end SectorRepresentatives
end Wormholes.TracePairingData
