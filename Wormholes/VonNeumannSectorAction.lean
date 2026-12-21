module

public import Wormholes.ExtendedHilbertSpace

/-!
# The action of the double commutant on ℋ_A^μ

Morphisms of the double commutant commute with right multiplication by
P. Their action therefore restricts to the space zP = z and respects †.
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

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

variable (i : sectors.Index) (leftFamily : bordisms.LeftFamily partitionFunction A B)
  (hT : InBicommutant partitionFunction traceFolds leftFamily)

include hT in
theorem preserves_HSFromSector (x : sectors.HSFromSector cylinders i A) :
    leftFamily (sectors.rep i).obj x.val ∈ projSpace (regularR partitionFunction traceFolds (repHSProjector
      cylinders sectors i).ket B) := by
  rw [mem_projSpace, ← rightLinear_of_inBicommutant partitionFunction traceFolds hT (repHSProjector cylinders
    sectors i).ket x.val,
    projSpace_fixed]

/-- Restrict the morphism to the Hilbert–Schmidt subspace zP = z. -/
def hsSectorMap (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    sectors.HSFromSector cylinders i A →L[ℂ] sectors.HSFromSector cylinders i B :=
  ((leftFamily (sectors.rep i).obj).comp (projInclusion _)).codRestrict _ (sectors.preserves_HSFromSector
    cylinders i leftFamily hT)

@[simp] theorem hsSectorMap_val (x : sectors.HSFromSector cylinders i A) :
    (sectors.hsSectorMap cylinders i leftFamily hT x).val = leftFamily (sectors.rep i).obj x.val := rfl

theorem hsSectorMap_norm_le : ‖sectors.hsSectorMap cylinders i leftFamily hT‖ ≤
    ‖leftFamily (sectors.rep i).obj‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => (leftFamily _).le_opNorm x.val)

theorem hsSectorMap_bound :
    ∃ M : ℝ, ∀ d : sectors.SectorFiberIndex cylinders, ‖sectors.hsSectorMap cylinders d.1 leftFamily hT‖ ≤
      M := by
  obtain ⟨M,hM⟩ := hT.1
  exact ⟨M,fun d => (sectors.hsSectorMap_norm_le cylinders d.1 leftFamily hT).trans (hM _)⟩

theorem hsSectorMap_adjoint :
    (sectors.hsSectorMap cylinders i leftFamily hT).adjoint =
    sectors.hsSectorMap cylinders i (leftFamilyAdjoint partitionFunction leftFamily)
      (inBicommutant_adjoint partitionFunction traceFolds hT) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (ContinuousLinearMap.adjoint_inner_left (leftFamily (sectors.rep i).obj) y.val x.val).symm

end SectorRepresentatives
end Wormholes.TracePairingData
