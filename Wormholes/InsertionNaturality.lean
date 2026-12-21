module

public import Wormholes.InsertionOperators

/-!
# Naturality of letter operators

On generators insertion commutes with a change of reference. Removal acts
on test states by insertion, so its naturality follows by applying the same
identity to the adjoint reference arrow.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {J K O : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector)
  (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

theorem insertionOp_natural (f : J ⟶ O) (v : 𝓥 J) :
    A.insertionOp k o T (ρ f v) = ρ (symmetricLaws.tensorMap (𝟙 K) f) (A.insertionOp k j T v) := by
  suffices h : (A.insertionOp k o T).comp (ρ f) =
      (ρ (symmetricLaws.tensorMap (𝟙 K) f)).comp (A.insertionOp k j T) from
    DFunLike.congr_fun h v
  apply vec_ext
  intro p
  simp only [LinearMap.comp_apply, refOp_vec, insertionOp_vec, insertFactor,
    A.adjointPair_forward_reference k j o f p]

theorem insertionAdjoint_natural (f : J ⟶ O) (v : 𝓥 (symmetricLaws.prod K J)) :
    A.insertionAdjoint k o T (ρ (symmetricLaws.tensorMap (𝟙 K) f) v) = ρ f (A.insertionAdjoint k j T v) := by
  apply state_ext
  intro p
  have ht : symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds f) =
      imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 K) f) := by
    rw [BoundaryOps.SymmetricLaws.tensorMap, BoundaryOps.SymmetricLaws.tensorMap,
      symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom, imageDagger_id]
  have h := A.adjointPair_forward_reference k o j (imageDagger partitionFunction traceFolds f) p
  rw [diagrams.referencePair_dagger_forward, ht, diagrams.referencePair_dagger_forward] at h
  exact congrArg v.val h.symm

end Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion
