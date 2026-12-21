module

public import Wormholes.InsertionOperatorIdentities

/-!
# Exchange of a removal with insertion or another removal
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {I J K O V : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  {α β : Type*} [Fintype α] [Fintype β]
  {A : α → TensorInsertion symmetricLaws sectors K diagrams} {k : K.HSProjector}
  {D' : β → TensorInsertion symmetricLaws sectors I diagrams} {i : I.HSProjector}
  (h : OrthonormalInsertions A k) (g : OrthonormalInsertions D' i) (j : J.HSProjector)
  (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

namespace OrthonormalInsertions
variable {e : ℂ}

include h in
theorem put_cross_take (C : TensorInsertion symmetricLaws sectors V diagrams) (w : V.HSProjector)
    (hx : ∀ c, C.Exchanges w (A c) k e) (a : α) (v : 𝓥 (symmetricLaws.prod K J)) :
    (A a).insertionAdjoint k (symmetricLaws.prodHSProjector w j) T
      (ρ (symmetricLaws.headSwap w k j).hom (C.insertionOp w (symmetricLaws.prodHSProjector k j) T v)) =
    e • C.insertionOp w j T ((A a).insertionAdjoint k j T v) := by
  rw [← h.put_take j T v]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [C.insertionOp_exchange w j T (A c) k (hx c), map_smul, h.take_insertFactor, h.take_insertFactor]
  split <;> simp

include h g in
theorem take_cross_take (hx : ∀ a b, (A a).Exchanges k (D' b) i e) (a : α) (b : β)
    (v : 𝓥 (symmetricLaws.prod K (symmetricLaws.prod I J))) :
    (A a).insertionAdjoint k j T ((D' b).insertionAdjoint i (symmetricLaws.prodHSProjector k j) T
      (ρ (symmetricLaws.headSwap k i j).hom v)) =
    e • (D' b).insertionAdjoint i j T ((A a).insertionAdjoint k (symmetricLaws.prodHSProjector i j) T v) := by
  rw [← h.put_take (symmetricLaws.prodHSProjector i j) T v]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [g.put_cross_take j T (A c) k (hx c), map_smul, h.take_insertFactor, h.take_insertFactor]
  split <;> simp

end OrthonormalInsertions

end MorphismDiagrams
end Wormholes.TracePairingData
