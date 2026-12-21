module

public import Wormholes.BUFiniteResolution
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorGlue

/-!
# Testing arrows on tensor products of conjugate sectors

Tensor the two finite resolutions of the conjugate identities. The resulting
sum of range projections is the identity on the tensor product, so the
pairs of conjugate inclusions jointly determine every outgoing arrow.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {X Y W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Tensor products of the conjugate inclusions are jointly epimorphic. -/
theorem bar_tensor_ext (d : SectorResolution X) (e : SectorResolution Y)
    [Fintype d.occurrences] [Fintype e.occurrences]
    {f g : barObject symmetricLaws unitorLaws X ⊠ barObject symmetricLaws unitorLaws Y ⟶ W}
    (h : ∀ (i : d.occurrences) (j : e.occurrences),
      (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws j.val.inclusion) ≫ f =
        (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws j.val.inclusion) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← tensorMap_id,
    ← d.sum_bar_id symmetricLaws unitorLaws, ← e.sum_bar_id symmetricLaws unitorLaws, tensorMap_sum_left]
  simp only [tensorMap_sum_right, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tensorMap_comp, Category.assoc, Category.assoc, h i j]

end Wormholes.TracePairingData.CBU.SectorResolution
