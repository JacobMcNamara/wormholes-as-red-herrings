module

public import Wormholes.SplitPair
public import Wormholes.InsertionChangeOfObject

/-!
# Tensoring a complete orthogonal family with a leading system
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
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}
  {ι₀ : Type*} [Fintype ι₀] (A : ι₀ → TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)

namespace OrthonormalInsertions

variable (diagrams₂ : MorphismDiagrams X E x) (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k)
    (h : OrthonormalInsertions A k)

private theorem spectator_id {J V : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector)
    (v : V.HSProjector) :
    symmetricLaws.spectatorRef j k v (𝟙 _) = (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector
      v)).inv := by
  simp only [BoundaryOps.SymmetricLaws.spectatorRef, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.tensorHom_id, Category.comp_id]

private theorem spectator_dagger {J V : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (v : V.HSProjector) :
    imageDagger partitionFunction traceFolds (symmetricLaws.spectatorRef j k v (𝟙 _)) =
      (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector v)).hom := by
  rw [spectator_id k, symmetricLaws.assocIso_unitary, imageDagger_invol]

attribute [local irreducible] tensor eval kernelOfHom TensorInsertion.withPrefix

include h in
theorem withPrefix :
    OrthonormalInsertions (fun c => (A c).withPrefix k diagrams₂ hs) k := by
  let T' := fun a => Classical.choice (sectors.exists_resolution (Y a) (y a).ket (y a).eq)
  constructor
  · rintro T J j c d ⟨⟨i,a⟩,f,p⟩ ⟨⟨l,b⟩,g,q⟩
    rw [(A c).split_columns (A d) k j (symmetricLaws.prodHSProjector k j) (𝟙 _) diagrams₂ hs T T' a b f g p q,
      diagrams₂.split_kernel symmetricLaws diagrams₁ T T' j a b f g p q]
    by_cases hcd : c = d
    · rw [ite_eq_left hcd]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      unfold TensorInsertion.atSpectator
      rw [h.columns_of_unitary _ _ _ _ (by
        rw [spectator_dagger k, spectator_id k, Iso.inv_hom_id]), ite_eq_left hcd]
    · rw [ite_eq_right hcd]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      unfold TensorInsertion.atSpectator
      rw [h.columns_of_unitary _ _ _ _ (by
        rw [spectator_dagger k, spectator_id k, Iso.inv_hom_id]), ite_eq_right hcd]
  · rintro T J j ⟨⟨i,a⟩,f,p⟩ ⟨⟨l,b⟩,g,q⟩
    refine (Finset.sum_congr rfl fun c _ => (A c).split_rows k j (symmetricLaws.prodHSProjector k j)
      (𝟙 _) diagrams₂ hs T T' a b f g p q).trans ?_
    rw [diagrams₂.split_kernel symmetricLaws diagrams₁ T T' (symmetricLaws.prodHSProjector k j) a b f g p q,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold TensorInsertion.atSpectator
    exact h.rows_of_unitary T' _ _ _ (by
      rw [spectator_dagger k, spectator_id k, Iso.hom_inv_id]) _ _

end OrthonormalInsertions


end MorphismDiagrams
end Wormholes.TracePairingData
