module

public import Wormholes.BUAtomic
public import Wormholes.BUMatrixProduct
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorGlue

/-!
# Testing tensor compatibility on arbitrary objects

The weak-star sum of the sector projections acts as the identity.
Resolve the first tensor factor, then the second with each projection
on the first factor held fixed. Separate normality suffices even when
the occurrence sets are uncountable.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 44000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem comp_eq_of_weak_sum {X W : CBU.{w} bordisms partitionFunction traceFolds} {ι : Type*}
    {a : ι → (X ⟶ X)} {b : X ⟶ X}
    (hs : HasSum (fun i => weak (a i)) (weak b)) {f g : X ⟶ W}
    (h : ∀ i, a i ≫ f = a i ≫ g) : b ≫ f = b ≫ g := by
  have hf := hasSum_weak_comp (𝟙 X) f hs
  have hg := hasSum_weak_comp (𝟙 X) g hs
  simp only [Category.id_comp, h] at hf
  simp only [Category.id_comp] at hg
  simpa only [fromWeak_weak] using congrArg fromWeak (hf.unique hg)

/-- Tensor products of sector inclusions jointly determine every outgoing arrow. -/
theorem SectorResolution.tensor_ext_all {X Y W : CBU.{w} bordisms partitionFunction traceFolds}
    (d : SectorResolution X) (e : SectorResolution Y)
    {f g : X ⊠ Y ⟶ W}
    (h : ∀ (i : d.occurrences) (j : e.occurrences),
      (i.val.inclusion ⊠ₘ j.val.inclusion) ≫ f = (i.val.inclusion ⊠ₘ j.val.inclusion) ≫ g) : f = g := by
  have hs := hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 Y) d.normal
  rw [tensorMap_id] at hs
  rw [← Category.id_comp f, ← Category.id_comp g]
  refine comp_eq_of_weak_sum hs fun i => ?_
  have ht := hasSum_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue i.val.range e.normal
  refine comp_eq_of_weak_sum ht fun j => ?_
  rw [SectorIn.range, SectorIn.range, tensorMap_comp, Category.assoc, Category.assoc, h i j]

attribute [local irreducible] CBU.instCategory tensor tensorMap

private theorem tensor_joint_eq {X Y W : CBU.{w} bordisms partitionFunction traceFolds} {f g : X ⊠ Y ⟶ W}
    (h : ∀ A B : ProjectorImage bordisms partitionFunction traceFolds, A.IsMinimal → B.IsMinimal →
      ∀ (a : ofProjector.{w} A ⟶ X) (b : ofProjector.{w} B ⟶ Y),
        (a ⊠ₘ b) ≫ f = (a ⊠ₘ b) ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  apply d.tensor_ext_all symmetricLaws e
  intro i j
  have hh := h i.val.obj j.val.obj i.val.minimal j.val.minimal
  rw [hh]

/-- A natural endomorphism respects disjoint union if it does so on all
pairs of images of minimal projectors. -/
theorem tensor_end_of_sectors
    (m : ∀ X : CBU.{w} bordisms partitionFunction traceFolds, X ⟶ X)
    (hm : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ Y), f ≫ m Y = m X ≫ f)
    (h : ∀ A B : ProjectorImage bordisms partitionFunction traceFolds, A.IsMinimal → B.IsMinimal →
      m (ofProjector A ⊠ ofProjector B) = (m (ofProjector A) ⊠ₘ m (ofProjector B)))
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) : m (X ⊠ Y) = (m X ⊠ₘ m Y) := by
  apply tensor_joint_eq symmetricLaws
  intro A B ha hb a b
  rw [hm (a ⊠ₘ b), h A B ha hb, ← tensorMap_comp, ← tensorMap_comp, hm a, hm b]

end Wormholes.TracePairingData.CBU
