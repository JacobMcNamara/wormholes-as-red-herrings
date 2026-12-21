module

public import Wormholes.BUCompletedTwistIso

/-!
# The categorical parity recovers geometric twisting on each boundary

Only the source of the test arrow comes from a minimal projection.
The target is an arbitrary boundary, with no finiteness or regularity
hypothesis on its identity operator.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 24000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue


variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "pᵍ" => symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds

private theorem post_sector {B : Obj} (ha : A.IsMinimal)
    (f : A ⟶ identityProjector partitionFunction traceFolds B) :
    f ≫ (intoIdempotentCompletion partitionFunction traceFolds).map (pᵍ (boundaryOps.twist B)) =
      symmetricLaws.parityOf boundaryGeometry.twistLaws A ha • f := by
  let a := A.hsProjector cylinders ha
  have hc := a.outKet_compose_ket cylinders f
  have hn := symmetricLaws.ketBoundaryIsos.postUnitary_twist_natural_compose partitionFunction traceFolds
    boundaryGeometry.twistLaws.natural
    (a.outKet f) a.ket
  rw [hc, symmetricLaws.parityOf_apply a boundaryGeometry.twistLaws ha, map_smul, hc] at hn
  apply a.outKet_injective
  exact hn

private theorem map_sign (g : B ⟶ B) (s : ℂ) (h : ∀ f : A ⟶ B, f ≫ g = s • f)
    (f : ofProjector.{w} A ⟶ ofProjector.{w} B) :
    f ≫ imageMap g = s • f := by
  obtain ⟨u, hu⟩ := (imageHomEquiv.{w} A B).surjective f
  change imageMap.{w} u = f at hu
  rw [← hu, ← imageMap_comp, h, imageMap_smul]

attribute [local irreducible] CBU.instCategory completedTwist

private theorem projection_test (b : B ⟶ B)
    (hb : ∀ A : ProjectorImage bordisms partitionFunction traceFolds, ∀ ha : A.IsMinimal, ∀ f : A ⟶ B,
      f ≫ b = symmetricLaws.parityOf boundaryGeometry.twistLaws A ha • f) :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors (ofProjector B) = imageMap b := by
  apply sector_hom_ext sectors cylinders
  intro i f
  rw [completedTwist_apply symmetricLaws boundaryGeometry sectors i f]
  have h := map_sign.{w} b _ (hb (sectors.rep i) (sectors.minimal i))
  revert f
  rw [show sector.{w} sectors i = ofProjector.{w} (sectors.rep i) from rfl]
  intro f
  rw [h]

theorem completedTwist_boundary (B : Obj) :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors (ofProjector (identityProjector partitionFunction
      traceFolds B)) =
      imageMap ((intoIdempotentCompletion partitionFunction traceFolds).map (pᵍ (boundaryOps.twist B))) :=
  projection_test symmetricLaws boundaryGeometry sectors _ (fun _ ha f =>
    post_sector symmetricLaws boundaryGeometry (B := B) ha f)

theorem completedTwist_embedding (B : Obj) :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors (embedding.obj (⟨B⟩ :
      CBUvN bordisms partitionFunction traceFolds)) =
      embedding.map (pᵍ (boundaryOps.twist B)) := by
  rw [← intoIdempotentCompletion_comp]
  exact completedTwist_boundary symmetricLaws boundaryGeometry sectors B

private theorem restrict (v : A ⟶ B) (w : B ⟶ A) (hv : v ≫ w = 𝟙 A)
    (b : B ⟶ B) (h : completedTwist.{w} symmetricLaws boundaryGeometry sectors (ofProjector B) = imageMap b) :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors (ofProjector A) = imageMap (v ≫ b ≫ w) := by
  rw [imageMap_comp, imageMap_comp, ← h, ← Category.assoc, completedTwist_natural symmetricLaws
    boundaryGeometry sectors,
    Category.assoc, ← imageMap_comp, hv, imageMap_id, Category.comp_id]

theorem completedTwist_image (A : ProjectorImage bordisms partitionFunction traceFolds) :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors (ofProjector A) =
      imageMap (imageι partitionFunction traceFolds A ≫
        (intoIdempotentCompletion partitionFunction traceFolds).map (pᵍ (boundaryOps.twist A.obj)) ≫
          imageπ partitionFunction traceFolds A) :=
  restrict symmetricLaws boundaryGeometry sectors _ _ (imageι_π partitionFunction traceFolds A) _
    (completedTwist_boundary symmetricLaws boundaryGeometry sectors A.obj)

end Wormholes.TracePairingData.CBU
