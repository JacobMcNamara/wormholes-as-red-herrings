module

public import Wormholes.BUDualizable
public import Wormholes.BUImageBalance

/-!
# Testing the finite twist on images of minimal projectors

The inclusions of the actual sector occurrences determine an endomorphism
of a represented projection. Each inclusion lifts to a supported arrow,
so the naturality of the geometric twist identifies its restriction with
the parity scalar on the corresponding simple object.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- A natural endomorphism on finite objects acting by the parity scalar
on each image of a minimal projector agrees with the twist on every represented image. -/
theorem finite_end_projection (symmetricLaws : boundaryOps.SymmetricLaws) (twistLaws : boundaryOps.TwistLaws)
    (m : ∀ {X : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders X → (X ⟶ X))
    (hm : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ Y), f ≫ m hy = m hx ≫ f)
    (h : ∀ (A : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal),
      m ((sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders) =
        symmetricLaws.parityOf twistLaws A ha • 𝟙 (ofProjector.{w} A))
    {B : ProjectorImage bordisms partitionFunction traceFolds} (b : B.HSProjector)
    (hb : IsFiniteDimensional cylinders (ofProjector.{w} B)) :
    m hb = imageMap (symmetricLaws.twistIso b twistLaws).hom := by
  obtain ⟨d⟩ := atomic cylinders (ofProjector.{w} B)
  apply d.hom_ext
  intro i
  rw [hm ((d.sector cylinders i).finiteDimensional cylinders) hb, h i.val.obj i.val.minimal]
  obtain ⟨f,hf⟩ := (imageHomEquiv.{w} i.val.obj B).surjective i.val.inclusion
  change imageMap.{w} f = i.val.inclusion at hf
  let a := i.val.obj.hsProjector cylinders i.val.minimal
  rw [← hf, ← imageMap_comp, symmetricLaws.twistIso_natural twistLaws a b,
    symmetricLaws.twistIso_scalar a twistLaws i.val.minimal, imageMap_comp, imageMap_smul, imageMap_id]

end Wormholes.TracePairingData.CBU
