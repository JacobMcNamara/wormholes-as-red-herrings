module

public import Wormholes.BUFiniteTwistLaws

/-!
# The finite twist commutes with conjugation

Naturality at the coevaluation and monoidality show that twisting both legs
fixes the preparation. The involution law transfers the twist from
one leg to the other. The coevaluation slide then identifies the second twist
with the conjugate of the first.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 40000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap
  finiteCoev finiteTwist

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws

private theorem cancel_pair_coev {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] {A B : J.FullSubcategory} {V : K}
    (p : ExactPairing A B) (a : 𝟙_ K ⟶ A.obj ⊗ B.obj) (ha : p.coevaluation'.hom = a)
    (f g : B.obj ⟶ V) (h : a ≫ (𝟙 A.obj ⊗ₘ f) = a ≫ (𝟙 A.obj ⊗ₘ g)) : f = g := by
  subst a
  exact cancel_right_coev (forgetPair p) f g h

/-- The second leg of the finite coevaluation detects all outgoing arrows. -/
theorem finiteCoev_cancel (hx : IsFiniteDimensional cylinders X) (f g : conjugateObj X ⟶ Y)
    (h : coev hx ≫ (𝟙 X ⊠ₘ f) = coev hx ≫ (𝟙 X ⊠ₘ g)) : f = g := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  exact cancel_pair_coev (HasRightDual.exact (X := A)) _ (finite_right_coev symmetricLaws boundaryGeometry
    A) f g h

theorem finiteTwist_coev (hx : IsFiniteDimensional cylinders X) :
    coev hx ≫ (finiteTwist symmetricLaws boundaryGeometry hx ⊠ₘ finiteTwist symmetricLaws boundaryGeometry
      (hx.bar symmetricLaws boundaryGeometry)) = coev hx := by
  have h := finiteTwist_natural symmetricLaws boundaryGeometry ((tensorUnit_simple.{w} cylinders spatial
    partitionFunction traceFolds).finiteDimensional cylinders)
    (hx.tensor symmetricLaws boundaryGeometry (hx.bar symmetricLaws boundaryGeometry)) (coev hx)
  rw [finiteTwist_tensor, finiteTwist_unit, Category.id_comp] at h
  exact h

theorem finiteTwist_bar (hx : IsFiniteDimensional cylinders X) :
    conjugateMap (finiteTwist symmetricLaws boundaryGeometry hx) = finiteTwist symmetricLaws boundaryGeometry
      (hx.bar symmetricLaws boundaryGeometry) := by
  apply finiteCoev_cancel symmetricLaws boundaryGeometry hx
  have hs := finiteCoev_slide symmetricLaws boundaryGeometry.unitorLaws hx hx (finiteTwist symmetricLaws
    boundaryGeometry hx)
  rw [finiteTwist_self] at hs
  rw [← hs]
  calc
    _ = (coev hx ≫ (finiteTwist symmetricLaws boundaryGeometry hx ⊠ₘ finiteTwist symmetricLaws boundaryGeometry
      (hx.bar symmetricLaws boundaryGeometry))) ≫
        (finiteTwist symmetricLaws boundaryGeometry hx ⊠ₘ 𝟙 _) := by rw [finiteTwist_coev]
    _ = _ := by rw [Category.assoc, ← tensorMap_comp, finiteTwist_square, Category.comp_id]

end Wormholes.TracePairingData.CBU
