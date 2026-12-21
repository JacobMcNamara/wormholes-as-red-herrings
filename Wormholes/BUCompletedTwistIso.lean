module

public import Wormholes.BUCompletedTwist
public import Wormholes.BUTensorSectorTest
public import Wormholes.BUFiniteTwistIso

/-!
# The monoidal parity involution on the completed category

Finite tensor compatibility determines the tensor equation on arbitrary
objects by separate normality. No dual of an infinite object is used.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 17500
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

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

attribute [local irreducible] completedTwist finiteTwist

theorem completedTwist_unit :
    completedTwist.{w} symmetricLaws boundaryGeometry sectors 𝕀 = 𝟙 𝕀 := by
  rw [completedTwist_finite symmetricLaws boundaryGeometry sectors ((tensorUnit_simple cylinders spatial
    partitionFunction traceFolds).finiteDimensional cylinders),
    finiteTwist_unit]

private theorem tensor_finite (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y) :
    completedTwist symmetricLaws boundaryGeometry sectors (X ⊠ Y) =
      (completedTwist symmetricLaws boundaryGeometry sectors X ⊠ₘ completedTwist symmetricLaws boundaryGeometry
        sectors Y) := by
  rw [completedTwist_finite symmetricLaws boundaryGeometry sectors (hx.tensor symmetricLaws boundaryGeometry
    hy), completedTwist_finite symmetricLaws boundaryGeometry sectors hx,
    completedTwist_finite symmetricLaws boundaryGeometry sectors hy, finiteTwist_tensor]

theorem completedTwist_tensor (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    completedTwist symmetricLaws boundaryGeometry sectors (X ⊠ Y) =
      (completedTwist symmetricLaws boundaryGeometry sectors X ⊠ₘ completedTwist symmetricLaws boundaryGeometry
        sectors Y) :=
  tensor_end_of_sectors symmetricLaws (completedTwist symmetricLaws boundaryGeometry sectors) (fun f =>
    completedTwist_natural symmetricLaws boundaryGeometry sectors f)
    (fun A B ha hb => tensor_finite symmetricLaws boundaryGeometry sectors ((sector_of_minimal cylinders A
      ha).finiteDimensional cylinders)
      ((sector_of_minimal cylinders B hb).finiteDimensional cylinders)) X Y

section

open MonoidalCategory

variable {K : Type*} [Category* K]
  (m : ∀ X : K, X ⟶ X)
  (ms : ∀ X : K, m X ≫ m X = 𝟙 X)
  (mn : ∀ {X Y : K} (f : X ⟶ Y), f ≫ m Y = m X ≫ f)

/-- The automorphism with a given natural involution in both directions. -/
def signIso : 𝟭 K ≅ 𝟭 K :=
  NatIso.ofComponents (fun X => ⟨m X, m X, ms X, ms X⟩) (fun f => mn f)

private theorem signIso_monoidal [MonoidalCategory K] (hu : m (𝟙_ K) = 𝟙 _)
    (ht : ∀ X Y, m (X ⊗ Y) = (m X ⊗ₘ m Y)) : (signIso m ms mn).hom.IsMonoidal := by
  constructor
  · change 𝟙 _ ≫ m (𝟙_ K) = 𝟙 _
    rw [Category.id_comp, hu]
  · intro X Y
    change 𝟙 _ ≫ m (X ⊗ Y) = (m X ⊗ₘ m Y) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ht]

end

def completedTwistIso : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ≅ 𝟭 (CBU.{w} bordisms
    partitionFunction traceFolds) :=
  signIso (completedTwist symmetricLaws boundaryGeometry sectors) (completedTwist_square symmetricLaws
    boundaryGeometry sectors)
    (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors f)

theorem completedTwistIso_monoidal :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    (completedTwistIso.{w} symmetricLaws boundaryGeometry sectors).hom.IsMonoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  exact signIso_monoidal (completedTwist symmetricLaws boundaryGeometry sectors)
    (completedTwist_square symmetricLaws boundaryGeometry sectors)
    (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors f)
      (completedTwist_unit symmetricLaws boundaryGeometry sectors)
    (completedTwist_tensor symmetricLaws boundaryGeometry sectors)

theorem completedTwistIso_restrict (A : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (completedTwistIso symmetricLaws boundaryGeometry sectors).hom.app A.obj =
      ((finiteTwistIso symmetricLaws boundaryGeometry).hom.app A).hom :=
  (completedTwist_finite symmetricLaws boundaryGeometry sectors A.property).trans (finiteTwistIso_hom
    symmetricLaws boundaryGeometry A).symm

end Wormholes.TracePairingData.CBU
