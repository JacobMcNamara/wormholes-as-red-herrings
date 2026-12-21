module

public import Wormholes.BUPivotalStructures
public import Wormholes.BUSwappedCoevTranspose
public import Wormholes.BUEvAdjointParity

/-!
# The ratio of the two double-dual comparisons

The symmetric comparison uses the plain swap. The geometric comparison
uses the companion preparation. Their ratio acts on a simple projection
by precisely its geometric twist eigenvalue.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 20500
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws

open MonoidalCategory

private theorem cancel_swapped {K : Type*} [Category* K] [MonoidalCategory K]
    [SymmetricCategory K] {J : ObjectProperty K} [J.IsMonoidal]
    {A B : J.FullSubcategory} {V : K} (p : ExactPairing A B)
    (a : 𝟙_ K ⟶ A.obj ⊗ B.obj) (ha : p.coevaluation'.hom = a)
    (f g : A.obj ⟶ V)
    (h : (a ≫ (β_ A.obj B.obj).hom) ≫ (𝟙 B.obj ⊗ₘ f) =
      (a ≫ (β_ A.obj B.obj).hom) ≫ (𝟙 B.obj ⊗ₘ g)) : f = g := by
  subst a
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding B.obj A.obj] at h
  exact cancel_right_coev (@BraidedCategory.exactPairing_swap K _ _ _ _ _ (forgetPair p)) f g h

theorem swappedCoev_cancel (hx : IsFiniteDimensional cylinders X) (f g : X ⟶ Y)
    (h : swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ f) =
      swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ g)) : f = g := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  exact cancel_swapped (HasRightDual.exact (X := A)) _ (finite_right_coev symmetricLaws boundaryGeometry A) f g h

/-- The symmetric map on the underlying supported arrows. -/
def symmetricDouble (hx : IsFiniteDimensional cylinders X) : X ⟶ conjugateObj (conjugateObj X) :=
  (symmetricPivotal symmetricLaws boundaryGeometry (⟨X, hx⟩ : CBUfd.{w} cylinders partitionFunction
    traceFolds)).hom.hom

private theorem pivot_eq (hx : IsFiniteDimensional cylinders X) :
    (symmetricPivotal symmetricLaws boundaryGeometry (⟨X, hx⟩ : CBUfd.{w} cylinders partitionFunction
      traceFolds)).hom.hom =
      symmetricDouble symmetricLaws boundaryGeometry hx := rfl

private def Matches (hx : IsFiniteDimensional cylinders X) (f : X ⟶ conjugateObj (conjugateObj X)) : Prop :=
  (coev hx ≫ (tensorSwap symmetricLaws X (conjugateObj X)).hom) ≫ (𝟙 (conjugateObj X) ⊠ₘ f) =
    coev (hx.bar symmetricLaws boundaryGeometry)

private theorem matches_pivot (A : CBUfd.{w} cylinders partitionFunction traceFolds) (f : A.obj ⟶
    conjugateObj (conjugateObj A.obj))
    (h : (symmetricPivotal symmetricLaws boundaryGeometry A).hom.hom = f) :
      Matches symmetricLaws boundaryGeometry A.property f :=
  (symmetricPivotal_eq_iff symmetricLaws boundaryGeometry A f).mp h

private theorem matches_eq (hx : IsFiniteDimensional cylinders X) (f : X ⟶ conjugateObj (conjugateObj X))
    (h : Matches symmetricLaws boundaryGeometry hx f) :
    swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ f) =
      coev (hx.bar symmetricLaws boundaryGeometry) := h

private theorem matches_raw (hx : IsFiniteDimensional cylinders X)
    (f : X ⟶ conjugateObj (conjugateObj X)) (h : symmetricDouble symmetricLaws boundaryGeometry hx = f) :
      Matches symmetricLaws boundaryGeometry hx f :=
  matches_pivot symmetricLaws boundaryGeometry ⟨X, hx⟩ f ((pivot_eq symmetricLaws boundaryGeometry hx).trans h)

theorem symmetricDouble_coev (hx : IsFiniteDimensional cylinders X) :
    swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫
      (𝟙 _ ⊠ₘ symmetricDouble symmetricLaws boundaryGeometry hx) =
      coev (hx.bar symmetricLaws boundaryGeometry) :=
  matches_eq symmetricLaws boundaryGeometry hx (symmetricDouble symmetricLaws boundaryGeometry hx)
    (matches_raw symmetricLaws boundaryGeometry hx (symmetricDouble symmetricLaws boundaryGeometry hx) rfl)

theorem symmetricDouble_natural (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (f : X ⟶ Y) :
    f ≫ symmetricDouble symmetricLaws boundaryGeometry hy = symmetricDouble symmetricLaws boundaryGeometry hx ≫
      conjugateMap (conjugateMap f) :=
  swappedCoev_cancel symmetricLaws boundaryGeometry hx _ _ (swappedCoev_natural_double symmetricLaws
    boundaryGeometry hx hy _ _
    (symmetricDouble_coev symmetricLaws boundaryGeometry hx) (symmetricDouble_coev symmetricLaws
      boundaryGeometry hy) f)

private theorem symmetricDouble_of_sign (hx : IsFiniteDimensional cylinders X) (s : ℂ)
    (h : evAdjoint hx = s • swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx) :
    symmetricDouble symmetricLaws boundaryGeometry hx = s • daggerComparison X := by
  apply swappedCoev_cancel symmetricLaws boundaryGeometry hx
  rw [symmetricDouble_coev, ← finiteCoev_double symmetricLaws boundaryGeometry hx, h, tensorMap_smul_right,
    Linear.smul_comp,
    Linear.comp_smul]

attribute [local semireducible] CBU.instCategory

theorem finiteEvAdjoint_sector (a : A.HSProjector) (ha : A.IsMinimal)
    (hx : IsFiniteDimensional cylinders (ofProjector.{w} A)) :
    evAdjoint hx = symmetricLaws.parityOf boundaryGeometry.twistLaws A ha • swappedCoev symmetricLaws
      boundaryGeometry.unitorLaws hx := by
  rw [finiteEvAdjoint_geometric symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws a,
    swappedCoev,
    finiteCoev_geometric symmetricLaws boundaryGeometry.unitorLaws a]
  exact barEvAdjoint_parity symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws a ha

theorem symmetricDouble_sector (a : A.HSProjector) (ha : A.IsMinimal) :
    symmetricDouble.{w} symmetricLaws boundaryGeometry ((sector_of_minimal cylinders A ha).finiteDimensional
      cylinders) =
      symmetricLaws.parityOf boundaryGeometry.twistLaws A ha • daggerComparison (ofProjector.{w} A) :=
  symmetricDouble_of_sign symmetricLaws boundaryGeometry _ _ (finiteEvAdjoint_sector symmetricLaws
    boundaryGeometry a ha _)

/-- Compose the symmetric double identification with the inverse of
the geometric identification, which is the dagger comparison. -/
def finiteTwist (hx : IsFiniteDimensional cylinders X) : X ⟶ X :=
  symmetricDouble symmetricLaws boundaryGeometry hx ≫ dagger (daggerComparison X)

theorem finiteTwist_sector (A : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) :
    finiteTwist.{w} symmetricLaws boundaryGeometry ((sector_of_minimal cylinders A ha).finiteDimensional
      cylinders) =
      symmetricLaws.parityOf boundaryGeometry.twistLaws A ha • 𝟙 (ofProjector.{w} A) := by
  rw [finiteTwist, symmetricDouble_sector symmetricLaws boundaryGeometry (A.hsProjector cylinders ha) ha,
    Linear.smul_comp,
    geometricBarSquare_unitary]

theorem finiteTwist_natural (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (f : X ⟶ Y) : f ≫ finiteTwist symmetricLaws boundaryGeometry hy =
      finiteTwist symmetricLaws boundaryGeometry hx ≫ f := by
  have h := congrArg dagger (geometricBarSquare_natural symmetricLaws boundaryGeometry.unitorLaws (dagger f))
  rw [dagger_comp, dagger_comp, dagger_dagger, ← barMap_dagger, ← barMap_dagger, dagger_dagger] at h
  rw [finiteTwist, finiteTwist, ← Category.assoc, symmetricDouble_natural symmetricLaws boundaryGeometry hx hy,
    Category.assoc, ← h, Category.assoc]

end Wormholes.TracePairingData.CBU
