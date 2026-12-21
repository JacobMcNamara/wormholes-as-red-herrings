module

public import Wormholes.BUFiniteTwistBar
public import Wormholes.BUBlockSign

/-!
# The twist θ on 𝒞_BU

On each μ-sector θ acts by its fermion parity. On 𝒞_BU^fd this is
the ratio of the two pivotal structures. Naturality determines the
extension to arbitrary direct sums of μ-sectors.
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

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws


variable (sectors₁ : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "signs" => (fun i => symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors₁.rep i)
  (sectors₁.minimal i))
local notation "signSq" => (fun i => symmetricLaws.parityOf_sq boundaryGeometry.twistLaws (sectors₁.minimal i))

def completedTwist (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶ X :=
  blockSign sectors₁ cylinders signs signSq X

theorem completedTwist_apply (i : sectors₁.Index) (f : sector sectors₁ i ⟶ X) :
    f ≫ completedTwist symmetricLaws boundaryGeometry sectors₁ X =
      symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors₁.rep i) (sectors₁.minimal i) • f :=
  blockSign_apply sectors₁ cylinders signs signSq i f

theorem completedTwist_natural (f : X ⟶ Y) :
    f ≫ completedTwist symmetricLaws boundaryGeometry sectors₁ Y = completedTwist symmetricLaws
      boundaryGeometry sectors₁ X ≫ f :=
  blockSign_natural sectors₁ cylinders signs signSq f

theorem completedTwist_square (X : CBU.{w} bordisms partitionFunction traceFolds) :
    completedTwist symmetricLaws boundaryGeometry sectors₁ X ≫ completedTwist symmetricLaws boundaryGeometry
      sectors₁ X = 𝟙 X :=
  blockSign_square sectors₁ cylinders signs signSq X

theorem completedTwist_self (X : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (completedTwist symmetricLaws boundaryGeometry sectors₁ X) = completedTwist symmetricLaws
      boundaryGeometry sectors₁ X :=
  blockSign_self sectors₁ cylinders signs signSq X

attribute [local irreducible] completedTwist finiteTwist

attribute [local semireducible] CBU.instCategory

private theorem rep_action (i : sectors₁.Index) :
    ∀ h : IsFiniteDimensional cylinders (sector.{w} sectors₁ i), finiteTwist symmetricLaws boundaryGeometry h =
      symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors₁.rep i) (sectors₁.minimal i) • 𝟙
        (sector.{w} sectors₁ i) := by
  rw [show sector.{w} sectors₁ i = ofProjector.{w} (sectors₁.rep i) from rfl]
  intro h
  rw [finiteTwist_sector symmetricLaws boundaryGeometry (sectors₁.rep i) (sectors₁.minimal i)]

attribute [local irreducible] CBU.instCategory

theorem completedTwist_finite (hx : IsFiniteDimensional cylinders X) :
    completedTwist symmetricLaws boundaryGeometry sectors₁ X = finiteTwist symmetricLaws boundaryGeometry
      hx := by
  apply sector_hom_ext sectors₁ cylinders
  intro i f
  rw [completedTwist_apply symmetricLaws boundaryGeometry sectors₁ i f,
    finiteTwist_natural symmetricLaws boundaryGeometry ((sector_simple sectors₁ cylinders i).finiteDimensional
      cylinders) hx f,
    rep_action symmetricLaws boundaryGeometry sectors₁ i ((sector_simple sectors₁ cylinders
      i).finiteDimensional cylinders), Linear.smul_comp, Category.id_comp]

theorem finite_source_ext (cylinders : bordisms.CylinderSemigroup) {f g : X ⟶ Y}
    (h : ∀ {V : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders V → ∀ v : V ⟶
      X, v ≫ f = v ≫ g) :
    f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  apply d.hom_ext
  intro i
  have he := h ((d.sector cylinders i).finiteDimensional cylinders)
  rw [he]

theorem completedTwist_unique (m : ∀ X : CBU.{w} bordisms partitionFunction traceFolds, X ⟶ X)
    (hn : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ Y), f ≫ m Y = m X ≫ f)
    (hf : ∀ {X : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X), m X =
      finiteTwist symmetricLaws boundaryGeometry hx)
    (X : CBU.{w} bordisms partitionFunction traceFolds) : m X = completedTwist symmetricLaws boundaryGeometry
      sectors₁ X := by
  apply finite_source_ext cylinders
  intro V hv v
  rw [hn v, completedTwist_natural, hf hv, completedTwist_finite symmetricLaws boundaryGeometry sectors₁ hv]

theorem completedTwist_independent (sectors₂ : SectorRepresentatives bordisms partitionFunction traceFolds)
    (X : CBU.{w} bordisms partitionFunction traceFolds) :
    completedTwist symmetricLaws boundaryGeometry sectors₂ X = completedTwist symmetricLaws boundaryGeometry
      sectors₁ X :=
  completedTwist_unique symmetricLaws boundaryGeometry sectors₁ (completedTwist symmetricLaws boundaryGeometry
    sectors₂)
    (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors₂ f) (fun h =>
      completedTwist_finite symmetricLaws boundaryGeometry sectors₂ h) X

private theorem twist_bar_test (hy : IsFiniteDimensional cylinders Y) (g : conjugateObj Y ⟶ conjugateObj X) :
    g ≫ conjugateMap (completedTwist symmetricLaws boundaryGeometry sectors₁ X) =
      completedTwist symmetricLaws boundaryGeometry sectors₁ (conjugateObj Y) ≫ g := by
  have he := congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws)
    (completedTwist_natural symmetricLaws boundaryGeometry sectors₁ (unbarMap symmetricLaws
      boundaryGeometry.unitorLaws g))
  rw [barMap_comp, barMap_comp, barMap_unbarMap, completedTwist_finite symmetricLaws boundaryGeometry sectors₁
    hy,
    finiteTwist_bar] at he
  rw [completedTwist_finite symmetricLaws boundaryGeometry sectors₁ (hy.bar symmetricLaws boundaryGeometry)]
  exact he

theorem completedTwist_bar (X : CBU.{w} bordisms partitionFunction traceFolds) :
    conjugateMap (completedTwist symmetricLaws boundaryGeometry sectors₁ X) = completedTwist symmetricLaws
      boundaryGeometry sectors₁ (conjugateObj X) := by
  apply finite_source_ext cylinders
  intro V hv f
  let g := dagger (daggerComparison V) ≫ f
  have h : daggerComparison V ≫ g = f := by
    unfold g
    rw [← Category.assoc, geometricBarSquare_unitary, Category.id_comp]
  have he := twist_bar_test symmetricLaws boundaryGeometry sectors₁ (hv.bar symmetricLaws boundaryGeometry) g
  rw [← completedTwist_natural symmetricLaws boundaryGeometry sectors₁ g] at he
  rw [← h, Category.assoc (daggerComparison V) g, Category.assoc (daggerComparison V) g, he]

end Wormholes.TracePairingData.CBU
