module

public import Wormholes.BUBarDiagrams
public import Wormholes.BUBarUnitUnique

/-!
# Uniqueness of the extension from the finite pairings

Fix the geometric conjugation functor. A natural tensor comparison that
passes the finite coherence tests and agrees with the finite pairings
has both the geometric tensor comparison and the prescribed unit.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 21000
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

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)
local notation "εᵍ" => barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds

attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent

include b

theorem geometricBarComparisons_unique
    (u : tensorUnit.{w} spatial partitionFunction traceFolds ≅ conjugateObj 𝕀)
    (m : ∀ X Y : CBU.{w} bordisms partitionFunction traceFolds, conjugateObj X ⊠ conjugateObj Y ≅ conjugateObj
      (X ⊠ Y))
    (d : (𝕋).BarDiagrams 𝔍 𝔅 u m)
    (hcmp : ∀ X Y : CBUfd.{w} cylinders partitionFunction traceFolds,
      letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
        finiteMonoidal symmetricLaws boundaryGeometry
      letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds)
      (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) X Y).hom = (m X.obj Y.obj).hom) :
    u = εᵍ ∧ m = Φ := by
  let _ := barFunctor_full.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
  have hx : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds}, 𝔍 X → 𝔍 Y → (m X Y).hom = (Φ X Y).hom :=
    fun {X Y} a c => (hcmp ⟨X, a⟩ ⟨Y, c⟩).symm.trans
      (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b ⟨X, a⟩ ⟨Y, c⟩)
  have h₀ := (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).finiteDimensional cylinders
  have e := barDiagrams_of_ketLaws.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
  exact ⟨(𝕋).bar_unit_unique_of_one 𝔍 𝔅 m Φ d e h₀ (hx h₀ h₀),
    (𝕋).bar_tensor_unique 𝔍 𝔅 m Φ (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws)
      (fun ha => finite_bar_closed symmetricLaws boundaryGeometry ha)
        (finiteTensorTests symmetricLaws boundaryGeometry partitionFunction traceFolds) d e hx⟩

/-- The tensor product isomorphism on the completion is independent
of the choices satisfying the identity for |N ⊔ M⟩_Bord. -/
theorem geometricBarTensor_independent
    (h' : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b' : h'.KetLaws)
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    barTensorIso symmetricLaws boundaryGeometry.unitorLaws h'.conjugationTensorator (fun f g =>
      h'.monoidal f g) X Y = Φ X Y :=
  congrFun (congrFun (geometricBarComparisons_unique symmetricLaws boundaryGeometry h b _ _
    (barDiagrams_of_ketLaws symmetricLaws boundaryGeometry h' b' partitionFunction traceFolds)
    (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h' b')).2 X) Y

end Wormholes.TracePairingData.CBU
