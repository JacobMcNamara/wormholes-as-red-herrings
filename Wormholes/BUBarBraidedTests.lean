module

public import Wormholes.BUBarTestSources
public import Wormholes.BUFiniteBarUnit

/-!
# From finite coherence tests to a braided strong monoidal conjugation

The comparison maps are unchanged when passing to all Hilbert sums and
projection images. The functor is the geometric bar on objects and arrows.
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)
local notation "εᵍ" => barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds

attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent

variable (d : (tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws).BarDiagrams
  (IsFiniteDimensional cylinders : CBU.{w} bordisms partitionFunction traceFolds → Prop)
    (barFunctor symmetricLaws boundaryGeometry.unitorLaws)
  (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds)
    (barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator (fun f g => h.monoidal f g)))

@[instance_reducible] def barBraidedFromTests :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Braided := by
  let _ := barFunctor_full.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
  exact (𝕋).barBraided 𝔍 𝔅 εᵍ Φ (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws)
    (fun hx => finite_bar_closed symmetricLaws boundaryGeometry hx)
      (finiteTensorTests symmetricLaws boundaryGeometry partitionFunction traceFolds) d

theorem barBraidedFromTests_ε :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    letI := barBraidedFromTests symmetricLaws boundaryGeometry h d
    Functor.LaxMonoidal.ε (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)) = (εᵍ).hom := by
  let _ := barFunctor_full.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
  exact (𝕋).barBraided_ε 𝔍 𝔅 εᵍ Φ (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws)
    (fun hx => finite_bar_closed symmetricLaws boundaryGeometry hx)
      (finiteTensorTests symmetricLaws boundaryGeometry partitionFunction traceFolds) d

theorem barBraidedFromTests_μ (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    letI := barBraidedFromTests symmetricLaws boundaryGeometry h d
    Functor.LaxMonoidal.μ 𝔅 X Y = (Φ X Y).hom := by
  let _ := barFunctor_full.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
  exact (𝕋).barBraided_μ 𝔍 𝔅 εᵍ Φ (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws)
    (fun hx => finite_bar_closed symmetricLaws boundaryGeometry hx)
      (finiteTensorTests symmetricLaws boundaryGeometry partitionFunction traceFolds) d X Y

end Wormholes.TracePairingData.CBU
