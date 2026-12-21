module

public import Wormholes.BUBarBraidedTests
public import Wormholes.BUBarOpposite
public import Wormholes.BUBarDiagrams

/-!
# Strong symmetric monoidal conjugation of the full baby universe category

Both tensor orders have the original geometric comparison on boundaries.
The unit comes from the finite pairings. All Hilbert sums use the same
functor on objects and the same conjugate-linear map on morphisms.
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)

attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent

open Functor.LaxMonoidal

local notation "Φʳ" => barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry
  h.conjugateTensorAfterSwap
  (fun f g => h.conjugateTensorAfterSwap_natural f g)

variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

@[instance_reducible] def geometricBarBraided :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Braided :=
  barBraidedFromTests symmetricLaws boundaryGeometry h (barDiagrams_of_ketLaws symmetricLaws boundaryGeometry
    h b partitionFunction traceFolds)

@[instance_reducible] def geometricBarMonoidal :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Monoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  exact (geometricBarBraided.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds).toMonoidal

include b

theorem geometricBar_ε :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    ε (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)) = (barUnitIso symmetricLaws boundaryGeometry partitionFunction
      traceFolds).hom :=
  barBraidedFromTests_ε symmetricLaws boundaryGeometry h (barDiagrams_of_ketLaws symmetricLaws boundaryGeometry
    h b partitionFunction traceFolds)

variable {partitionFunction traceFolds}

theorem geometricBar_μ (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    μ 𝔅 X Y = (Φ X Y).hom :=
  barBraidedFromTests_μ symmetricLaws boundaryGeometry h (barDiagrams_of_ketLaws symmetricLaws boundaryGeometry
    h b partitionFunction traceFolds) X Y

theorem geometricBar_reversed_μ (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    (μ (𝔅 ⋙ mopFunctor _) X Y).unmop = (Φʳ X Y).hom :=
  (𝕋).comp_mopFunctor_μ_eq 𝔅 (geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds) X Y
    (geometricBar_μ symmetricLaws boundaryGeometry h b X Y)
    (barTensorIso_from_ordered symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry
      h.conjugationTensorator (fun f g => h.monoidal f g) X Y)

theorem geometricBar_reversed_ε (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      (partitionFunction := partitionFunction) (traceFolds := traceFolds)
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
    (ε (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds) ⋙ mopFunctor _)).unmop =
      (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom :=
  (𝕋).comp_mopFunctor_ε_eq 𝔅 (geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction
    traceFolds) (geometricBar_ε symmetricLaws boundaryGeometry h b partitionFunction traceFolds)

end Wormholes.TracePairingData.CBU
