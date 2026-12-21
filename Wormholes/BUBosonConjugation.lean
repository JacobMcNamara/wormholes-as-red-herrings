module

public import Wormholes.BUCompletedBosonization
public import Wormholes.BUBosonBar
public import Wormholes.BUBarMonoidal

/-!
# Geometric conjugation preserves the bosonized symmetry

The functor, its unit and the ordered tensor comparison remain fixed.
Only the symmetry on source and target is the auxiliary one.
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

attribute [local irreducible] tensor barObject tensorMap dagger barMap

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors

attribute [local irreducible] completedTwist finiteTwist
variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)

attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent


attribute [local irreducible] bosonSwap tensorSwap

include b in
theorem bosonSwap_bar (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (Φ X Y).hom ≫ conjugateMap (bosonSwap symmetricLaws boundaryGeometry sectors X Y).hom =
      (bosonSwap symmetricLaws boundaryGeometry sectors (conjugateObj X) (conjugateObj Y)).hom ≫
        (Φ Y X).hom := by
  rw [bosonSwap_hom, bosonSwap_hom]
  exact (boson_bar_raw symmetricLaws boundaryGeometry sectors h b X Y).symm

section

open Functor.LaxMonoidal MonoidalCategory

@[instance_reducible] def braidedForSwap {K : Type*} [Category* K] [MonoidalCategory K]
    [SymmetricCategory K] (A : K ⥤ K) (M : A.Monoidal)
    (s : ∀ X Y : K, X ⊗ Y ≅ Y ⊗ X)
    (m : ∀ X Y : K, A.obj X ⊗ A.obj Y ≅ A.obj (X ⊗ Y))
    (hs : ∀ X Y : K, β_ X Y = s X Y)
    (hm : ∀ X Y : K, letI := M
                     μ A X Y = (m X Y).hom)
    (hc : ∀ X Y : K, (m X Y).hom ≫ A.map (s X Y).hom =
      (s (A.obj X) (A.obj Y)).hom ≫ (m Y X).hom) : A.Braided :=
  { toMonoidal := M
    braided := by
      intro X Y
      rw [hs, hs, hm, hm, hc] }

end

attribute [local irreducible] CBU.instCategory

@[instance_reducible] def bosonBarBraided :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Braided := by
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  letI := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
  exact braidedForSwap 𝔅 (geometricBarMonoidal symmetricLaws boundaryGeometry h b partitionFunction traceFolds)
    (bosonSwap symmetricLaws boundaryGeometry sectors) Φ (bosonSymmetric_braiding symmetricLaws
      boundaryGeometry sectors)
    (geometricBar_μ symmetricLaws boundaryGeometry h b) (bosonSwap_bar symmetricLaws boundaryGeometry sectors
      h b)

end Wormholes.TracePairingData.CBU
