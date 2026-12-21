module

public import Wormholes.BUExtendedNested
public import Wormholes.FiberAssoc

/-!
# Associativity on objects ιA, ιB, ιC

Compare both composites in 𝒵(ι(A ⊔ (B ⊔ C))). The isomorphisms
of the monoidal functor ι reduce the equality to associativity of
the tensor product maps on (9.10) for the same choice of tensorators.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

variable (tensorators : symmetricLaws.TensoratorMatrices sectors) {A B C V : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensor tensorMap extendedPair extendedGrade extendedBoundary

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "ι[" X "]" => embedding.obj d[X]

local notation "j[" A "," B "]" => CategoryTheory.Iso.hom (embeddingTensor symmetricLaws d[A] d[B])
local notation "b[" A "," B "]" => HilbertPair.pure (π₀ ι[A] ι[B])

attribute [local irreducible] CBU.instCategory BUSum.instCategory embeddingTensor tensorAssoc

theorem extendedPair_boundary_assoc
    (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws) (A B C : Obj)
    (x : 𝒵obj (embedding.{w}.obj d[A])) (y : 𝒵obj (embedding.{w}.obj d[B]))
    (z : 𝒵obj (embedding.{w}.obj d[C])) :
    𝒵map (tensorAssoc symmetricLaws ι[A] ι[B] ι[C]).hom
      ((π₀ (ι[A] ⊠ ι[B]) ι[C]).pure (b[A,B] x y) z) =
    (π₀ ι[A] (ι[B] ⊠ ι[C])).pure x (b[B,C] y z) := by
  apply extendedMap_whisker_injective symmetricLaws sectors ι[A] (embeddingTensor symmetricLaws d[B] d[C])
  apply extendedMap_iso_injective sectors (embeddingTensor symmetricLaws d[A] d[disjointUnion.obj B C])
  apply (boundaryEquiv (disjointUnion.obj A (disjointUnion.obj B C))).injective
  let v : 𝒵obj ((ι[A] ⊠ ι[B]) ⊠ ι[C]) :=
    (π₀ (ι[A] ⊠ ι[B]) ι[C]).pure (b[A,B] x y) z
  have hh := extendedMap_hex.{w} sectors (cylinders := cylinders) (X := (ι[A] ⊠ ι[B]) ⊠ ι[C])
    (Y := ι[A] ⊠ ι[B] ⊠ ι[C]) (L := ι[A] ⊠ ι[disjointUnion.obj B C]) (M := ι[disjointUnion.obj A
      (disjointUnion.obj B C)])
    (X' := ι[disjointUnion.obj A B] ⊠ ι[C]) (Y' := ι[disjointUnion.obj (disjointUnion.obj A B) C])
    (tensorAssoc symmetricLaws ι[A] ι[B] ι[C]).hom (𝟙 ι[A] ⊠ₘ j[B,C]) j[A,disjointUnion.obj B C]
    (j[A,B] ⊠ₘ 𝟙 ι[C]) j[disjointUnion.obj A B,C]
    (embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (boundaryOps.assoc A B C)))
    (embeddingTensor_assoc.{w} symmetricLaws d[A] d[B] d[C])
    v
  refine (congrArg (boundaryEquiv (disjointUnion.obj A (disjointUnion.obj B C))) hh).trans ?_
  refine (extendedBoundary_post symmetricLaws sectors (boundaryOps.assoc A B C)
    (𝒵map j[disjointUnion.obj A B,C] (𝒵map (j[A,B] ⊠ₘ 𝟙 ι[C])
      v))).trans ?_
  refine (congrArg (sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue
    (boundaryOps.assoc A B C))
    (extendedPair_restrict_via symmetricLaws sectors tensorators (disjointUnion.obj A B) C j[A,B] (𝟙 ι[C])
      (b[A,B] x y) z)).trans ?_
  refine Eq.trans ?_ (extendedPair_restrict_via symmetricLaws sectors tensorators A (disjointUnion.obj B C)
    (𝟙 ι[A]) j[B,C]
    x (b[B,C] y z)).symm
  simp only [extendedMap_id_apply, extendedPair_restrict]
  exact symmetricLaws.fiberPure_assoc sectors tensorators boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws hT A B C (boundaryEquiv A x) (boundaryEquiv B y) (boundaryEquiv C z)

end Wormholes.TracePairingData.CBU
