module

public import Wormholes.BUSectorOperators
public import Wormholes.BUTensorSectorTest

/-!
# Fusion Hilbert spaces and their orthogonal matrix coefficients

A vector in the fusion space for μ, ν, ρ is an arrow ρ → μ ⊗ ν.
Postcomposing with the tensor of two multiplicity vectors gives the
ρ-component of a pair of states. The kernel of this map factors into
three Hilbert pairings, and vanishes between distinct input labels.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "μ[" i "]" => sector sectors i

abbrev fusionSpace (i j k : sectors.Index) :=
  sectorHilbert sectors cylinders k (sector.{w} sectors i ⊠ sector sectors j)

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds} {i j i' j' k : sectors.Index}

/-- The map on the three factors in a single summand. -/
def fuse (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders j Y)
    (z : fusionSpace.{w} symmetricLaws sectors i j k) : sectorHilbert sectors cylinders k (X ⊠ Y) :=
  sectorMap sectors cylinders k (x ⊠ₘ y) z

attribute [local irreducible] tensor tensorMap

private theorem fuse_gram (x : μ[i] ⟶ X) (x' : μ[i'] ⟶ X) (y : μ[j] ⟶ Y) (y' : μ[j'] ⟶ Y)
    (z : μ[k] ⟶ μ[i] ⊠ μ[j]) (z' : μ[k] ⟶ μ[i'] ⊠ μ[j']) :
    sectorGram (sector_simple sectors cylinders k) (z ≫ (x ⊠ₘ y)) (z' ≫ (x' ⊠ₘ y')) • 𝟙 (sector.{w} sectors k) =
      z' ≫ ((x' ≫ dagger x) ⊠ₘ (y' ≫ dagger y)) ≫ dagger z := by
  rw [← sectorGram_spec, dagger_comp, ← tensorMap_dagger, tensorMap_comp]
  simp only [Category.assoc]

private theorem fuse_inner_aux (x x' : μ[i] ⟶ X) (y y' : μ[j] ⟶ Y)
    (z z' : μ[k] ⟶ μ[i] ⊠ μ[j]) :
    sectorGram (sector_simple sectors cylinders k) (z ≫ (x ⊠ₘ y)) (z' ≫ (x' ⊠ₘ y')) =
      sectorGram (sector_simple sectors cylinders i) x x' * sectorGram (sector_simple sectors cylinders j) y y' *
        sectorGram (sector_simple sectors cylinders k) z z' := by
  apply smul_left_injective ℂ (sector_simple.{w} sectors cylinders k).1
  refine (fuse_gram symmetricLaws sectors x x' y y' z z').trans ?_
  rw [sectorGram_spec (sector_simple sectors cylinders i), sectorGram_spec (sector_simple sectors cylinders j),
    tensorMap_smul_left, tensorMap_smul_right, tensorMap_id, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
    sectorGram_spec (sector_simple sectors cylinders k), smul_smul, smul_smul]

theorem fuse_inner (x x' : sectorHilbert sectors cylinders i X) (y y' : sectorHilbert sectors cylinders j Y)
    (z z' : fusionSpace.{w} symmetricLaws sectors i j k) :
    inner ℂ (fuse symmetricLaws sectors x y z) (fuse symmetricLaws sectors x' y' z') =
      inner ℂ x x' * inner ℂ y y' * inner ℂ z z' :=
  fuse_inner_aux symmetricLaws sectors (X := X) (Y := Y) (i := i) (j := j) (k := k) x x' y y' z z'

private theorem fuse_orthogonal_aux (h : (i,j) ≠ (i',j'))
    (x : μ[i] ⟶ X) (x' : μ[i'] ⟶ X) (y : μ[j] ⟶ Y) (y' : μ[j'] ⟶ Y)
    (z : μ[k] ⟶ μ[i] ⊠ μ[j]) (z' : μ[k] ⟶ μ[i'] ⊠ μ[j']) :
    sectorGram (sector_simple sectors cylinders k) (z ≫ (x ⊠ₘ y)) (z' ≫ (x' ⊠ₘ y')) = 0 := by
  apply smul_left_injective ℂ (sector_simple.{w} sectors cylinders k).1
  refine (fuse_gram symmetricLaws sectors x x' y y' z z').trans (Eq.trans ?_ (zero_smul ℂ _).symm)
  by_cases hi : i' = i
  · have hj : j' ≠ j := fun e => h (Prod.ext hi.symm e.symm)
    rw [sector_orthogonal sectors hj (y' ≫ dagger y), tensorMap_zero_right, Limits.zero_comp, Limits.comp_zero]
  · rw [sector_orthogonal sectors hi (x' ≫ dagger x), tensorMap_zero_left, Limits.zero_comp, Limits.comp_zero]

theorem fuse_orthogonal (h : (i,j) ≠ (i',j'))
    (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders j Y)
      (z : fusionSpace.{w} symmetricLaws sectors i j k)
    (x' : sectorHilbert sectors cylinders i' X) (y' : sectorHilbert sectors cylinders j' Y)
      (z' : fusionSpace.{w} symmetricLaws sectors i' j' k) :
    inner ℂ (fuse symmetricLaws sectors x y z) (fuse symmetricLaws sectors x' y' z') = 0 :=
  fuse_orthogonal_aux symmetricLaws sectors (X := X) (Y := Y) (k := k) h x x' y y' z z'

end Wormholes.TracePairingData.CBU
