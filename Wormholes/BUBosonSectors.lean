module

public import Wormholes.BUCompletedBosonization

/-!
# The bosonization sign on actual sector inclusions

The surrounding objects may have arbitrary multiplicities and mixed
parity. The coefficient is negative precisely for two odd sectors.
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


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors

attribute [local irreducible] completedTwist finiteTwist

local notation "sᵇ" => bosonSwap symmetricLaws boundaryGeometry sectors
local notation "q[" i "]" => symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors.rep i)
  (sectors.minimal i)

private theorem oddPart_on_even (f : X' ⟶ X) (h : f ≫ θ X = f) :
    f ≫ oddPart θ X = 0 := by
  rw [comp_oddPart, h, sub_self, smul_zero]

private theorem oddPart_on_odd (f : X' ⟶ X) (h : f ≫ θ X = -f) :
    f ≫ oddPart θ X = f := by
  rw [comp_oddPart, h, sub_neg_eq_add, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

attribute [local irreducible] bosonSwap tensorSwap

private theorem exchange_inputs (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (f ⊠ₘ g) ≫ (sᵇ X Y).hom =
      ((f ⊠ₘ g) - (2 : ℂ) • ((f ≫ oddPart θ X) ⊠ₘ (g ≫ oddPart θ Y))) ≫
        (tensorSwap symmetricLaws X Y).hom := by
  rw [bosonSwap_hom, ← Category.assoc, Preadditive.comp_sub, Category.comp_id,
    Linear.comp_smul, ← tensorMap_comp]

theorem bosonSwap_on_even (f : X' ⟶ X) (g : Y' ⟶ Y)
    (h : f ≫ θ X = f ∨ g ≫ θ Y = g) :
    (f ⊠ₘ g) ≫ (sᵇ X Y).hom = (f ⊠ₘ g) ≫ (tensorSwap symmetricLaws X Y).hom := by
  rw [exchange_inputs]
  rcases h with h | h
  · rw [oddPart_on_even symmetricLaws boundaryGeometry sectors f h, tensorMap_zero_left, smul_zero, sub_zero]
  · rw [oddPart_on_even symmetricLaws boundaryGeometry sectors g h, tensorMap_zero_right, smul_zero, sub_zero]

theorem bosonSwap_on_odd (f : X' ⟶ X) (g : Y' ⟶ Y)
    (hf : f ≫ θ X = -f) (hg : g ≫ θ Y = -g) :
    (f ⊠ₘ g) ≫ (sᵇ X Y).hom = -((f ⊠ₘ g) ≫ (tensorSwap symmetricLaws X Y).hom) := by
  rw [exchange_inputs, oddPart_on_odd symmetricLaws boundaryGeometry sectors f hf,
    oddPart_on_odd symmetricLaws boundaryGeometry sectors g hg, two_smul,
    sub_add_eq_sub_sub, sub_self, zero_sub, Preadditive.neg_comp]

theorem bosonSwap_on_sectors (i j : sectors.Index) (f : sector sectors i ⟶ X) (g : sector sectors j ⟶ Y) :
    (f ⊠ₘ g) ≫ (sᵇ X Y).hom =
      (if q[i] = -1 ∧ q[j] = -1 then (-1 : ℂ) else 1) •
        ((f ⊠ₘ g) ≫ (tensorSwap symmetricLaws X Y).hom) := by
  have hf := completedTwist_apply symmetricLaws boundaryGeometry sectors i f
  have hg := completedTwist_apply symmetricLaws boundaryGeometry sectors j g
  by_cases h : q[i] = -1 ∧ q[j] = -1
  · rw [ite_eq_left h, neg_one_smul]
    apply bosonSwap_on_odd symmetricLaws boundaryGeometry sectors f g
    · rw [hf, h.1, neg_one_smul]
    · rw [hg, h.2, neg_one_smul]
  rw [ite_eq_right h, one_smul]
  apply bosonSwap_on_even symmetricLaws boundaryGeometry sectors f g
  rcases sq_eq_one_iff.mp (symmetricLaws.parityOf_sq boundaryGeometry.twistLaws (sectors.minimal i)) with hi | hi
  · left
    rw [hf, hi, one_smul]
  rcases sq_eq_one_iff.mp (symmetricLaws.parityOf_sq boundaryGeometry.twistLaws (sectors.minimal j)) with hj | hj
  · right
    rw [hg, hj, one_smul]
  exact (h ⟨hi, hj⟩).elim

end Wormholes.TracePairingData.CBU
