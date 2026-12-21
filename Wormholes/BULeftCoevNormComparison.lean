module

public import Wormholes.BUCoevNormComparison

/-!
# Balance on the first tensor factor

In the mixed contraction the comparison and its inverse cancel
on the left. The balance condition determines the remaining
diagonal contraction using the coevaluation for the opposite pairing.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y Z I : CBU.{w} bordisms partitionFunction traceFolds}

private theorem eq_of_mixed_contraction {a b : I ⟶ X} {s : I ⟶ I}
    (ha : a ≫ dagger a = s) (hb : b ≫ dagger b = s) (hab : a ≫ dagger b = s) :
    a = b := by
  have hba : b ≫ dagger a = s := by
    rw [← ha]
    simpa only [dagger_comp, dagger_dagger] using congrArg dagger (hab.trans ha.symm)
  have hd : dagger (a - b) = dagger a - dagger b := map_sub (daggerEquiv I X) a b
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← cstar_identity, hd]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, ha, hb, hab, hba, sub_self, norm_zero]

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- The comparison and its inverse adjoint have the same action on the left leg. -/
theorem leftCoev_norm_compare (c : I ⟶ Y ⊠ X) (b : I ⟶ X ⊠ Y) (e : Y ≅ Z)
    (hbal : ∀ g : Y ⟶ Y, c ≫ (g ⊠ₘ 𝟙 X) ≫ dagger c = b ≫ (𝟙 X ⊠ₘ g) ≫ dagger b)
    (hc : (c ≫ (e.hom ⊠ₘ 𝟙 X)) ≫ dagger (c ≫ (e.hom ⊠ₘ 𝟙 X)) = c ≫ dagger c)
    (hb : (b ≫ (𝟙 X ⊠ₘ dagger e.inv)) ≫ dagger (b ≫ (𝟙 X ⊠ₘ dagger e.inv)) =
      c ≫ dagger c) :
    c ≫ (e.hom ⊠ₘ 𝟙 X) = c ≫ (dagger e.inv ⊠ₘ 𝟙 X) := by
  have hpair (f g : Y ⟶ Z) :
      (c ≫ (f ⊠ₘ 𝟙 X)) ≫ dagger (c ≫ (g ⊠ₘ 𝟙 X)) =
        c ≫ ((f ≫ dagger g) ⊠ₘ 𝟙 X) ≫ dagger c := by
    rw [dagger_comp, ← tensorMap_dagger, dagger_id, Category.assoc,
      ← Category.assoc (f ⊠ₘ 𝟙 X), ← tensorMap_comp, Category.id_comp]
  refine eq_of_mixed_contraction hc ?_ ?_
  · rw [hpair, hbal]
    rw [dagger_comp, ← tensorMap_dagger, dagger_id, Category.assoc,
      ← Category.assoc (𝟙 X ⊠ₘ dagger e.inv), ← tensorMap_comp, Category.id_comp] at hb
    exact hb
  · rw [hpair, dagger_dagger, Iso.hom_inv_id, tensorMap_id, Category.id_comp]

end Wormholes.TracePairingData.CBU
