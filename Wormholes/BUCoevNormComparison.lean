module

public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUCornerNorm

/-!
# Comparing balanced coevaluations

Balance transfers the second diagonal contraction to the first coevaluation.
The mixed contraction reduces to the original one by the inverse identity.
The C*-identity therefore gives zero norm for the difference of the two
transported coevaluations.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y Z I : CBU.{w} bordisms partitionFunction traceFolds}

private theorem eq_of_contractions {a b : I ⟶ X} {s : I ⟶ I}
    (ha : a ≫ dagger a = s) (hb : b ≫ dagger b = s) (hab : a ≫ dagger b = s) :
    a = b := by
  have hba : b ≫ dagger a = s := by
    rw [← ha]
    simpa only [dagger_comp, dagger_dagger] using congrArg dagger (hab.trans ha.symm)
  have hd : dagger (a - b) = dagger a - dagger b := map_sub (daggerEquiv I X) a b
  have hz : (a - b) ≫ dagger (a - b) = 0 := by
    simp only [hd, Preadditive.comp_sub, Preadditive.sub_comp, ha, hb, hab, hba, sub_self]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← cstar_identity, hz, norm_zero]

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Equality in the balanced comparison forces the two actions on the coevaluation
to agree. No unitarity assumption on the comparison is needed. -/
theorem coev_norm_compare (c : I ⟶ X ⊠ Y) (b : I ⟶ Y ⊠ X) (e : Y ≅ Z)
    (hbal : ∀ g : Y ⟶ Y, c ≫ (𝟙 X ⊠ₘ g) ≫ dagger c = b ≫ (g ⊠ₘ 𝟙 X) ≫ dagger b)
    (hc : (c ≫ (𝟙 X ⊠ₘ e.hom)) ≫ dagger (c ≫ (𝟙 X ⊠ₘ e.hom)) = c ≫ dagger c)
    (hb : (b ≫ (dagger e.inv ⊠ₘ 𝟙 X)) ≫ dagger (b ≫ (dagger e.inv ⊠ₘ 𝟙 X)) =
      c ≫ dagger c) :
    c ≫ (𝟙 X ⊠ₘ e.hom) = c ≫ (𝟙 X ⊠ₘ dagger e.inv) := by
  have hpair (f g : Y ⟶ Z) :
      (c ≫ (𝟙 X ⊠ₘ f)) ≫ dagger (c ≫ (𝟙 X ⊠ₘ g)) =
        c ≫ (𝟙 X ⊠ₘ (f ≫ dagger g)) ≫ dagger c := by
    rw [dagger_comp, ← tensorMap_dagger, dagger_id, Category.assoc,
      ← Category.assoc (𝟙 X ⊠ₘ f), ← tensorMap_comp, Category.id_comp]
  refine eq_of_contractions hc ?_ ?_
  · rw [hpair, hbal]
    rw [dagger_comp, ← tensorMap_dagger, dagger_id, Category.assoc,
      ← Category.assoc (dagger e.inv ⊠ₘ 𝟙 X), ← tensorMap_comp, Category.id_comp] at hb
    exact hb
  · rw [hpair, dagger_dagger, Iso.hom_inv_id, tensorMap_id, Category.id_comp]

end Wormholes.TracePairingData.CBU
