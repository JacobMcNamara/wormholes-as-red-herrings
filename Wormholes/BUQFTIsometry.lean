module

public import Wormholes.BUQFTBound

/-!
# Isometry for the regular operator norm (Appendix C)

Left composition by 𝒪 on |N⟩ is represented in 𝒟 by applying
𝒵(𝒪) on the first tensor factor and the identity on the other.
The ket norm formula gives ‖𝒪‖ ≤ ‖𝒵(𝒪)‖. Together with the
iterated squaring estimate this proves the equality obtained
from (C.4)–(C.5) in the paper.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}

namespace TensorProductData

variable (T : 𝒵.TensorProductData boundaryOps partitionFunction) {A B X Y V W : Obj}


/-- Compute 𝒵(|g ∘ f⟩_Bord) by acting on the first tensor factor.
Cutting a positive cylinder allows the identity in the target. -/
theorem map_ketBordism_comp (g : bordisms.Hom A B) (f : bordisms.Hom X A) :
    𝒵.map (kets.ketBordism X B (bordisms.comp g f)) =
      𝒵.map (kets.ketBordism X A f) ≫ T.pair (𝒵.map g) (𝟙 (𝒵.obj (kets.bar X))) := by
  obtain ⟨s, hs, b, hb⟩ := cylinders.cut (bordisms.dag f)
  have he := congrArg bordisms.dag hb
  rw [bordisms.reverse, cylinders.self X s hs, bordisms.invol, ← add_halves s] at he
  have ht := half_pos hs
  rw [← he, ← bordisms.assoc, ← kets.slide _ _ _ ht ht, ← kets.slide _ _ _ ht ht, 𝒵.comp, 𝒵.comp,
    ← T.pair_map, ← T.pair_map, 𝒵.comp, Category.assoc, T.pair_comp, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem ketOfSum_formalComp (g : bordisms.Hom A B →₀ ℂ) (f : bordisms.Hom X A →₀ ℂ) :
    𝒵.ketOfSum kets X B (bordisms.formalComp g f) =
      𝒵.ketOfSum kets X A f ≫ T.pair (𝒵.linearExtension A B g) (𝟙 (𝒵.obj (kets.bar X))) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, T.add_pair, Preadditive.comp_add, ha, hb]
  | single g a =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | single f b =>
      simp only [formalComp_single, linearExtension, ketOfSum, Finsupp.linearCombination_single,
        T.smul_pair, Linear.comp_smul, Linear.smul_comp, smul_smul, T.map_ketBordism_comp]

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C]

open scoped WStar.HomNorm

include T in
theorem regular_le_linearExtension (traceFolds : bordisms.TraceFolds) (g : bordisms.Hom A B →₀ ℂ) :
    ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction A B).embed g)‖ ≤
      ‖𝒵.linearExtension A B g‖ := by
  apply vN_norm_le
  intro X
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  let k := compose partitionFunction traceFolds X A B ((bordisms.homKernel partitionFunction A B).embed g)
  intro y
  change ‖k y‖ ≤ ‖𝒵.linearExtension A B g‖ * ‖y‖
  refine (isClosed_le k.continuous.norm
    (continuous_const.mul continuous_norm)).closure_subset_iff.mpr ?_ (dense_embed X A y)
  rintro _ ⟨f, rfl⟩
  change ‖compose partitionFunction traceFolds X A B ((bordisms.homKernel partitionFunction A B).embed g)
    ((bordisms.homKernel partitionFunction X A).embed f)‖ ≤
    ‖𝒵.linearExtension A B g‖ * ‖(bordisms.homKernel partitionFunction X A).embed f‖
  rw [← embed_formalComp, ← T.norm_ketOfSum, ← T.norm_ketOfSum f, T.ketOfSum_formalComp, mul_comm]
  refine (CStarCategory.norm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (T.norm_pair_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (CStarCategory.norm_id_le_one _)

include T in
/-- 𝒵 preserves the regular operator seminorm of every finite sum of bordisms. -/
theorem norm_linearExtension (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)
    (g : bordisms.Hom A B →₀ ℂ) :
    ‖𝒵.linearExtension A B g‖ = ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction
      A B).embed g)‖ :=
  le_antisymm (T.norm_linearExtension_le gluing traceFolds g) (T.regular_le_linearExtension traceFolds g)

end TensorProductData

end Wormholes.TracePairingData.BordismDaggerFunctor
