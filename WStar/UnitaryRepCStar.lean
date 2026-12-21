module

public import SuperHilbert.UnitaryRep

/-!
# The C*-category of strongly continuous unitary representations

Each hom space is a closed subspace of bounded operators. The
positive square root of the Gram operator is itself an intertwiner,
giving positivity in the category with its operator norms.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace SuperHilbert.UnitaryRep

universe h

variable {G : Type*} [Group G] [TopologicalSpace G] (X Y : UnitaryRep.{h} G)

private theorem homCore : NormedSpace.Core ℂ (X ⟶ Y) where
  norm_nonneg f := norm_nonneg f.val
  norm_smul c f := norm_smul c f.val
  norm_triangle f g := norm_add_le f.val g.val
  norm_eq_zero_iff f := by
    rw [← norm_val, norm_eq_zero]
    exact ⟨fun h => hom_ext h, fun h => h ▸ rfl⟩

instance : CStarCategory (UnitaryRep.{h} G) where
  normedSpaceCore := homCore
  completeSpace X Y := by
    let := NormedAddCommGroup.ofCore (homCore X Y)
    let := NormedSpace.ofCore (homCore X Y)
    let : CompleteSpace ↥(intertwiners X Y) := (isClosed_intertwiners X Y).completeSpace_coe
    let e : (X ⟶ Y) ≃ₗᵢ[ℂ] ↥(intertwiners X Y) :=
      ⟨LinearEquiv.refl ℂ _, fun _ => rfl⟩
    exact e.toIsometryEquiv.completeSpace
  norm_comp_le f g := CStarCategory.norm_comp_le ((forget G).map f) ((forget G).map g)
  norm_mul_self_le f := CStarCategory.norm_mul_self_le ((forget G).map f)
  exists_self_comp_dagger_eq f := by
    refine ⟨⟨gramRoot f.val, gramRoot_intertwines f.val f.property⟩, hom_ext ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ y (f.val.adjoint (f.val x)) =
      inner ℂ y ((gramRoot f.val).adjoint (gramRoot f.val x))
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      gramRoot_inner]

end SuperHilbert.UnitaryRep
