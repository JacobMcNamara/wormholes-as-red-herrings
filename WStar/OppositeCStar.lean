module

public import WStar.OppositeCategory
public import WStar.NormalFunctor
public import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# C*-structure and normal functors on the linear opposite

The opposite hom norm is unchanged. For the C*-positivity witness
use the original witness applied to the dagger of the unopposite
arrow. The normality assertion uses the original hom preduals.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

variable {C D : Type*} [Category* C] [Category* D]

namespace OppositeCategory

scoped instance [DaggerCategory C] [DaggerCategory D] (F : C ⥤ D) [F.PreservesDagger] :
    F.op.PreservesDagger where
  map_dagger f := Quiver.Hom.unop_inj (F.map_dagger f.unop)

variable [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]

scoped instance (F : C ⥤ D) [F.Linear ℂ] : F.op.Linear ℂ where
  map_smul f c := Quiver.Hom.unop_inj (F.map_smul c f.unop)

variable [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

theorem core (X Y : Cᵒᵖ) : NormedSpace.Core ℂ (X ⟶ Y) where
  norm_nonneg f := CStarCategory.norm_nonneg f.unop
  norm_smul c f := CStarCategory.norm_smul c f.unop
  norm_triangle f g := CStarCategory.norm_add_le f.unop g.unop
  norm_eq_zero_iff f := (CStarCategory.norm_eq_zero (f := f.unop)).trans
    ⟨fun h => Quiver.Hom.unop_inj h,fun h => congrArg Quiver.Hom.unop h⟩

scoped instance : CStarCategory Cᵒᵖ where
  normedSpaceCore := core
  completeSpace X Y := by
    let := NormedAddCommGroup.ofCore (core X Y)
    let := NormedSpace.ofCore (core X Y)
    let := CStarCategory.normedAddCommGroup Y.unop X.unop
    let := CStarCategory.normedSpace Y.unop X.unop
    let := CStarCategory.completeSpace Y.unop X.unop
    let e : (X ⟶ Y) ≃ₗᵢ[ℂ] (Y.unop ⟶ X.unop) :=
      ⟨Presentation.unopLinear X Y, fun _ => rfl⟩
    exact e.toIsometryEquiv.completeSpace
  norm_comp_le f g := (CStarCategory.norm_comp_le g.unop f.unop).trans_eq (mul_comm _ _)
  norm_mul_self_le f := ((pow_two ‖f.unop‖).symm.trans
    (CStarCategory.norm_dagger_comp_self f.unop).symm).le
  exists_self_comp_dagger_eq f := by
    obtain ⟨g,h⟩ := CStarCategory.exists_self_comp_dagger_eq (dagger f.unop)
    rw [dagger_dagger] at h
    refine ⟨(dagger g).op, Quiver.Hom.unop_inj ?_⟩
    change dagger f.unop ≫ f.unop = dagger (dagger g) ≫ dagger g
    rw [dagger_dagger, h]

end OppositeCategory

open scoped OppositeCategory

theorem Presentation.Normal.op [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
    [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
    {preduals₁ : Presentation C} {preduals₂ : Presentation D} {F : C ⥤ D} (h : preduals₁.Normal preduals₂ F) :
    preduals₁.opposite.Normal preduals₂.opposite F.op :=
  fun X Y => h Y.unop X.unop

theorem Presentation.normal_preimage_op [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
    [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
    {preduals₁ : Presentation C} {preduals₂ : Presentation D} {F : C ⥤ D} [F.Full] [F.Faithful]
    (h : ∀ X Y, (preduals₂.hom (F.obj X) (F.obj Y)).Normal (preduals₁.hom X Y) F.preimage)
    (X Y : Cᵒᵖ) :
    (preduals₂.opposite.hom (F.op.obj X) (F.op.obj Y)).Normal
      (preduals₁.opposite.hom X Y) F.op.preimage := by
  have e : (F.op.preimage : (F.op.obj X ⟶ F.op.obj Y) → (X ⟶ Y)) =
      (fun f => (F.preimage (X := Y.unop) (Y := X.unop) f.unop).op) := by
    funext f
    apply F.op.map_injective
    rw [F.op.map_preimage]
    exact Quiver.Hom.unop_inj (F.map_preimage f.unop).symm
  rw [e]
  exact h Y.unop X.unop

end WStar
