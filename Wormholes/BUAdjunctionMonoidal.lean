module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidality of an adjunction from its unit

At the objects of the right adjoint, the tensor equation for the unit
determines the right adjoint's comparison. Naturality moves the two
counit components through this comparison, and the right triangle
identity cancels each with its unit component.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Wormholes

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

theorem adjunction_monoidal_of_unit {F : C ⥤ D} {rightAdjoint : D ⥤ C} [F.Monoidal] [rightAdjoint.Monoidal]
    (adj : F ⊣ rightAdjoint) (h : NatTrans.IsMonoidal adj.unit) : adj.IsMonoidal where
  leftAdjoint_ε := by
    have he := h.unit
    dsimp at he
    rw [Category.id_comp] at he
    rw [he, Category.assoc, Functor.Monoidal.ε_η_map, Category.comp_id]
  leftAdjoint_μ X Y := by
    have ht := h.tensor (rightAdjoint.obj X) (rightAdjoint.obj Y)
    dsimp at ht
    rw [Category.id_comp] at ht
    rw [ht, rightAdjoint.map_comp, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_map_assoc,
      ← μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
      adj.right_triangle_components, adj.right_triangle_components, id_tensorHom_id]
    exact (Category.id_comp (μ rightAdjoint X Y)).symm

theorem equivalence_monoidal_of_unit (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    (h : NatTrans.IsMonoidal e.unit) : e.IsMonoidal :=
  adjunction_monoidal_of_unit e.toAdjunction h

end Wormholes
