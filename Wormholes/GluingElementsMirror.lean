module

public import Wormholes.GluingElements
public import Wormholes.GermOutwardConjugation

/-!
# Conjugation on the groupoid of elements

A natural conjugation on outward classes which squares to the identity
over the prescribed involution induces the corresponding mirror of the
restriction functor. The comparison on the boundary is the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe u v i

variable {Target : Type u} [Groupoid.{v} Target]

namespace BoundaryFunctor

/-- Conjugation on the functor on boundaries, with double conjugation explicit. -/
structure Reflection (F : Target ⥤ Type i) (b : Target ⥤ Target) where
  conj : F ⟶ b ⋙ F
  invol : b ⋙ b = 𝟭 Target
  twice : ∀ (A : Target) (x : F.obj A),
    F.map (eqToHom (Functor.congr_obj invol A)) (conj.app (b.obj A) (conj.app A x)) = x

namespace Reflection

variable {F : Target ⥤ Type i} {b : Target ⥤ Target} (ρ : Reflection F b)

/-- Conjugate each object and its element. -/
def conjugation : F.Elements ⥤ F.Elements :=
  ρ.conj.mapElements ⋙ Functor.Elements.precomp b F

theorem square : ρ.conjugation ⋙ ρ.conjugation = 𝟭 F.Elements := by
  refine CategoryTheory.Functor.ext
    (fun X => Functor.Elements.ext _ _ (Functor.congr_obj ρ.invol X.obj) (ρ.twice _ X.val)) ?_
  intro X Y f
  apply (projection F).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom ρ.invol f.hom

/-- Lift the conjugation to the groupoid of elements with the identity comparison. -/
def regionConjugation : RegionConjugation (projection F) b where
  functor := ρ.conjugation
  j2 := ρ.square
  hb := ρ.invol
  boundaryComparison := Iso.refl _
  coherence X := by
    rw [eqToHom_map, eqToHom_trans]
    change b.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp

theorem conj_outgoingClassEquiv {A : Target} (x : F.obj A) :
    ρ.regionConjugation.conj (outgoingClassEquiv F A x) = outgoingClassEquiv F (b.obj A) (ρ.conj.app A x) := by
  rw [outgoingClassEquiv_apply, RegionConjugation.conj_present, b.map_id, Category.id_comp]
  rfl

end Reflection
end BoundaryFunctor

end Wormholes.Spatial.Germ.Outward
