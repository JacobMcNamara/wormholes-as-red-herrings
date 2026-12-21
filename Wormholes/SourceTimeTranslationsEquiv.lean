module

public import Wormholes.SourceTranslationData
public import Wormholes.SourceSliceTranslations

/-!
# Time translations for a natural choice of Hermitian structure

In this special case a Hermitian structure ρ_B has been chosen
on each admissible connected spatial manifold, naturally for all
𝓧-isomorphisms in the chosen domain. Use the inclusion of this
groupoid in `TranslationsFor`. Conjugation already agrees on
the underlying germs, so the comparison there is the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


namespace GermRep.Slice.Domain.Reflection
variable {sources₁ : SmoothStack.{u,v,h,v',u'} smoothModel} {K : sources₁.Conjugation}
  {D : Domain K boundaryModel}

/-- The two expressions for the time translation data agree by definition. -/
def translationsEquiv (R : D.Reflection) :
    R.Translations ≃ Slice.TranslationsFor D.inclusion K D.bar R.germ (fun _ => Iso.refl _) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

end GermRep.Slice.Domain.Reflection

end Wormholes.Source.SmoothStack
