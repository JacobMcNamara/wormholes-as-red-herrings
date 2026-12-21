module

public import Wormholes.SourceSliceFromCollar

/-!
# Time translations, the Hermitian structure and conjugation (§3.2.1)

For each admissible connected spatial manifold choose local time
translations. We require ρ to intertwine translation by t with
translation by −t. This specifies the parametrization as well as
the reversal of the arrow of time. We require conjugation to preserve t.
In each case a representative on a common neighborhood of the slice
must intertwine all the translations there, including the
identifications of 𝓧-structures (`EquivariantGerm`).

These choices give the dagger and conjugation identities for cylinders.
An arbitrary 𝓧-isomorphism of spatial manifolds need not preserve
the chosen time coordinate or lapse.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}

local notation "germOf" => Functor.obj (germs sources)

universe z k

/-- The groupoid C supplies the spatial objects. In the application
`sliceFunctor` forgets the Hermitian structure, `barFunctor` conjugates and δ identifies the
underlying germ at B̄ with the conjugate of the germ at B. -/
structure GermRep.Slice.TranslationsFor {C : Type z} [Groupoid.{k} C] (sliceFunctor :
    C ⥤ Slice sources boundaryModel)
    (conjugation : sources.Conjugation) (barFunctor : C ⥤ C)
    (ρ : ∀ i, germOf (sliceFunctor.obj i).germRep ≅ conjugation.germBar.obj (germOf (sliceFunctor.obj
      i).germRep))
    (δ : ∀ i, germOf (sliceFunctor.obj (barFunctor.obj i)).germRep ≅ conjugation.germBar.obj (germOf
      (sliceFunctor.obj i).germRep)) where
  localAction : ∀ i, (sliceFunctor.obj i).TranslationCollar
  reverse : ∀ i, (localAction i).Equivariant (localAction i) conjugation (-(AddMonoidHom.id ℝ)) (ρ i)
  bar : ∀ i, (localAction (barFunctor.obj i)).Equivariant (localAction i) conjugation (AddMonoidHom.id ℝ) (δ i)

end Wormholes.Source.SmoothStack
