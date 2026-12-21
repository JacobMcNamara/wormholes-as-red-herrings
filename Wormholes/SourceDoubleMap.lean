module

public import Wormholes.SourceSite

/-!
# Restricting a diffeomorphism of open sets to the smooth site

On any open subset of its domain a smooth partial identification
with smooth inverse gives an injective local diffeomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {X Y : Spacetime.{u} smoothModel}
  (e : OpenPartialHomeomorph X.space Y.space)
  (hf : ContMDiffOn smoothModel smoothModel ∞ e e.source) (hg : ContMDiffOn smoothModel smoothModel ∞ e.symm
    e.target)
  (U : Opens X.space) (h : (U : Set X.space) ⊆ e.source)

def partialArrow : X.openPart U ⟶ Y where
  toFun x := e x.val
  etale := by
    let p : PartialDiffeomorph smoothModel smoothModel X.space Y.space ∞ := {
      __ := e
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hg }
    intro x
    exact (etale_subtype_val smoothModel U x).comp smoothModel _ (p.isLocalDiffeomorphAt smoothModel
      smoothModel ∞ (h x.property))

@[simp] theorem partialArrow_apply (x : U) :
    partialArrow e hf hg U h x = e x.val := rfl

theorem partialArrow_injective : Function.Injective (partialArrow e hf hg U h).toFun :=
  fun x y e' => Subtype.ext (e.injOn (h x.property) (h y.property) e')

end Wormholes.Spatial.Germ.Spacetime
