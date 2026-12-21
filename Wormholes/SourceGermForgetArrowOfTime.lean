module

public import Wormholes.SourceGermOutward

/-!
# Forgetting the arrow of time

B and B^∨ have the same underlying germ of spacetime. On forgetting
the arrow of time, the identification with the germ for B^∨ is
the one induced by this equality. The two sides are interchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward

universe u v h v' u' z k
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {Component : Type z} [Groupoid.{k} Component]
    {boundaryModel : Set ModelSpace}
  (hermitianData : Boundary.HermitianData Component) (sliceFunctor : Component ⥤ Slice sources boundaryModel)
  (e : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

include e in
theorem reverseArrowOfTime_forget : hermitianData.reverseArrowOfTime ⋙ (componentGerm) = (componentGerm) :=
  congrArg (fun P => P ⋙ Slice.forget sources boundaryModel) e

def forgetArrowOfTime : ForgetArrowOfTime hermitianData (componentGerm) where
  underlyingIso := eqToIso (reverseArrowOfTime_forget hermitianData sliceFunctor e)
  twice i := by
    rw [eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_trans, eqToHom_map]

theorem forgetArrowOfTime_reverses : Reverses (sliceFunctor := sliceFunctor)
    (forgetArrowOfTime hermitianData sliceFunctor e) := by
  intro i
  have h := Slice.carries_future (s := sliceFunctor.obj (hermitianData.reverseArrowOfTime.obj i)) (t :=
    (sliceFunctor.obj i).reverse)
    (eqToHom (Functor.congr_obj e i))
  erw [eqToHom_map] at h
  change CarriesSide (S := (sliceFunctor.obj (hermitianData.reverseArrowOfTime.obj i)).germRep) (X :=
    (sliceFunctor.obj i).germRep)
    ((eqToHom (reverseArrowOfTime_forget hermitianData sliceFunctor e)).app i)
      (sliceFunctor.obj (hermitianData.reverseArrowOfTime.obj i)).sides.future (sliceFunctor.obj i).sides.past
  erw [eqToHom_app]
  exact h

end Wormholes.Source.SmoothStack.GermRep.Bordism
