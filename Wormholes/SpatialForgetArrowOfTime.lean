module

public import Wormholes.SpatialComponentMaps

/-!
# Forgetting the arrow of time on the germ of spacetime

The functor F keeps the underlying germ. Thus the germ at A^∨ is
identified with the germ at A. The identification is natural in A
and applying it twice agrees with A^∨∨ = A. This lets us use an
incoming component as an outgoing one with reversed arrow of time.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

/-- Forgetting the arrow of time identifies the underlying objects of A^∨
and A. We write this natural isomorphism as `underlyingIso`. Applying it
twice agrees with (A^∨)^∨ = A. The isomorphism in the target of F does
not identify A^∨ with A as spatial 𝓧-manifolds. -/
structure ForgetArrowOfTime (hermitianData : Boundary.HermitianData Component) (componentFunctor :
    Component ⥤ E) where
  underlyingIso : hermitianData.reverseArrowOfTime ⋙ componentFunctor ≅ componentFunctor
  twice : ∀ X, underlyingIso.hom.app (hermitianData.reverseArrowOfTime.obj X) ≫ underlyingIso.hom.app X =
    componentFunctor.map (eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq X))

namespace ForgetArrowOfTime

open ComponentMaps

variable (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

def incoming (x : ComponentMaps componentFunctor A T) : ComponentMaps componentFunctor (hermitianData.dual
    A) T :=
  fun i => forgetArrow.underlyingIso.hom.app (A.piece i) ≫ x i

def outgoing (x : ComponentMaps componentFunctor (hermitianData.dual A) T) : ComponentMaps componentFunctor
    A T :=
  fun i => forgetArrow.underlyingIso.inv.app (A.piece i) ≫ x i

theorem out_in (x : ComponentMaps componentFunctor A T) : forgetArrow.outgoing (forgetArrow.incoming x) = x := by
  funext i
  exact (Iso.inv_hom_id_app_assoc forgetArrow.underlyingIso (A.piece i) (x i))

theorem in_out (x : ComponentMaps componentFunctor (hermitianData.dual A) T) : forgetArrow.incoming
    (forgetArrow.outgoing (A := A) x) = x := by
  funext i
  exact Iso.hom_inv_id_app_assoc forgetArrow.underlyingIso (A.piece i) (x i)

theorem incoming_inj : Function.Injective (forgetArrow.incoming (A := A) (T := T)) :=
  Function.LeftInverse.injective (forgetArrow.out_in)

theorem incoming_natural (f : A ⟶ B) (x : ComponentMaps componentFunctor B T) :
    forgetArrow.incoming (pull componentFunctor f x) = pull componentFunctor (hermitianData.inverseDualIso f)
      (forgetArrow.incoming x) := by
  funext i
  exact (forgetArrow.underlyingIso.hom.naturality_assoc (f.onPiece i).hom (x (f.indexEquiv i))).symm

theorem post_incoming (x : ComponentMaps componentFunctor A T) (f : T ⟶ U) :
    post componentFunctor (forgetArrow.incoming x) f = forgetArrow.incoming (post componentFunctor x f) := by
  funext i
  exact Category.assoc _ _ _

end ForgetArrowOfTime

end Wormholes.Spatial.Germ.Outward
