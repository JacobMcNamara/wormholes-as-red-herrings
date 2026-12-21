module

public import Wormholes.SourceHermitianObject
public import Wormholes.SpatialBoundaryMap

/-!
# Transporting Hermitian structures on a disconnected spatial manifold

The underlying 𝓧-isomorphism can permute components. Transport ρ
to each new component using the inverse permutation to find its source.
The resulting unitary isomorphism lies over the given 𝓧-isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HermitianObject

open CategoryTheory Spatial
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {P : Component ⥤ Component} {R : HermitianPredicate P}
  (h : StableUnderTransport R) (A : Boundary.{w} (HermitianObject R)) {D : Boundary.{w} Component}

local notation "forgetOnBoundary" => Boundary.map (forget R)

/-- Pull the Hermitian objects back to the new indexing set. -/
def pullBoundary (u : D ⟶ (forgetOnBoundary).obj A) : Boundary.{w} (HermitianObject R) :=
  ⟨D.Index, fun i => (A.piece (u.indexEquiv i)).transport h (u.onPiece i).inv⟩

def liftBack (u : D ⟶ (forgetOnBoundary).obj A) : pullBoundary h A u ⟶ A :=
  ⟨u.indexEquiv, fun i => (asIso ((A.piece (u.indexEquiv i)).change h (u.onPiece i).inv)).symm⟩

theorem forget_back (u : D ⟶ (forgetOnBoundary).obj A) :
    (forgetOnBoundary).map (liftBack h A u) = u := by
  refine Boundary.ComponentwiseIso.ext_onPiece (A := D) (B := (forgetOnBoundary).obj A) (e := u.indexEquiv) ?_
  intro i
  exact Iso.ext_inv rfl

/-- The target equipped with the transported Hermitian structures. -/
abbrev target (u : (forgetOnBoundary).obj A ⟶ D) := pullBoundary h A (Groupoid.inv u)

def lift (u : (forgetOnBoundary).obj A ⟶ D) : A ⟶ target h A u :=
  Groupoid.inv (liftBack h A (Groupoid.inv u))

theorem forget_target (u : (forgetOnBoundary).obj A ⟶ D) : (forgetOnBoundary).obj (target h A u) = D := rfl

theorem forget_lift (u : (forgetOnBoundary).obj A ⟶ D) : (forgetOnBoundary).map (lift h A u) = u := by
  unfold lift
  rw [Groupoid.inv_eq_inv, Functor.map_inv, ← Groupoid.inv_eq_inv, forget_back]
  exact (cancel_mono (Groupoid.inv u)).mp ((Groupoid.inv_comp _).trans (Groupoid.comp_inv u).symm)

end Wormholes.Source.HermitianObject
