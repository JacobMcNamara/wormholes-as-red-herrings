module

public import Wormholes.FormalConjugateGeometry
public import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of formal boundaries

Its morphisms are the unitary isomorphisms between the underlying
spatial manifolds. The forgetful functor acts as the identity on
these morphisms. Its quasi-inverse sends A to `direct A`.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

open CategoryTheory TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- Spatial manifolds as objects of the groupoid of unitary isomorphisms. -/
def Boundary (_E : boundaryOps.BoundaryGeometry.{a}) := Obj

instance Boundary.groupoid (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) : Groupoid.{i}
    (Boundary boundaryGeometry) where
  Hom A C := boundaryOps.Iso A C
  id A := boundaryOps.ident A
  comp f g := boundaryOps.comp g f
  id_comp f := boundaryGeometry.carrier.comp_ident f
  comp_id f := boundaryGeometry.carrier.ident_comp f
  assoc f g h := (boundaryGeometry.carrier.comp_assoc h g f).symm
  inv f := boundaryGeometry.action.inv f
  inv_comp f := boundaryGeometry.action.comp_inv f
  comp_inv f := boundaryGeometry.action.inv_comp f

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry)

/-- Send a formal boundary to its underlying spatial manifold. -/
def forgetBoundary : Boundary (geometry conjugation₂) ⥤ Boundary boundaryGeometry where
  obj X := underlying bordisms X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Use the direct presentation of every boundary. -/
def directBoundary : Boundary boundaryGeometry ⥤ Boundary (geometry conjugation₂) where
  obj A := direct A
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- X and `direct (underlying bordisms X)` are identified by
the identity of the common underlying boundary. -/
def boundaryUnit (X : Boundary (geometry conjugation₂)) :
    X ≅ (directBoundary conjugation₂).obj ((forgetBoundary conjugation₂).obj X) where
  hom := boundaryOps.ident (underlying bordisms X)
  inv := boundaryOps.ident (underlying bordisms X)
  hom_inv_id := boundaryGeometry.carrier.ident_comp (boundaryOps.ident (underlying bordisms X))
  inv_hom_id := boundaryGeometry.carrier.ident_comp (boundaryOps.ident (underlying bordisms X))

def boundaryEquivalence : Boundary (geometry conjugation₂) ≌ Boundary boundaryGeometry where
  functor := forgetBoundary conjugation₂
  inverse := directBoundary conjugation₂
  unitIso := NatIso.ofComponents (boundaryUnit conjugation₂) fun {_ _} f =>
    (boundaryGeometry.carrier.ident_comp f).trans (boundaryGeometry.carrier.comp_ident f).symm
  counitIso := Iso.refl (𝟭 (Boundary boundaryGeometry))
  functor_unitIso_comp X := boundaryGeometry.carrier.ident_comp (boundaryOps.ident (underlying bordisms X))

instance forgetBoundary_isEquivalence : (forgetBoundary conjugation₂).IsEquivalence :=
  (boundaryEquivalence conjugation₂).isEquivalence_functor

instance directBoundary_isEquivalence : (directBoundary conjugation₂).IsEquivalence :=
  (boundaryEquivalence conjugation₂).isEquivalence_inverse

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
