module

public import Wormholes.FormalConjugateTheory

/-!
# Boundary geometry and closure on formal conjugates

All action and carrier data are pulled back along `view`. The monoidal
comparison removes the two label comparisons before applying the original
conjugation tensorator.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)

/-- Pull back the boundary action without changing its inverse operation. -/
def action : (ops conjugation₂).BoundaryAction where
  inv {X Y} := boundaryGeometry.action.inv (A := underlying bordisms X) (B := underlying bordisms Y)
  inv_comp {X Y} := boundaryGeometry.action.inv_comp (A := underlying bordisms X) (B := underlying bordisms Y)
  comp_inv {X Y} := boundaryGeometry.action.comp_inv (A := underlying bordisms X) (B := underlying bordisms Y)
  ident {X Y} := boundaryGeometry.action.ident (X := underlying bordisms X) (A := underlying bordisms Y)
  comp {X Y D F} := boundaryGeometry.action.comp (X := underlying bordisms X) (A := underlying bordisms Y)
    (B := underlying bordisms D) (C := underlying bordisms F)
  pair {X Y D F V W} := boundaryGeometry.action.pair (A := underlying bordisms X) (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F) (X := underlying bordisms V)
      (Y := underlying bordisms W)
  post_comp {X Y D F} := boundaryGeometry.action.post_comp (A := underlying bordisms X)
    (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F)
  comp_relabel {X Y D F} := boundaryGeometry.action.comp_relabel (A := underlying bordisms X)
    (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F)

/-- The faithful carrier is unchanged after forgetting the displayed label. -/
def carrier : (ops conjugation₂).FaithfulCarrier.{a} where
  carrier X := boundaryGeometry.carrier.carrier (underlying bordisms X)
  empty := boundaryGeometry.carrier.empty
  tensor X Y := boundaryGeometry.carrier.tensor (underlying bordisms X) (underlying bordisms Y)
  map {X Y} := boundaryGeometry.carrier.map (A := underlying bordisms X) (B := underlying bordisms Y)
  faithful {X Y} := boundaryGeometry.carrier.faithful (A := underlying bordisms X) (B := underlying bordisms Y)
  ident X := boundaryGeometry.carrier.ident (underlying bordisms X)
  comp {X Y D} := boundaryGeometry.carrier.comp (A := underlying bordisms X) (B := underlying bordisms Y)
    (C := underlying bordisms D)
  pair {X Y D F} := boundaryGeometry.carrier.pair (A := underlying bordisms X) (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F)
  unitL X := boundaryGeometry.carrier.unitL (underlying bordisms X)
  unitR X := boundaryGeometry.carrier.unitR (underlying bordisms X)
  assoc X Y D := boundaryGeometry.carrier.assoc (underlying bordisms X) (underlying bordisms Y)
    (underlying bordisms D)
  reassoc X Y D := boundaryGeometry.carrier.reassoc (underlying bordisms X) (underlying bordisms Y)
    (underlying bordisms D)
  swap X Y := boundaryGeometry.carrier.swap (underlying bordisms X) (underlying bordisms Y)

/-- Conjugation tensorator in the displayed-label presentation. -/
def mu (X Y : FormalBoundary Obj) :
    (ops conjugation₂).Iso ((source boundaryGeometry).disj X.bar Y.bar)
      ((source boundaryGeometry).disj X Y).bar :=
  boundaryOps.comp (conjugation₂.conjugation.conjugationTensorator (underlying bordisms X)
    (underlying bordisms Y))
    (boundaryOps.pair (boundaryGeometry.action.inv (compare boundaryGeometry X)) (boundaryGeometry.action.inv
      (compare boundaryGeometry Y)))

/-- Identify C ⊔ X̄ with the conjugate of X ⊔ C̄ using the symmetry,
the identification C ≃ C̄̄ and the tensorator for conjugation. -/
def toConjugateKetBoundary (X C : FormalBoundary Obj) :
    (ops conjugation₂).Iso ((source boundaryGeometry).disj C X.bar)
      ((source boundaryGeometry).disj X C.bar).bar :=
  (ops conjugation₂).comp (mu conjugation₂ X C.bar)
    ((ops conjugation₂).comp ((ops conjugation₂).pair ((ops conjugation₂).ident X.bar)
      ((ops conjugation₂).double C))
      ((ops conjugation₂).swap C X.bar))

/-- Boundary geometry lifted through the label projection. -/
def geometry : (ops conjugation₂).BoundaryGeometry.{a} where
  action := action conjugation₂
  carrier := carrier conjugation₂
  twist_invol X := boundaryGeometry.twist_invol (underlying bordisms X)
  twist_pair X Y := boundaryGeometry.twist_pair (underlying bordisms X) (underlying bordisms Y)
  twist {X Y} := boundaryGeometry.twist (A := underlying bordisms X) (B := underlying bordisms Y)
  swap {X Y D F} := boundaryGeometry.swap (A := underlying bordisms X) (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F)
  assoc {X Y D F V W} := boundaryGeometry.assoc (A := underlying bordisms X) (B := underlying bordisms Y)
    (C := underlying bordisms D) (E := underlying bordisms F) (Y := underlying bordisms V)
      (W := underlying bordisms W)
  left {X Y} := boundaryGeometry.left (A := underlying bordisms X) (B := underlying bordisms Y)
  right {X Y} := boundaryGeometry.right (A := underlying bordisms X) (B := underlying bordisms Y)
  toConjugateKetBoundary := toConjugateKetBoundary conjugation₂

@[simp] theorem geometry_inv {X Y : FormalBoundary Obj} (f : (ops conjugation₂).Iso X Y) :
    (geometry conjugation₂).action.inv f = boundaryGeometry.action.inv f := rfl

@[simp] theorem geometry_toConjugateKetBoundary (X C : FormalBoundary Obj) :
    (geometry conjugation₂).toConjugateKetBoundary X C = toConjugateKetBoundary conjugation₂ X C := rfl

/-- The super-trace is evaluated on the underlying arrow. -/
def closure : (ops conjugation₂).Supertrace where
  str {X} := conjugation₂.closure.str (A := underlying bordisms X)
  trace_eq_supertrace_twist {X} := conjugation₂.closure.trace_eq_supertrace_twist (A := underlying bordisms X)

theorem cross : (closure conjugation₂).CrossJoining :=
  fun X => conjugation₂.cross (underlying bordisms X)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
