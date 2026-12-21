module

public import Wormholes.FormalConjugateGeometry
public import Wormholes.FormalConjugateCoherence

/-!
# Monoidal conjugation on formal conjugates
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

/-- Undo the two comparisons used to display a conjugated arrow. -/
theorem uncompare {X Y : FormalBoundary Obj} (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y)) :
    boundaryOps.post (boundaryGeometry.action.inv (compare boundaryGeometry Y))
      (boundaryOps.pre (boundaryGeometry.action.inv (compare boundaryGeometry X)) (barHom boundaryGeometry
        (X := X) (Y := Y) f)) =
        conjugation₁.conj f := by
  unfold barHom
  erw [← boundaryGeometry.action.simultaneous_comp, boundaryGeometry.action.inv_comp,
    boundaryGeometry.action.inv_comp,
    boundaryGeometry.action.pre_ident, boundaryGeometry.action.ident]

/-- The transported tensorator makes labelled conjugation monoidal. -/
theorem monoidal {X Y D V : FormalBoundary Obj}
    (f : (source boundaryGeometry).Hom X Y) (g : (source boundaryGeometry).Hom D V) :
    (ops conjugation₂).post (mu conjugation₂ Y V) ((ops conjugation₂).pre (mu conjugation₂ X D)
      ((source boundaryGeometry).pair ((conjugation conjugation₂).conj f) ((conjugation conjugation₂).conj g))) =
        (conjugation conjugation₂).conj ((source boundaryGeometry).pair f g) := by
  change boundaryOps.post (mu conjugation₂ Y V) (boundaryOps.pre (mu conjugation₂ X D)
    (bordisms.pair (barHom boundaryGeometry (X := X) (Y := Y) f) (barHom boundaryGeometry (X := D)
      (Y := V) g))) =
      barHom boundaryGeometry (X := direct _) (Y := direct _) (bordisms.pair f g)
  unfold mu
  erw [boundaryGeometry.action.simultaneous_comp, boundaryGeometry.action.simultaneous_pair,
    uncompare, uncompare, conjugation₂.conjugation.monoidal, barHom_direct]
  rfl

/-- Relabelling both ends of an arrow preserves the dagger law. -/
theorem dagger {X Y : FormalBoundary Obj} (f : (source boundaryGeometry).Hom X Y) :
    (conjugation conjugation₂).conj ((source boundaryGeometry).dag f) =
      (source boundaryGeometry).dag ((conjugation conjugation₂).conj f) := by
  change barHom boundaryGeometry (X := Y) (Y := X) (bordisms.dag f) =
    bordisms.dag (barHom boundaryGeometry (X := X) (Y := Y) f)
  unfold barHom
  erw [conjugation₂.conjugation.dagger, boundaryGeometry.action.post_pre]
  unfold BoundaryOps.pre
  rfl

/-- Coherence identifies the labelled square with its canonical transport. -/
theorem double (hc : Coherent boundaryGeometry) {X Y : FormalBoundary Obj} (f :
    (source boundaryGeometry).Hom X Y) :
    (ops conjugation₂).post ((ops conjugation₂).double Y) ((ops conjugation₂).pre ((ops conjugation₂).double
      X) f) =
      (conjugation conjugation₂).conj ((conjugation conjugation₂).conj f) := by
  change boundaryOps.post _ (boundaryOps.pre _ f) =
    barHom boundaryGeometry (X := X.bar) (Y := Y.bar) (barHom boundaryGeometry (X := X) (Y := Y) f)
  erw [barHom_twice conjugation₂ hc]
  cases X <;> cases Y <;>
    change boundaryOps.post (boundaryOps.ident _) (boundaryOps.pre (boundaryOps.ident _) f) = f <;>
    erw [boundaryGeometry.action.pre_ident, boundaryGeometry.action.ident]

/-- The original endomorphism composition law descends to formal labels. -/
theorem composition {X : FormalBoundary Obj} (f g : (source boundaryGeometry).Hom X X) :
    (conjugation conjugation₂).conj ((source boundaryGeometry).comp f g) =
      (source boundaryGeometry).comp ((conjugation conjugation₂).conj f)
        ((conjugation conjugation₂).conj g) := by
  change bordisms.Hom (underlying bordisms X) (underlying bordisms X) at f g
  change barHom boundaryGeometry (X := X) (Y := X) (bordisms.comp f g) =
    bordisms.comp (barHom boundaryGeometry (X := X) (Y := X) f) (barHom boundaryGeometry (X := X) (Y := X) g)
  unfold barHom
  erw [conjugation₂.composition]
  symm
  change bordisms.tracePairingData.comp (boundaryOps.post _ (boundaryOps.pre _ (conjugation₁.conj f)))
    (boundaryOps.post _ (boundaryOps.pre _ (conjugation₁.conj g))) =
    boundaryOps.post _ (boundaryOps.pre _ (bordisms.tracePairingData.comp (conjugation₁.conj f)
      (conjugation₁.conj g)))
  erw [boundaryGeometry.action.post_comp, boundaryGeometry.action.comp_relabel, boundaryGeometry.action.comp_pre]

/-- The monoidal conjugation laws for the presentation by formal conjugates. -/
def laws (hc : Coherent boundaryGeometry) : (geometry conjugation₂).ConjugationLaws (conjugation
    conjugation₂).conj where
  conjugationTensorator := mu conjugation₂
  monoidal := monoidal conjugation₂
  double := double conjugation₂ hc
  dagger := dagger conjugation₂
  toConjugateKetBoundary _ _ := rfl

@[simp] theorem laws_mu (hc : Coherent boundaryGeometry) (X Y : FormalBoundary Obj) :
    (laws conjugation₂ hc).conjugationTensorator X Y = mu conjugation₂ X Y := rfl

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
