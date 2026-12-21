module

public import Wormholes.FormalConjugateLeftNaturality

/-! # The left contraction on formal conjugates -/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)

include boundaryGeometry

/-- The formal conjugate changes only the middle output of the left insertion. -/
theorem insertLeft_compare (X : FormalBoundary Obj) (f b c : (source boundaryGeometry).Hom X X) :
    (ops conjugation₂).insertLeft X f b c =
      boundaryOps.post (middleMap (underlying bordisms X) (compare boundaryGeometry X))
        (boundaryOps.insertLeft (underlying bordisms X) f b c) := by
  change bordisms.comp
    (bordisms.pair (boundaryOps.post (boundaryOps.pair (boundaryOps.ident (underlying bordisms X))
      (compare boundaryGeometry X))
      (bordisms.ketBordism (underlying bordisms X) (underlying bordisms X) f)) b)
        (boundaryOps.post (boundaryOps.unitL (underlying bordisms X)) c) =
    boundaryOps.post (middleMap (underlying bordisms X) (compare boundaryGeometry X))
      (bordisms.comp (bordisms.pair (bordisms.ketBordism (underlying bordisms X) (underlying bordisms X) f) b)
        (boundaryOps.post (boundaryOps.unitL (underlying bordisms X)) c))
  erw [← boundaryGeometry.action.post_comp,boundaryGeometry.action.pair,boundaryGeometry.action.ident]
  rfl

theorem post_dagger_cancel {A C D : Obj} (q : boundaryOps.Iso C D) (f g : bordisms.Hom A C) :
    bordisms.comp (bordisms.dag (boundaryOps.post q f)) (boundaryOps.post q g) =
      bordisms.comp (bordisms.dag f) g := by
  have he := boundaryGeometry.action.comp_relabel q (bordisms.dag f) g
  change bordisms.comp (bordisms.dag (boundaryOps.post q (bordisms.dag (bordisms.dag f))))
    (boundaryOps.post q g) =
    bordisms.comp (bordisms.dag f) g at he
  rw [bordisms.invol] at he
  exact he

/-- The exact left-contraction identity for the presentation by formal conjugates. -/
theorem contractLeft (X : FormalBoundary Obj) (f g b c d e : (source boundaryGeometry).Hom X X) :
    (source boundaryGeometry).comp ((source boundaryGeometry).dag ((ops conjugation₂).insertLeft X f b c))
      ((ops conjugation₂).post ((ops conjugation₂).exchangeOuterLeft X ((source boundaryGeometry).bar X))
        ((ops conjugation₂).insertLeft X g d e)) =
      (source boundaryGeometry).comp ((source boundaryGeometry).dag ((source boundaryGeometry).comp b c))
        ((source boundaryGeometry).comp ((source boundaryGeometry).comp g ((source boundaryGeometry).dag f))
          ((source boundaryGeometry).comp d e)) := by
  change bordisms.comp (bordisms.dag ((ops conjugation₂).insertLeft X f b c))
    (boundaryOps.post (boundaryOps.exchangeOuterLeft (underlying bordisms X) (underlying bordisms X.bar))
      ((ops conjugation₂).insertLeft X g d e)) =
    bordisms.comp (bordisms.dag (bordisms.comp b c)) (bordisms.comp (bordisms.comp g (bordisms.dag f))
      (bordisms.comp d e))
  rw [insertLeft_compare conjugation₂,insertLeft_compare conjugation₂]
  erw [post_exchangeOuterLeft_natural boundaryGeometry,post_dagger_cancel (boundaryGeometry := boundaryGeometry)]
  exact conjugation₂.diagrams.left (underlying bordisms X) f g b c d e

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
