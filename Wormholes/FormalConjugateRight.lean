module

public import Wormholes.FormalConjugateRightNaturality

/-! # The right contraction on formal conjugates -/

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

theorem insertRight_compare (X : FormalBoundary Obj) (f : (source boundaryGeometry).Hom X X)
    (b c : (source boundaryGeometry).Hom X.bar X.bar) :
    (ops conjugation₂).insertRight X f b c = rightInsertion (compare boundaryGeometry X) f b c := rfl

theorem rightChange_reverse {A C : Obj} (q : boundaryOps.Iso (bordisms.bar A) C)
    (f : bordisms.Hom (bordisms.bar A) (bordisms.disj (bordisms.bar A) (bordisms.disj A (bordisms.bar A)))) :
    boundaryOps.post (boundaryOps.exchangeOuterRight A C) (rightChange q (rightComparison q) f) =
      rightChange q (rightComparison q) (boundaryOps.post (boundaryOps.exchangeOuterRight A (bordisms.bar
        A)) f) := by
  change boundaryOps.post (boundaryOps.exchangeOuterRight A C) (boundaryOps.post (rightOuterMap A q)
    (boundaryOps.pre q f)) =
    boundaryOps.post (rightOuterMap A q) (boundaryOps.pre q (boundaryOps.post (boundaryOps.exchangeOuterRight A
      (bordisms.bar A)) f))
  erw [post_exchangeOuterRight_natural boundaryGeometry,boundaryGeometry.action.post_pre]

/-- The exact right-contraction identity for the presentation by formal conjugates. -/
theorem contractRight (X : FormalBoundary Obj) (f g : (source boundaryGeometry).Hom X X)
    (b c d e : (source boundaryGeometry).Hom ((source boundaryGeometry).bar X)
      ((source boundaryGeometry).bar X)) :
    (source boundaryGeometry).comp ((source boundaryGeometry).dag ((ops conjugation₂).insertRight X f b c))
      ((ops conjugation₂).post ((ops conjugation₂).exchangeOuterRight X ((source boundaryGeometry).bar X))
        ((ops conjugation₂).insertRight X g d e)) =
      (source boundaryGeometry).comp ((source boundaryGeometry).dag ((source boundaryGeometry).comp b c))
        ((source boundaryGeometry).comp ((conjugation conjugation₂).conj ((source boundaryGeometry).comp
          ((source boundaryGeometry).dag g) f))
          ((source boundaryGeometry).comp d e)) := by
  obtain ⟨b₀,rfl⟩ := rightChange_surjective boundaryGeometry (compare boundaryGeometry X)
    (compare boundaryGeometry X) b
  obtain ⟨c₀,rfl⟩ := rightChange_surjective boundaryGeometry (compare boundaryGeometry X)
    (compare boundaryGeometry X) c
  obtain ⟨d₀,rfl⟩ := rightChange_surjective boundaryGeometry (compare boundaryGeometry X)
    (compare boundaryGeometry X) d
  obtain ⟨e₀,rfl⟩ := rightChange_surjective boundaryGeometry (compare boundaryGeometry X)
    (compare boundaryGeometry X) e
  change bordisms.comp (bordisms.dag (rightInsertion (compare boundaryGeometry X) f _ _))
    (boundaryOps.post (boundaryOps.exchangeOuterRight (underlying bordisms X) (underlying bordisms X.bar))
      (rightInsertion (compare boundaryGeometry X) g _ _)) =
    bordisms.comp (bordisms.dag (bordisms.comp (rightChange (compare boundaryGeometry X)
      (compare boundaryGeometry X) b₀)
      (rightChange (compare boundaryGeometry X) (compare boundaryGeometry X) c₀)))
      (bordisms.comp (rightChange (compare boundaryGeometry X) (compare boundaryGeometry X)
        (conjugation₁.conj (bordisms.comp (bordisms.dag g) f)))
        (bordisms.comp (rightChange (compare boundaryGeometry X) (compare boundaryGeometry X) d₀)
          (rightChange (compare boundaryGeometry X) (compare boundaryGeometry X) e₀)))
  erw [rightInsertion_change boundaryGeometry,rightInsertion_change boundaryGeometry,rightChange_reverse
    (boundaryGeometry := boundaryGeometry)]
  erw [rightChange_dag boundaryGeometry,rightChange_comp boundaryGeometry]
  simp only [rightChange_comp boundaryGeometry,rightChange_dag boundaryGeometry]
  exact congrArg (rightChange (compare boundaryGeometry X) (compare boundaryGeometry X))
    (conjugation₂.diagrams.right (underlying bordisms X) f g b₀ c₀ d₀ e₀)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
