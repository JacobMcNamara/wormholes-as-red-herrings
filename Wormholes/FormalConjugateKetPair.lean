module

public import Wormholes.FormalConjugateKetAction
public import Wormholes.FormalConjugateKetCancel

/-! # Cancellation of label comparisons in the ket bordism of a disjoint union -/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)

def pairIso (X Y D F : FormalBoundary Obj) :
    boundaryOps.Iso (bordisms.disj (bordisms.disj (underlying bordisms Y) (underlying bordisms X.bar))
      (bordisms.disj (underlying bordisms F) (underlying bordisms D.bar)))
      (bordisms.disj (bordisms.disj (underlying bordisms Y) (underlying bordisms F))
        (bordisms.bar (bordisms.disj (underlying bordisms X) (underlying bordisms D)))) :=
  boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (bordisms.disj (underlying bordisms Y)
    (underlying bordisms F))) (mu conjugation₂ X D))
    (boundaryOps.ketPermutation (underlying bordisms Y) (underlying bordisms X.bar) (underlying bordisms F)
      (underlying bordisms D.bar))

theorem pairIso_cancel (X Y D F : FormalBoundary Obj) :
    boundaryOps.comp (pairIso conjugation₂ X Y D F)
      (boundaryOps.pair (boundaryOps.pair (boundaryOps.ident (underlying bordisms Y))
        (compare boundaryGeometry X))
        (boundaryOps.pair (boundaryOps.ident (underlying bordisms F)) (compare boundaryGeometry D))) =
      conjugation₂.conjugation.ketTensorIso (underlying bordisms X) (underlying bordisms Y)
        (underlying bordisms D) (underlying bordisms F) := by
  exact BoundaryOps.ketPermutation_cancel boundaryGeometry (underlying bordisms Y) (underlying bordisms F)
    (compare boundaryGeometry X) (compare boundaryGeometry D) (conjugation₂.conjugation.conjugationTensorator
      (underlying bordisms X) (underlying bordisms D))

theorem ketBordism_pair {X Y D F : FormalBoundary Obj}
    (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y))
      (g : bordisms.Hom (underlying bordisms D) (underlying bordisms F)) :
    boundaryOps.pre (boundaryOps.unitL bordisms.empty)
      (ketBordism boundaryGeometry ((source boundaryGeometry).disj X D) ((source boundaryGeometry).disj Y F)
        (bordisms.pair f g)) =
    boundaryOps.post (pairIso conjugation₂ X Y D F) (bordisms.pair (ketBordism boundaryGeometry X Y f)
      (ketBordism boundaryGeometry D F g)) := by
  have hb : ketBordism boundaryGeometry ((source boundaryGeometry).disj X D)
    ((source boundaryGeometry).disj Y F) (bordisms.pair f g) =
      bordisms.ketBordism (bordisms.disj (underlying bordisms X) (underlying bordisms D))
        (bordisms.disj (underlying bordisms Y) (underlying bordisms F)) (bordisms.pair f g) := by
    change boundaryOps.post (boundaryOps.pair (boundaryOps.ident _) (boundaryOps.ident _)) _ = _
    erw [boundaryGeometry.carrier.pair_ident, boundaryGeometry.action.ident]
    rfl
  have hp := boundaryGeometry.action.pair
    (boundaryOps.pair (boundaryOps.ident (underlying bordisms Y)) (compare boundaryGeometry X))
    (boundaryOps.pair (boundaryOps.ident (underlying bordisms F)) (compare boundaryGeometry D))
    (bordisms.ketBordism (underlying bordisms X) (underlying bordisms Y) f)
      (bordisms.ketBordism (underlying bordisms D) (underlying bordisms F) g)
  have hc := boundaryGeometry.action.comp (pairIso conjugation₂ X Y D F)
    (boundaryOps.pair (boundaryOps.pair (boundaryOps.ident (underlying bordisms Y)) (compare boundaryGeometry X))
      (boundaryOps.pair (boundaryOps.ident (underlying bordisms F)) (compare boundaryGeometry D)))
    (bordisms.pair (bordisms.ketBordism (underlying bordisms X) (underlying bordisms Y) f)
      (bordisms.ketBordism (underlying bordisms D) (underlying bordisms F) g))
  have he := congrArg (fun q => boundaryOps.post q
    (bordisms.pair (bordisms.ketBordism (underlying bordisms X) (underlying bordisms Y) f)
      (bordisms.ketBordism (underlying bordisms D) (underlying bordisms F) g)))
    (pairIso_cancel conjugation₂ X Y D F)
  exact (congrArg (boundaryOps.pre (boundaryOps.unitL bordisms.empty)) hb).trans
    ((conjugation₂.ketLaws.pair f g).trans (he.symm.trans
      (hc.trans (congrArg (boundaryOps.post (pairIso conjugation₂ X Y D F)) hp))))

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
