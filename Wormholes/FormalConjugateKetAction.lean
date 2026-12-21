module

public import Wormholes.FormalConjugateGeometry

/-! # Naturality of the ket bordism under boundary isomorphisms -/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)

/-- Conjugate an identification and transport its source and target labels. -/
def conjugateIso {X Y : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y) :
    (ops conjugation₂).Iso X.bar Y.bar :=
  boundaryOps.comp (compare boundaryGeometry Y) (boundaryOps.comp (conjugation₂.ketLaws.iso u)
    (boundaryGeometry.action.inv (compare boundaryGeometry X)))

theorem carrier_inv_apply {A C : Obj} (u : boundaryOps.Iso A C) (x : boundaryGeometry.carrier.carrier A) :
    boundaryGeometry.carrier.map (boundaryGeometry.action.inv u) (boundaryGeometry.carrier.map u x) = x := by
  have he := congrArg (fun v => boundaryGeometry.carrier.map v x) (boundaryGeometry.action.inv_comp u)
  simpa only [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he

theorem inv_ident (A : Obj) : boundaryGeometry.action.inv (boundaryOps.ident A) = boundaryOps.ident A := by
  have he := boundaryGeometry.action.inv_comp (boundaryOps.ident A)
  rwa [boundaryGeometry.carrier.comp_ident] at he

include boundaryGeometry in
theorem pair_slide {A C D F : Obj} (u : boundaryOps.Iso A C) (v : boundaryOps.Iso D F) :
    boundaryOps.comp (boundaryOps.pair (boundaryOps.ident C) v) (boundaryOps.pair u (boundaryOps.ident D)) =
      boundaryOps.comp (boundaryOps.pair u (boundaryOps.ident F)) (boundaryOps.pair (boundaryOps.ident A)
        v) := by
  rw [← boundaryGeometry.carrier.pair_comp, ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.ident_comp, boundaryGeometry.carrier.comp_ident,
      boundaryGeometry.carrier.comp_ident, boundaryGeometry.carrier.ident_comp]

theorem pair_compare_cancel {A A' C C' : Obj} (V : Obj) (u : boundaryOps.Iso A A')
    (w : boundaryOps.Iso A C) (v : boundaryOps.Iso C C') :
    boundaryOps.comp (boundaryOps.pair (boundaryOps.ident V) v) (boundaryOps.pair (boundaryOps.ident V) w) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident V) (boundaryOps.comp v (boundaryOps.comp w
        (boundaryGeometry.action.inv u))))
        (boundaryOps.pair (boundaryOps.ident V) u) := by
  rw [← boundaryGeometry.carrier.pair_comp, ← boundaryGeometry.carrier.pair_comp]
  simp only [boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.inv_comp,
    boundaryGeometry.carrier.comp_ident]

theorem ketBordism_post {X Y V : FormalBoundary Obj} (u : (ops conjugation₂).Iso Y V)
    (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y)) :
    ketBordism boundaryGeometry X V (boundaryOps.post u f) =
      boundaryOps.post (boundaryOps.pair u (boundaryOps.ident (underlying bordisms X.bar)))
        (ketBordism boundaryGeometry X Y f) := by
  change boundaryOps.Iso (underlying bordisms Y) (underlying bordisms V) at u
  erw [ketBordism_apply boundaryGeometry X V]
  erw [conjugation₂.ketLaws.post]
  erw [ketBordism_apply, ← boundaryGeometry.action.comp, ← boundaryGeometry.action.comp]
  congr 1
  exact pair_slide (boundaryGeometry := boundaryGeometry) u (compare boundaryGeometry X)

theorem ketBordism_pre {X Y V : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y)
    (f : bordisms.Hom (underlying bordisms X) (underlying bordisms V)) :
    ketBordism boundaryGeometry Y V (boundaryOps.pre u f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident (underlying bordisms V))
        (conjugateIso conjugation₂ u)) (ketBordism boundaryGeometry X V f) := by
  change boundaryOps.Iso (underlying bordisms X) (underlying bordisms Y) at u
  erw [ketBordism_apply boundaryGeometry Y V]
  erw [conjugation₂.ketLaws.pre]
  erw [ketBordism_apply, ← boundaryGeometry.action.comp, ← boundaryGeometry.action.comp]
  congr 1
  exact pair_compare_cancel (boundaryGeometry := boundaryGeometry) (underlying bordisms V)
    (compare boundaryGeometry X) (conjugation₂.ketLaws.iso u) (compare boundaryGeometry Y)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
