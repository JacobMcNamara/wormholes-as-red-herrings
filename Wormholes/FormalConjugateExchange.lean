module

public import Wormholes.FormalConjugateGeometry
public import Wormholes.FormalConjugateCoherence

/-!
# A single twisted exchange suffices for both choices of label
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

/-- On a preparation the twist on one leg agrees with the twist on
the other. Thus exchanging twice acts trivially on every preparation. -/
theorem swap_twice (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A C : Obj}
    (w : bordisms.Hom bordisms.empty (bordisms.disj A C)) :
    boundaryOps.post (boundaryOps.twistedSwap C A) (boundaryOps.post (boundaryOps.twistedSwap A C) w) = w := by
  erw [HermitianStructure.twisted_swap boundaryGeometry w, BoundaryOps.twistedSwap, boundaryGeometry.action.comp,
    ← boundaryGeometry.action.comp (boundaryOps.pair _ _), ← boundaryGeometry.carrier.pair_comp,
      boundaryGeometry.twist_invol,
    boundaryGeometry.carrier.ident_comp, boundaryGeometry.carrier.pair_ident, boundaryGeometry.action.ident,
    ← boundaryGeometry.action.comp, boundaryGeometry.carrier.swap_invol, boundaryGeometry.action.ident]

theorem ketBordism_direct {A C : Obj} (f : bordisms.Hom A C) :
    ketBordism boundaryGeometry (direct A) (direct C) f = bordisms.ketBordism A C f := by
  change boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (boundaryOps.ident (bordisms.bar A)))
    (bordisms.ketBordism A C f) = _
  erw [boundaryGeometry.carrier.pair_ident, boundaryGeometry.action.ident]

include conjugation₂ in
theorem direct_exchange {A : Obj} (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.twistedSwap A (bordisms.bar A)) (bordisms.ketBordism A A f) =
      ketBordism boundaryGeometry (formalConjugate A) (formalConjugate A)
        (conjugation₁.conj (bordisms.dag f)) := by
  change _ = boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar A))
    (boundaryGeometry.action.inv (boundaryOps.double A)))
    (bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation₁.conj (bordisms.dag f)))
  erw [← conjugation₂.diagrams.exchange, BoundaryOps.exchange, boundaryGeometry.action.comp (boundaryOps.pair _
    (boundaryOps.double A)),
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.action.inv_comp,
      boundaryGeometry.carrier.ident_comp,
    boundaryGeometry.carrier.pair_ident, boundaryGeometry.action.ident]
  rfl

include conjugation₂ in
theorem conjugate_barHom (hc : Coherent boundaryGeometry) {A : Obj} (f : bordisms.Hom (bordisms.bar A)
    (bordisms.bar A)) :
    conjugation₁.conj (barHom boundaryGeometry (X := formalConjugate A) (Y := formalConjugate A) f) = f := by
  let g := barHom boundaryGeometry (X := formalConjugate A) (Y := formalConjugate A) f
  exact (barHom_direct (boundaryGeometry := boundaryGeometry) (A := A) (C := A) g).symm.trans
    (barHom_twice conjugation₂ hc (X := formalConjugate A) (Y := formalConjugate A) f)

include conjugation₂ in
theorem formalConjugate_exchange (hc : Coherent boundaryGeometry) {A : Obj} (f : bordisms.Hom (bordisms.bar A)
    (bordisms.bar A)) :
    boundaryOps.post (boundaryOps.twistedSwap (bordisms.bar A) A) (ketBordism boundaryGeometry
      (formalConjugate A) (formalConjugate A) f) =
      bordisms.ketBordism A A (barHom boundaryGeometry (X := formalConjugate A) (Y := formalConjugate A)
        (bordisms.dag f)) := by
  let g : bordisms.Hom A A := barHom boundaryGeometry (X := formalConjugate A) (Y := formalConjugate A)
    (bordisms.dag f)
  have hg : conjugation₁.conj (bordisms.dag g) = f := by
    erw [conjugation₂.conjugation.dagger, conjugate_barHom conjugation₂ hc (bordisms.dag f)]
    exact bordisms.invol f
  have h := direct_exchange conjugation₂ g
  rw [hg] at h
  erw [← h, swap_twice boundaryGeometry]

theorem exchange (hc : Coherent boundaryGeometry) (X : FormalBoundary Obj) (f :
    (source boundaryGeometry).Hom X X) :
    (ops conjugation₂).post ((ops conjugation₂).exchange X) ((source boundaryGeometry).ketBordism X X f) =
      (source boundaryGeometry).ketBordism X.bar X.bar ((conjugation conjugation₂).conj
        ((source boundaryGeometry).dag f)) := by
  cases X with
  | direct A =>
    change boundaryOps.post (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (bordisms.bar A))
      (boundaryOps.ident A))
        (boundaryOps.twistedSwap A (bordisms.bar A))) (ketBordism boundaryGeometry (direct A) (direct A) f) =
      ketBordism boundaryGeometry (formalConjugate A) (formalConjugate A)
        (barHom boundaryGeometry (X := direct A) (Y := direct A) (bordisms.dag f))
    erw [boundaryGeometry.carrier.pair_ident, boundaryGeometry.carrier.ident_comp, ketBordism_direct,
      barHom_direct]
    exact direct_exchange conjugation₂ f
  | formalConjugate A =>
    change boundaryOps.post (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A)
      (boundaryOps.ident (bordisms.bar A)))
        (boundaryOps.twistedSwap (bordisms.bar A) A)) (ketBordism boundaryGeometry (formalConjugate A)
          (formalConjugate A) f) =
      ketBordism boundaryGeometry (direct A) (direct A)
        (barHom boundaryGeometry (X := formalConjugate A) (Y := formalConjugate A) (bordisms.dag f))
    erw [boundaryGeometry.carrier.pair_ident, boundaryGeometry.carrier.ident_comp, ketBordism_direct]
    exact formalConjugate_exchange conjugation₂ hc f

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
