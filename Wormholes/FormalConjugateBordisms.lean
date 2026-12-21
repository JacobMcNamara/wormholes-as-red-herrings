module

public import Wormholes.FormalConjugate

/-!
# Bordisms between formal conjugates

In |N⟩_Bord the new output is identified using the comparison for the
incoming boundary. When computing the reflection pairing of two such kets,
the two changes of boundary identification cancel.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a})

/-- Form the ket bordism and apply the comparison to its new output. -/
def ketBordism (X Y : FormalBoundary Obj) : bordisms.Hom (underlying bordisms X) (underlying bordisms Y) ≃
    bordisms.Hom bordisms.empty (bordisms.disj (underlying bordisms Y) (underlying bordisms X.bar)) :=
  (bordisms.ketBordism (underlying bordisms X) (underlying bordisms Y)).trans
    (boundaryGeometry.ketBoundaryIsos.postEquiv (boundaryOps.pair (boundaryOps.ident (underlying bordisms Y))
      (compare boundaryGeometry X)))

theorem ketBordism_apply (X Y : FormalBoundary Obj) (f : bordisms.Hom (underlying bordisms X)
    (underlying bordisms Y)) :
    ketBordism boundaryGeometry X Y f = boundaryOps.post (boundaryOps.pair (boundaryOps.ident
      (underlying bordisms Y)) (compare boundaryGeometry X))
      (bordisms.ketBordism (underlying bordisms X) (underlying bordisms Y) f) := rfl

theorem ketBordism_pairing {X Y : FormalBoundary Obj} (f g : bordisms.Hom (underlying bordisms X)
    (underlying bordisms Y)) :
    bordisms.closed (bordisms.comp (bordisms.dag (ketBordism boundaryGeometry X Y f))
      (ketBordism boundaryGeometry X Y g)) =
      bordisms.bordismTrace (bordisms.comp (bordisms.dag f) g) := by
  have h := boundaryGeometry.action.tracePairing_post (boundaryOps.pair (boundaryOps.ident
    (underlying bordisms Y)) (compare boundaryGeometry X))
    (bordisms.ketBordism _ _ f) (bordisms.ketBordism _ _ g)
  exact (bordisms.bordismTrace_empty _).symm.trans (h.trans ((bordisms.bordismTrace_empty _).trans
    (bordisms.ketBordism_pairing f g)))

/-- Bordisms between formal boundaries. Conjugation squares to the identity on objects by construction. -/
def source : Bordisms Closed (FormalBoundary Obj) where
  Hom X Y := bordisms.Hom (underlying bordisms X) (underlying bordisms Y)
  empty := direct bordisms.empty
  disj X Y := direct (bordisms.disj (underlying bordisms X) (underlying bordisms Y))
  bar := bar
  comp := bordisms.comp
  dag := bordisms.dag
  pair := bordisms.pair
  ketBordism := ketBordism boundaryGeometry
  closed := bordisms.closed
  bordismTrace := bordisms.bordismTrace
  assoc := bordisms.assoc
  invol := bordisms.invol
  reverse := bordisms.reverse
  closed_comp := bordisms.closed_comp
  closed_dag := bordisms.closed_dag
  unit_in := bordisms.unit_in
  interchange := bordisms.interchange
  dag_pair := bordisms.dag_pair
  bordismTrace_empty := bordisms.bordismTrace_empty
  bordismTrace_pair := bordisms.bordismTrace_pair
  cyclic := bordisms.cyclic
  ketBordism_pairing {X Y} := ketBordism_pairing boundaryGeometry (X := X) (Y := Y)

/-- Positive cylinders are unchanged on the underlying spatial manifolds. -/
def collars : (source boundaryGeometry).Cylinders where
  atTime X := cylinders.atTime (underlying bordisms X)
  append X := cylinders.append (underlying bordisms X)
  reflect X := cylinders.reflect (underlying bordisms X)
  union X Y := cylinders.union (underlying bordisms X) (underlying bordisms Y)
  cut := cylinders.cut

theorem thermal : (collars boundaryGeometry).Thermal := fun X => ht (underlying bordisms X)

theorem ketBordism_natural {X Y D F : FormalBoundary Obj}
    (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y))
      (g : bordisms.Hom (underlying bordisms D) (underlying bordisms F))
    (b : bordisms.Hom (underlying bordisms Y) (underlying bordisms D)) :
    bordisms.comp (bordisms.pair g (bordisms.dag (barHom boundaryGeometry (X := X) (Y := Y) f)))
      (ketBordism boundaryGeometry Y D b) =
      ketBordism boundaryGeometry X F (bordisms.comp (bordisms.comp g b) f) := by
  have h : boundaryOps.post (boundaryOps.pair (boundaryOps.ident (underlying bordisms F))
    (compare boundaryGeometry X))
      (boundaryOps.pre (boundaryOps.pair (boundaryOps.ident (underlying bordisms D))
        (compare boundaryGeometry Y))
        (bordisms.pair g (bordisms.dag (conjugation₁.conj f)))) =
      bordisms.pair g (bordisms.dag (barHom boundaryGeometry (X := X) (Y := Y) f)) := by
    erw [boundaryGeometry.action.simultaneous_pair, boundaryGeometry.action.pre_ident,
      boundaryGeometry.action.ident,
      boundaryGeometry.action.post_pre (compare boundaryGeometry X)]
    rfl
  exact (boundaryGeometry.action.natural h (bordisms.ketBordism _ _ b)).symm.trans
    (congrArg (boundaryOps.post (boundaryOps.pair (boundaryOps.ident (underlying bordisms F))
      (compare boundaryGeometry X))) (conjugation₁.natural f g b))

variable {boundaryGeometry} (conjugation₂ : ConjugationConvention boundaryGeometry)

include conjugation₂ in
theorem barHom_cylinder (X : FormalBoundary Obj) (s : ℝ) (hs : 0 < s) :
    barHom boundaryGeometry (X := X) (Y := X) (cylinders.atTime (underlying bordisms X) s hs) =
      cylinders.atTime (underlying bordisms X.bar) s hs := by
  cases X with
  | direct A =>
    exact (barHom_direct (boundaryGeometry := boundaryGeometry) (cylinders.atTime A s hs)).trans
      (conjugation₁.cylinder A s hs)
  | formalConjugate A =>
    change boundaryOps.post (boundaryGeometry.action.inv (boundaryOps.double A))
      (boundaryOps.pre (boundaryGeometry.action.inv (boundaryOps.double A))
        (conjugation₁.conj (cylinders.atTime (bordisms.bar A) s hs))) =
      cylinders.atTime A s hs
    erw [← conjugation₁.cylinder A s hs, ← conjugation₂.conjugation.double, ← boundaryGeometry.action.simultaneous_comp,
      boundaryGeometry.action.inv_comp, boundaryGeometry.action.pre_ident, boundaryGeometry.action.ident]

/-- Conjugation on the displayed source uses the comparison at both ends. -/
def conjugation (conjugation₂ : ConjugationConvention boundaryGeometry) :
    Conjugation (collars boundaryGeometry) where
  conj {X Y} := barHom boundaryGeometry (X := X) (Y := Y)
  cylinder := barHom_cylinder conjugation₂
  natural {X Y D F} := ketBordism_natural boundaryGeometry (X := X) (Y := Y) (D := D) (F := F)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
