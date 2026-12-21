module

public import Wormholes.CylinderContractionOrders
public import Wormholes.ConjugateKetBoundaryBordism

/-!
# Two gluing identities for positive cylinders

Form the disjoint union of |C_A(s)⟩_Bord with C_A(2t). Exchange
the outer copies of A, apply θ_{Ā} to the middle component, and
glue to the dagger of the original bordism. The result is C_A(2s+4t).

For the other order take C_{Ā}(2t) ⊔ |C_A(s)⟩_Bord. Exchange
the two copies of Ā, with θ_{Ā} on the Ā of the ket bordism.
The result after gluing is C_{Ā}(2s+4t).

`CylinderContractions` records these two identities. From them we
deduce the corresponding identities for arbitrary self-bordisms.
The latter give the conjugate equations for (8.9) on the images
of Hilbert–Schmidt projectors.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- Conjugation on the self-bordisms in the two contractions. -/
def Conjugation.forContraction (h : boundaryGeometry.ConjugationLaws conjugation.conj)
    (comp : ∀ {A} (f g : bordisms.Hom A A), conjugation.conj (bordisms.comp f g) =
      bordisms.comp (conjugation.conj f) (conjugation.conj g)) :
    BoundaryOps.BoundaryGeometry.ConjugationForContraction (cylinders.ketBordisms ht conjugation) where
  conj := conjugation.conj
  cyl := by
    intro A t ht
    change conjugation.conj (cylinders.cyl A t) = cylinders.cyl (bordisms.bar A) t
    rw [cylinders.cyl_pos _ _ ht, cylinders.cyl_pos _ _ ht, conjugation.cylinder]
  comp := comp
  dag := h.dagger
  slide a b c := conjugation.natural b a c

open BoundaryOps.BoundaryGeometry

/-- The two contractions with cylinder parameters s,t > 0. -/
structure CylinderContractions (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) : Prop where
  left : ∀ A, (boundaryGeometry.leftContraction A).CylinderIdentity
  right : ∀ (L : ConjugationForContraction (cylinders.ketBordisms ht conjugation)) A,
    (boundaryGeometry.rightContraction L A).CylinderIdentity

namespace CylinderContractions
variable (T : CylinderContractions boundaryGeometry)

/-- Factor off short cylinders and use the behavior of ket bordisms
under conjugation, composition and change of boundary identifications. -/
theorem contractions (T : CylinderContractions boundaryGeometry) (h : boundaryGeometry.ConjugationLaws
    conjugation.conj)
    (comp : ∀ {A} (f g : bordisms.Hom A A), conjugation.conj (bordisms.comp f g) =
      bordisms.comp (conjugation.conj f) (conjugation.conj g))
    (flip : ∀ A (f : bordisms.Hom A A), boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f))) :
        Contractions boundaryOps where
  exchange := flip
  left A f g b c d e := (boundaryGeometry.leftContraction A).of_cylinderIdentity boundaryGeometry
    (T.left A) f g b c d e
  right := by
    intro A f g b c d e
    let L := Conjugation.forContraction h comp
    have hd : bordisms.dag (conjugation.conj (bordisms.dag f)) = conjugation.conj f := by
      erw [h.dagger, bordisms.invol]
    erw [comp (bordisms.dag g) f, ← hd]
    exact (boundaryGeometry.rightContraction L A).of_cylinderIdentity boundaryGeometry (T.right L A) f g b c d e

end CylinderContractions

end Bordisms
end Wormholes
