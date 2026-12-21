module

public import Wormholes.BordismCollars
public import Wormholes.BoundaryGeometry

/-!
# Source diagrams needed beyond naturality and the carrier equations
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

/-- The exchange identity for |f⟩_Bord and the two contraction identities
on (A ⊔ Ā) ⊔ A and Ā ⊔ (A ⊔ Ā). These are identities of bordisms
before evaluating the partition function. -/
structure Contractions (boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)) : Prop where
  exchange : ∀ A (f : bordisms.Hom A A),
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f))
  left : ∀ A (f g b c d e : bordisms.Hom A A),
    bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f b c))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (bordisms.bar A)) (boundaryOps.insertLeft A g d e)) =
        bordisms.comp (bordisms.dag (bordisms.comp b c)) (bordisms.comp (bordisms.comp g (bordisms.dag f))
          (bordisms.comp d e))
  right : ∀ A (f g : bordisms.Hom A A) (b c d e : bordisms.Hom (bordisms.bar A) (bordisms.bar A)),
    bordisms.comp (bordisms.dag (boundaryOps.insertRight A f b c))
      (boundaryOps.post (boundaryOps.exchangeOuterRight A (bordisms.bar A)) (boundaryOps.insertRight A g d e)) =
        bordisms.comp (bordisms.dag (bordisms.comp b c)) (bordisms.comp (conjugation.conj (bordisms.comp
          (bordisms.dag g) f)) (bordisms.comp d e))

/-- Build the gluing calculus using the conjugation already present
on the original bordisms. -/
def Contractions.gluing (c : Contractions boundaryOps) (L : boundaryOps.BoundaryAction) :
    boundaryOps.Gluing where
  post_comp := L.post_comp
  conj := conjugation.conj
  cylinder := by
    intro A s hs
    change conjugation.conj (cylinders.cyl A s) = cylinders.cyl (bordisms.bar A) s
    rw [cylinders.cyl_pos _ _ hs, cylinders.cyl_pos _ _ hs, conjugation.cylinder]
  slide := conjugation.natural
  exchange := c.exchange
  contractLeft := c.left
  contractRight := c.right

/-- Remaining source identities after assembling the boundary groupoid,
the cylinder semigroups and the conjugation. -/
structure Diagrams (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) extends Contractions boundaryOps where
  conjugateKetBoundaryNatural : boundaryGeometry.ketBoundaryIsos.ConjugateKetBoundaryNatural
    (toContractions.gluing boundaryGeometry.action)
  trace : boundaryOps.TraceSwap
  dualityOnCylinders : ∀ A C D, boundaryGeometry.ketBoundaryIsos.DualityOnCylinderPairs A C D

namespace Diagrams
variable {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (Y : Diagrams boundaryGeometry)

def laws : boundaryOps.SymmetricLaws :=
  boundaryGeometry.symmetricLaws (Y.toContractions.gluing boundaryGeometry.action) (cylinders.collars_pair ht)
    Y.conjugateKetBoundaryNatural Y.trace (fun A D => Y.dualityOnCylinders A A D)

theorem dualityOnCylinderPairs (A C D : Obj) : Y.laws.ketBoundaryIsos.DualityOnCylinderPairs A C D :=
  Y.dualityOnCylinders A C D

end Diagrams

end Bordisms
end Wormholes
