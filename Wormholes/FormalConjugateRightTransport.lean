module

public import Wormholes.FormalConjugateTheory

/-!
# Transport of right insertions along a conjugate-boundary identification
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a})
  {A C D A' C' D' : Obj}

/-- Change both boundary identifications of an arrow. -/
def rightChange (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') (f : bordisms.Hom A C) :
    bordisms.Hom A' C' :=
  boundaryOps.post v (boundaryOps.pre u f)

include boundaryGeometry

theorem rightChange_comp (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') (w : boundaryOps.Iso D D')
    (g : bordisms.Hom C D) (f : bordisms.Hom A C) :
    bordisms.comp (rightChange v w g) (rightChange u v f) = rightChange u w (bordisms.comp g f) := by
  unfold rightChange
  change bordisms.tracePairingData.comp (boundaryOps.post w (boundaryOps.pre v g))
    (boundaryOps.post v (boundaryOps.pre u f)) =
    boundaryOps.post w (boundaryOps.pre u (bordisms.tracePairingData.comp g f))
  exact (boundaryGeometry.action.post_comp w (boundaryOps.pre v g) (boundaryOps.post v (boundaryOps.pre u
    f))).trans
    (congrArg (boundaryOps.post w) ((boundaryGeometry.action.comp_relabel v g (boundaryOps.pre u f)).trans
      (boundaryGeometry.action.comp_pre u g f)))

theorem rightChange_dag (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') (f : bordisms.Hom A C) :
    bordisms.dag (rightChange u v f) = rightChange v u (bordisms.dag f) := by
  change boundaryOps.pre v (boundaryOps.post u (bordisms.dag f)) = boundaryOps.post u (boundaryOps.pre v
    (bordisms.dag f))
  exact (boundaryGeometry.action.post_pre u v (bordisms.dag f)).symm

theorem rightChange_pair {V W V' W' : Obj}
    (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') (w : boundaryOps.Iso V V') (z : boundaryOps.Iso W W')
    (f : bordisms.Hom A C) (g : bordisms.Hom V W) :
    rightChange (boundaryOps.pair u w) (boundaryOps.pair v z) (bordisms.pair f g) =
      bordisms.pair (rightChange u v f) (rightChange w z g) :=
  boundaryGeometry.action.simultaneous_pair u w v z f g

theorem rightChange_surjective (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') :
    Function.Surjective (rightChange u v : bordisms.Hom A C → bordisms.Hom A' C') :=
  (boundaryGeometry.action.post_equiv v).surjective.comp (boundaryGeometry.action.pre_equiv u).surjective

theorem rightChange_unitor (q : boundaryOps.Iso A C) (f : bordisms.Hom A A) :
    rightChange q (boundaryOps.pair q (boundaryOps.ident bordisms.empty))
      (boundaryOps.post (boundaryOps.unitR A) f) =
      boundaryOps.post (boundaryOps.unitR C) (rightChange q q f) := by
  unfold rightChange
  erw [← boundaryGeometry.action.post_pre, ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.unitR_natural, boundaryGeometry.action.comp]
  rfl

/-- The comparison changes both occurrences of the conjugate boundary. -/
def rightComparison (q : boundaryOps.Iso (bordisms.bar A) C) :
    boundaryOps.Iso (bordisms.disj (bordisms.bar A) (bordisms.disj A (bordisms.bar A)))
      (bordisms.disj C (bordisms.disj A C)) :=
  boundaryOps.pair q (boundaryOps.pair (boundaryOps.ident A) q)

/-- Insert a ket bordism with the conjugate output relabeled by `q`. -/
def rightInsertion (q : boundaryOps.Iso (bordisms.bar A) C) (f : bordisms.Hom A A) (b c : bordisms.Hom C C) :
    bordisms.Hom C (bordisms.disj C (bordisms.disj A C)) :=
  bordisms.comp (bordisms.pair b (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) q)
    (bordisms.ketBordism A A f)))
    (boundaryOps.post (boundaryOps.unitR C) c)

theorem rightInsertion_change (q : boundaryOps.Iso (bordisms.bar A) C) (f : bordisms.Hom A A)
    (b c : bordisms.Hom (bordisms.bar A) (bordisms.bar A)) :
    rightInsertion q f (rightChange q q b) (rightChange q q c) =
      rightChange q (rightComparison q) (boundaryOps.insertRight A f b c) := by
  change _ = rightChange q (rightComparison q)
    (bordisms.comp (bordisms.pair b (bordisms.ketBordism A A f)) (boundaryOps.post (boundaryOps.unitR
      (bordisms.bar A)) c))
  erw [← rightChange_comp boundaryGeometry q (boundaryOps.pair q (boundaryOps.ident bordisms.empty))
    (rightComparison q)]
  unfold rightComparison
  erw [rightChange_pair boundaryGeometry, rightChange_unitor boundaryGeometry]
  unfold rightInsertion rightChange
  erw [boundaryGeometry.action.pre_ident]
  rfl

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
