module

public import Wormholes.BUKetPair
public import Wormholes.KetBordismDisjointUnion

/-!
# The order of the conjugate boundary components in (3.31)

For f ∶ A → B and g ∶ C → V, nesting the coevaluations places
C̄ before Ā. Exchange them before identifying Ā ⊔ C̄ with the
conjugate of A ⊔ C. This gives exactly the boundary identification
for |f ⊔ g⟩_Bord.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry.ConjugationLaws

set_option maxHeartbeats 45000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {boundaryGeometry :
    boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj)

/-- The identification C̄ ⊔ Ā ≅ overline(A ⊔ C) in the order given by the nested coevaluations. -/
def conjugateTensorAfterSwap (A C : Obj) :
    boundaryOps.Iso (disjointUnion.obj (kets.bar C) (kets.bar A)) (kets.bar (disjointUnion.obj A C)) :=
  boundaryOps.comp (h.conjugationTensorator A C) (boundaryOps.swap (kets.bar C) (kets.bar A))

theorem conjugateTensorAfterSwap_natural {A B C V : Obj} (f : bordisms.Hom A B) (g : bordisms.Hom C V) :
    boundaryOps.post (h.conjugateTensorAfterSwap B V) (boundaryOps.pre (h.conjugateTensorAfterSwap A C)
      (disjointUnion.pair (conj g) (conj f))) =
      conj (disjointUnion.pair f g) := by
  rw [conjugateTensorAfterSwap, conjugateTensorAfterSwap, boundaryGeometry.action.simultaneous_comp,
    boundaryGeometry.swap, h.monoidal]

/-- After exchanging the two conjugate factors the nested formula gives the boundary identification for the disjoint union. -/
theorem ketTensorIso_eq_nest (A B C V : Obj) :
    h.ketTensorIso A B C V =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B V))
        (h.conjugateTensorAfterSwap A C))
        (boundaryOps.nestRelabel B (kets.bar A) V (kets.bar C)) := by
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ :=
    (boundaryGeometry.carrier.tensor (disjointUnion.obj B (kets.bar A))
      (disjointUnion.obj V (kets.bar C))).symm.surjective z
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor B (kets.bar A)).symm.surjective z
    all_goals simp [ketTensorIso, ketPermutation, conjugateTensorAfterSwap, nestRelabel,
      boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident]
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor V (kets.bar C)).symm.surjective z
    all_goals simp [ketTensorIso, ketPermutation, conjugateTensorAfterSwap, nestRelabel,
      boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident]

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry.ConjugationLaws
