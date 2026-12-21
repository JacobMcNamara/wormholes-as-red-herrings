module

public import Wormholes.KetBordismBoundaryIso

/-!
# Partial duality and disjoint union of bordisms

For f ∶ A → B and g ∶ X → C ⊔ D, pass D to the incoming
boundary as D̄. Doing so on f ⊔ g agrees, up to reassociation,
with taking the disjoint union of f and the bordism X ⊔ D̄ → C
obtained from g. This follows by comparing the ket bordisms
in (3.31). The identity on cylinders is a special case.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry.ConjugationLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {boundaryGeometry :
    boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj) (b : h.KetLaws)

include h b

/-- Partial duality for D commutes with disjoint union on the left by f. -/
theorem dualizeRightOutput_pair {A B X C D : Obj} (f : bordisms.Hom A B)
    (g : bordisms.Hom X (disjointUnion.obj C D)) :
    boundaryGeometry.ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj A X) (disjointUnion.obj B C) D
        (boundaryOps.post (boundaryOps.reassoc B C D) (disjointUnion.pair f g)) =
      boundaryOps.pre (boundaryOps.reassoc A X (kets.bar D))
        (disjointUnion.pair f (boundaryGeometry.ketBoundaryIsos.dualizeRightOutput X C D g)) := by
  apply (kets.ketBordism (disjointUnion.obj (disjointUnion.obj A X) (kets.bar D))
    (disjointUnion.obj B C)).injective
  rw [KetBoundaryIsos.dualizeRightOutput_apply, Equiv.apply_symm_apply, b.post, b.pre]
  apply (boundaryGeometry.action.pre_equiv (boundaryOps.unitL spatial.empty)).injective
  simp only [← boundaryGeometry.action.post_pre, b.pair]
  rw [KetBoundaryIsos.dualizeRightOutput_apply, Equiv.apply_symm_apply]
  dsimp only [BoundaryGeometry.ketBoundaryIsos, BoundaryAction.ketBoundaryIsos]
  have hp :
      disjointUnion.pair (kets.ketBordism A B f)
          (boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (boundaryGeometry.toConjugateKetBoundary
            X D))
            (boundaryOps.post (boundaryOps.assoc C D (kets.bar X)) (kets.ketBordism X (disjointUnion.obj C
              D) g))) =
        boundaryOps.post (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B (kets.bar A)))
          (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident C) (boundaryGeometry.toConjugateKetBoundary
            X D)) (boundaryOps.assoc C D (kets.bar X))))
          (disjointUnion.pair (kets.ketBordism A B f) (kets.ketBordism X (disjointUnion.obj C D) g)) := by
    rw [boundaryGeometry.action.pair, boundaryGeometry.action.ident, boundaryGeometry.action.comp]
  rw [hp]
  simp only [← boundaryGeometry.action.comp]
  exact congrArg (fun u => boundaryOps.post u (disjointUnion.pair (kets.ketBordism A B f)
    (kets.ketBordism X (disjointUnion.obj C D) g)))
    (h.dualizeRightOutput_boundaryIso b A B X C D)

/-- Specialize to endomorphisms of A and B ⊔ C. -/
theorem dualityOnEndomorphismPairs (A B C : Obj) : boundaryGeometry.ketBoundaryIsos.DualityOnEndomorphismPairs
    A B C := by
  intro f g
  exact h.dualizeRightOutput_pair b f g

/-- Specialize to C_A(t) and C_{B ⊔ C}(t), t > 0. -/
theorem dualityOnCylinderPairs (A B C : Obj) : boundaryGeometry.ketBoundaryIsos.DualityOnCylinderPairs A B C :=
  (h.dualityOnEndomorphismPairs b A B C).cylinder

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry.ConjugationLaws
