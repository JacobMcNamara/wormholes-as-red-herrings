module

public import Wormholes.BoundaryOps
public import Wormholes.PartialComposition

/-!
# From |N⟩_Bord to partial composition

For N : X ⟶ A ⊔ C form |N⟩_Bord by (3.31). On the outgoing
boundary A ⊔ C ⊔ X̄, use the isomorphism C ⊔ X̄ ≅ (X ⊔ C̄)̄ and
invert (3.31) to get a bordism X ⊔ C̄ ⟶ A. Interchanging A and C
gives the second identification. Preservation of the trace pairing
(3.32) gives the unitaries used in §7.2.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

/-- The action of unitary isomorphisms on the outgoing boundary,
preservation of (3.29), and the isomorphism C ⊔ X̄ ≅ (X ⊔ C̄)̄. -/
structure KetBoundaryIsos (boundaryOps : BoundaryOps.{i} kets) where
  post_equiv : ∀ {A B C} (u : boundaryOps.Iso B C), Function.Bijective (boundaryOps.post (A := A) u)
  tracePairing_post : ∀ {A B C} (u : boundaryOps.Iso B C) (f g : bordisms.Hom A B),
    bordisms.tracePairing (boundaryOps.post u f) (boundaryOps.post u g) = bordisms.tracePairing f g
  toConjugateKetBoundary : ∀ X C, boundaryOps.Iso (disjointUnion.obj C (kets.bar X))
    (kets.bar (disjointUnion.obj X (kets.bar C)))

namespace KetBoundaryIsos

variable {boundaryOps : BoundaryOps.{i} kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)

/-- The bijection on bordisms induced by a boundary identification. -/
def postEquiv {A B C : Obj} (u : boundaryOps.Iso B C) : bordisms.Hom A B ≃ bordisms.Hom A C :=
  Equiv.ofBijective (boundaryOps.post u) (ketBoundaryIsos.post_equiv u)

@[simp]
theorem postEquiv_apply {A B C : Obj} (u : boundaryOps.Iso B C) (f : bordisms.Hom A B) :
    ketBoundaryIsos.postEquiv u f = boundaryOps.post u f := rfl

/-- Partial duality on C sends a bordism X → A ⊔ C to one from X ⊔ C̄ to A. -/
def dualizeRightOutput (X A C : Obj) : bordisms.Hom X (disjointUnion.obj A C) ≃
    bordisms.Hom (disjointUnion.obj X (kets.bar C)) A :=
  (kets.ketBordism X (disjointUnion.obj A C)).trans
    ((ketBoundaryIsos.postEquiv (boundaryOps.assoc A C (kets.bar X))).trans
      ((ketBoundaryIsos.postEquiv (boundaryOps.pair (boundaryOps.ident A)
        (ketBoundaryIsos.toConjugateKetBoundary X C))).trans
        (kets.ketBordism (disjointUnion.obj X (kets.bar C)) A).symm))

theorem dualizeRightOutput_apply {X A C : Obj} (f : bordisms.Hom X (disjointUnion.obj A C)) :
    ketBoundaryIsos.dualizeRightOutput X A C f = (kets.ketBordism (disjointUnion.obj X (kets.bar C)) A).symm
      (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (ketBoundaryIsos.toConjugateKetBoundary X C))
        (boundaryOps.post (boundaryOps.assoc A C (kets.bar X)) (kets.ketBordism X (disjointUnion.obj A C)
          f))) := rfl

/-- Partial duality on C preserves the trace pairing. -/
theorem tracePairing_dualizeRightOutput {X A C : Obj} (f g : bordisms.Hom X (disjointUnion.obj A C)) :
    bordisms.tracePairing (ketBoundaryIsos.dualizeRightOutput X A C f) (ketBoundaryIsos.dualizeRightOutput
      X A C g) = bordisms.tracePairing f g := by
  rw [dualizeRightOutput_apply, dualizeRightOutput_apply, ← kets.tracePairing_ketBordism]
  simp only [Equiv.apply_symm_apply]
  rw [ketBoundaryIsos.tracePairing_post, ketBoundaryIsos.tracePairing_post, kets.tracePairing_ketBordism]

/-- Use the symmetry and partial duality on A to obtain a bordism X ⊔ Ā → C. -/
def dualizeLeftOutput (X A C : Obj) : bordisms.Hom X (disjointUnion.obj A C) ≃
    bordisms.Hom (disjointUnion.obj X (kets.bar A)) C :=
  (ketBoundaryIsos.postEquiv (boundaryOps.swap A C)).trans (ketBoundaryIsos.dualizeRightOutput X C A)

theorem dualizeLeftOutput_apply {X A C : Obj} (f : bordisms.Hom X (disjointUnion.obj A C)) :
    ketBoundaryIsos.dualizeLeftOutput X A C f = ketBoundaryIsos.dualizeRightOutput X C A (boundaryOps.post
      (boundaryOps.swap A C) f) := rfl

/-- Partial duality on A preserves the trace pairing. -/
theorem tracePairing_dualizeLeftOutput {X A C : Obj} (f g : bordisms.Hom X (disjointUnion.obj A C)) :
    bordisms.tracePairing (ketBoundaryIsos.dualizeLeftOutput X A C f) (ketBoundaryIsos.dualizeLeftOutput X
      A C g) = bordisms.tracePairing f g := by
  rw [dualizeLeftOutput_apply, dualizeLeftOutput_apply, ketBoundaryIsos.tracePairing_dualizeRightOutput,
    ketBoundaryIsos.tracePairing_post]

/-- Both identifications for partial composition, with preservation of (3.29). -/
def partialComposition : disjointUnion.PartialComposition where
  inputWithRightDual X C := disjointUnion.obj X (kets.bar C)
  dualizeRightOutput := ketBoundaryIsos.dualizeRightOutput
  tracePairing_dualizeRightOutput := ketBoundaryIsos.tracePairing_dualizeRightOutput
  inputWithLeftDual X A := disjointUnion.obj X (kets.bar A)
  dualizeLeftOutput := ketBoundaryIsos.dualizeLeftOutput
  tracePairing_dualizeLeftOutput := ketBoundaryIsos.tracePairing_dualizeLeftOutput

end KetBoundaryIsos
end Wormholes.TracePairingData.BoundaryOps
