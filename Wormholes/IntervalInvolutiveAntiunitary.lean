module

public import Wormholes.IntervalPoint
public import Wormholes.IntervalPositive
public import Wormholes.ConstantCylinderPrescribedSquare

/-!
# The condition 𝒯̂_{Ā} 𝒯̂_A = 1 in the signed example

Twice negating each gauge sign gives Ā̄ = A. This equality identifies the
two Hilbert spaces. The isomorphism `ops.double` used by the abstract
reconstruction theorem acts by an additional twist in this example.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

universe h

/-- The identification given by equality of entire boundary records. -/
def eqIso {A B : SignedPoints} (e : A = B) : ops.Iso A B := e ▸ ops.ident A

theorem eqIso_def {A B : SignedPoints} (e : A = B) :
    eqIso e = (⟨Equiv.cast (congrArg SignedPoints.pt e),fun _ => 1⟩ : Signed A.pt B.pt) := by
  subst B
  rfl

theorem doubleConjugation_eq (A : SignedPoints) : doubleConjugation A = eqIso (SignedPoints.bar_bar A).symm := by
  rw [eqIso_def]
  have he : congrArg SignedPoints.pt (SignedPoints.bar_bar A).symm = (rfl : A.pt = A.pt) :=
    Subsingleton.elim _ _
  rw [he]
  rfl

theorem map_eqIso (𝒵 : FunctorialQFT.{h} ops partition) {A B : SignedPoints}
    (e : A = B) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (eqIso e) x = (e ▸ x : 𝒵.evolution.stateSpace B) := by
  subst B
  exact 𝒵.ident A x

theorem map_doubleConjugation (𝒵 : FunctorialQFT.{h} ops partition) (A : SignedPoints)
    (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (doubleConjugation A) x = ((SignedPoints.bar_bar A).symm ▸ x : 𝒵.evolution.stateSpace A.bar.bar) := by
  rw [doubleConjugation_eq]
  exact map_eqIso 𝒵 (SignedPoints.bar_bar A).symm x

/-- There is a family of antiunitaries ℋ̃_A → ℋ̃_{Ā} natural for
every bordism, whose square is the identity under A = Ā̄. -/
def HasInvolutiveAntiunitary (𝒵 : FunctorialQFT.{h} ops partition) : Prop :=
  ∃ T : ∀ A : SignedPoints, 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A.bar,
    (∀ {A B : SignedPoints} (f : sys.Hom A B) (x : 𝒵.evolution.stateSpace A),
      𝒵.evolution.op (conjData.conj f) (T A x) = T B (𝒵.evolution.op f x)) ∧
      ∀ (A : SignedPoints) (x : 𝒵.evolution.stateSpace A), T A.bar (T A x) =
        ((SignedPoints.bar_bar A).symm ▸ x : 𝒵.evolution.stateSpace A.bar.bar)

/-- A single contraction suffices to test involutivity for this system.
The proof uses only this instance of the cylinder identity. -/
theorem obstruction_of_contraction
    (ht : IntervalDiagram.comp OnePointContraction.left.dag (IntervalDiagram.post OnePointContraction.rev
      OnePointContraction.left) =
      IntervalDiagram.ident OnePointContraction.PointIndex)
    (𝒵 : FunctorialQFT.{h} ops partition) : ¬ HasInvolutiveAntiunitary 𝒵 := by
  rintro ⟨T,hn,hi⟩
  have hs : sys.tracePairingData.comp (sys.tracePairingData.dag (ops.insertLeft SignedPoints.single point
    point point))
      (ops.post (ops.exchangeOuterLeft SignedPoints.single SignedPoints.single.bar)
        (ops.insertLeft SignedPoints.single point point point)) = point := by
    rw [OnePointContraction.insert_eq]
    exact ht
  refine 𝒵.constantCylinder_no_pair_with_prescribed_square SignedPoints.single point barPoint
    (fun t _ => cyl_eq _ t) (fun t _ => cyl_eq _ t) hs ketBordism_point
    values.1 values.2 (doubleConjugation SignedPoints.single) forward back square
    (T SignedPoints.single) (T SignedPoints.single.bar) ?_ ?_
  · intro x
    exact (congrArg (fun f => 𝒵.evolution.op f (T SignedPoints.single x)) conjugate_point.symm).trans
      (hn _ _)
  · exact fun x => (hi _ x).trans (map_doubleConjugation 𝒵 _ x).symm

end Wormholes.PinPair.IntervalModel
