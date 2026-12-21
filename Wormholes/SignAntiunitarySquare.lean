module

public import Wormholes.SignInvolutionObstruction

/-!
# The condition 𝒯̂_{Ā} 𝒯̂_A = 1 in the signed example

Twice negating each gauge sign gives Ā̄ = A. This equality identifies the
two Hilbert spaces. The isomorphism `ops.double` used by the abstract
reconstruction theorem acts by an additional twist in this example.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData
universe h

/-- Boundary identification induced by an equality of the entire
boundary records. -/
def eqIso {A B : SignedPoints} (e : A = B) : ops.Iso A B := e ▸ ops.ident A

theorem eqIso_def {A B : SignedPoints} (e : A = B) :
    eqIso e = (⟨Equiv.cast (congrArg SignedPoints.pt e), fun _ => 1⟩ : Signed A.pt B.pt) := by
  subst B
  rfl

theorem doubleConjugation_eq (A : SignedPoints) : doubleConjugation A = eqIso (SignedPoints.bar_bar A).symm := by
  rw [eqIso_def]
  have h : congrArg SignedPoints.pt (SignedPoints.bar_bar A).symm = (rfl : A.pt = A.pt) :=
    Subsingleton.elim _ _
  rw [h]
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

/-- Existence of antiunitaries H_A → H_{Ā} natural for every bordism
whose square is the identity using A = Ā̄. -/
def HasInvolutiveAntiunitary (𝒵 : FunctorialQFT.{h} ops partition) : Prop :=
  ∃ T : ∀ A : SignedPoints, 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A.bar,
    (∀ {A B : SignedPoints} (f : sys.Hom A B) (x : 𝒵.evolution.stateSpace A),
      𝒵.evolution.op (conjData.conj f) (T A x) = T B (𝒵.evolution.op f x)) ∧
      ∀ (A : SignedPoints) (x : 𝒵.evolution.stateSpace A), T A.bar (T A x) =
        ((SignedPoints.bar_bar A).symm ▸ x : 𝒵.evolution.stateSpace A.bar.bar)

theorem hasInvolutiveAntiunitary_iff (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar)
    (𝒵 : FunctorialQFT.{h} ops partition) :
    HasInvolutiveAntiunitary 𝒵 ↔ (hermitianStructure m).HasAntiunitaryWithPrescribedSquare 𝒵 := by
  constructor
  · rintro ⟨T,hn,hs⟩
    exact ⟨T,hn,fun A x => (hs A x).trans (map_doubleConjugation 𝒵 A x).symm⟩
  · rintro ⟨T,hn,hs⟩
    exact ⟨T,hn,fun A x => (hs A x).trans (map_doubleConjugation 𝒵 A x)⟩

end Wormholes.SignModel
