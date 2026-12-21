module

public import Wormholes.HermitianConvention
public import Wormholes.BordismReconstruction

/-!
# Reconstruction with the Pin⁺ convention for the Hermitian structure

For these abstract bordisms we keep the identification A ≃ Ā̄ explicit.
The square of the antiunitary of (4.11) is the action of this identification.
When A = Ā̄ and the identification is induced by this equality, `square_strict`
gives 𝒯̂_{Ā} 𝒯̂_A = 1 after rewriting the target Hilbert space.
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

/-- The gluing identities with the specified identification A ≅ Ā̄.
The super-trace str_Bord in (3.27) glues the two ends directly. -/
structure ConjugationConvention (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) where
  hermitianStructure : HermitianConvention boundaryGeometry
  double : ∀ A, boundaryOps.double A = hermitianStructure.doubleConjugation A
  conjugation : boundaryGeometry.ConjugationLaws conjugation₁.conj
  composition : ∀ {A} (f g : bordisms.Hom A A), conjugation₁.conj (bordisms.comp f g) =
    bordisms.comp (conjugation₁.conj f) (conjugation₁.conj g)
  ketLaws : conjugation.KetLaws
  closure : boundaryOps.Supertrace
  cross : closure.CrossJoining
  cylinderContractions : CylinderContractions boundaryGeometry

namespace ConjugationConvention

variable (conjugation₂ : ConjugationConvention boundaryGeometry)

/-- Apply reconstruction using the ket identity (A.32) with the Pin⁺
correction. The map on the second output is θ followed by the
identification with the double conjugate. -/
def bordismIdentities : BordismIdentities boundaryGeometry where
  hermitianStructure := conjugation₂.hermitianStructure.exchangeStructure
  twice := conjugation₂.hermitianStructure.doubleConjugation_eq_inverseDualCompRho_twist conjugation₂.double
  conjugation := conjugation₂.conjugation
  composition := conjugation₂.composition
  ketLaws := conjugation₂.ketLaws
  closure := conjugation₂.closure
  cross := conjugation₂.cross
  cylinderContractions := conjugation₂.cylinderContractions

theorem diagrams (conjugation₂ : ConjugationConvention boundaryGeometry) : Diagrams boundaryGeometry :=
    conjugation₂.bordismIdentities.diagrams

variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

def 𝒯 (A : Obj) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A) :=
    conjugation₂.diagrams.𝒯 𝒵 A

theorem natural {A C : Obj} (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (conjugation₁.conj f) (conjugation₂.𝒯 𝒵 A x) = conjugation₂.𝒯 𝒵 C (𝒵.evolution.op f x) :=
  conjugation₂.diagrams.𝒯_natural 𝒵 f x

theorem square (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝒯 𝒵 (bordisms.bar A) (conjugation₂.𝒯 𝒵 A x) =
      𝒵.map (conjugation₂.hermitianStructure.doubleConjugation A) x := by
  rw [← conjugation₂.double]
  exact (𝒵.map (boundaryOps.double A)).symm_apply_eq.mp (conjugation₂.diagrams.𝒯_involutive 𝒵 A x)

theorem involutive (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.map (conjugation₂.hermitianStructure.doubleConjugation A)).symm (conjugation₂.𝒯 𝒵 (bordisms.bar A)
      (conjugation₂.𝒯 𝒵 A x)) = x := by
  rw [conjugation₂.square,LinearIsometryEquiv.symm_apply_apply]

/-- The ordinary equality identification, independent of the grading. -/
def equalityIso {A C : Obj} (e : A = C) : boundaryOps.Iso A C := e ▸ boundaryOps.ident A

theorem map_equality {A C : Obj} (e : A = C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (equalityIso e) x = (e ▸ x : 𝒵.evolution.stateSpace C) := by
  subst C
  exact 𝒵.ident A x

theorem square_strict (e : ∀ A, A = bordisms.bar (bordisms.bar A))
    (hk : ∀ A, conjugation₂.hermitianStructure.doubleConjugation A = equalityIso (e A)) (A : Obj)
      (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝒯 𝒵 (bordisms.bar A) (conjugation₂.𝒯 𝒵 A x) = (e A ▸ x : 𝒵.evolution.stateSpace (bordisms.bar
      (bordisms.bar A))) := by
  rw [conjugation₂.square,hk,map_equality]

theorem iso_𝒯 (𝒵' : FunctorialQFT.{h'} boundaryOps partitionFunction) (e : 𝒵.Iso 𝒵') (A : Obj)
    (x : 𝒵.evolution.stateSpace A) :
    e.val (bordisms.bar A) (conjugation₂.𝒯 𝒵 A x) = conjugation₂.𝒯 𝒵' A (e.val A x) :=
  conjugation₂.diagrams.iso_𝒯 𝒵 𝒵' e A x

theorem existence_strict (partitionFunction : PartitionFunction bordisms.reflection) (e : ∀ A, A =
    bordisms.bar (bordisms.bar A))
    (hk : ∀ A, conjugation₂.hermitianStructure.doubleConjugation A = equalityIso (e A)) :
    ∃ (𝒵 : FunctorialQFT.{max v r} boundaryOps partitionFunction)
      (T : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A)),
      (∀ {A C} (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A), 𝒵.evolution.op (conjugation₁.conj f)
        (T A x) = T C (𝒵.evolution.op f x)) ∧
      ∀ A (x : 𝒵.evolution.stateSpace A), T (bordisms.bar A) (T A x) = (e A ▸ x : 𝒵.evolution.stateSpace
        (bordisms.bar (bordisms.bar A))) := by
  obtain ⟨M⟩ := conjugation₂.diagrams.existence partitionFunction
  exact ⟨M,conjugation₂.𝒯 M,fun f x => conjugation₂.natural M f x,conjugation₂.square_strict M e hk⟩

include conjugation₂ in
theorem uniqueness (𝒵' : FunctorialQFT.{h'} boundaryOps partitionFunction) : Nonempty (𝒵.Iso 𝒵') :=
  conjugation₂.diagrams.uniqueness 𝒵 𝒵'

include conjugation₂ in
theorem invariance :
    CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
        𝒵.evolution.op f 𝒵.evolution.one))).topologicalClosure = fixedSubspace (𝒵.action A) :=
  conjugation₂.diagrams.invariance 𝒵

end ConjugationConvention

end Wormholes.Bordisms
