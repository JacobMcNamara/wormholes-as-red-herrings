module

public import Wormholes.SourceAmplitude
public import Wormholes.SourceGermAssembly

/-!
# Axiom 4.5 on representatives of closed 𝓧-manifolds

The equations ⟨Mᵢ | Mⱼ⟩_Bord = Mᵢ† ∘ Mⱼ determine the classes on
which to evaluate ζ. For the scalar inequality one may use any
representatives of these classes, by Axiom 4.1.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}

namespace Bordism
open GeometricAmplitude
variable (conjugation : sources.Conjugation) (structureTopology : sources.XStructureTopology) (ζ : ∀ m,
  sources.XStructureOnClosed m → ℂ)
  {B : Type*}

/-- Axiom 4.5 is tested on any representatives of the glued 𝓧-manifolds.
Hermiticity of the matrix follows from the first four axioms and
exchange of the two fillings by conjugation. -/
def ReflectionPositiveOnClasses :
    letI := classStar conjugation
    ReflectionData sources.ClosedIsoClass B → Prop := by
  letI := classStar conjugation
  exact fun D => ∀ (b : B) (n : ℕ) (f : Fin n → D.Filling b)
    (m : Fin n → Fin n → CompactBase.{u} smoothModel) (x : ∀ i j, sources.XStructureOnClosed (m i j)),
    (∀ i j, sources.classOf (m i j) (x i j) = D.overlap (f i) (f j)) →
      ∀ c : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (c i) * c j * ζ (m i j) (x i j)).re

theorem axioms_on_representatives_iff :
    letI := classStar conjugation
    letI := structureTopology.onStructures
    ∀ reflection : ReflectionData sources.ClosedIsoClass B,
      ConstantOnClasses sources.classOf ζ ∧ AxiomsOnRepresentatives sources.classOf reflection ζ ↔
        Kinematic conjugation structureTopology ζ ∧ ReflectionPositiveOnClasses conjugation ζ reflection := by
  let _ := classStar conjugation
  let _ := structureTopology.onStructures
  intro reflection
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨⟨(invariance_iff ζ).mp hi,fun m => h.reality _ _ m.2 (conjugation.onPresentation m).2 rfl,
      h.normalized _ _ rfl,fun m n => h.multiplicative _ _ _ m.2 n.2
        (sources.sumPresentation m n).2 rfl,h.continuous⟩,h.reflectionPositive⟩
  · rintro ⟨h,hp⟩
    have hi := (invariance_iff ζ).mpr h.invariant
    refine ⟨hi,h.continuous,?_,?_,?_,hp⟩
    · intro m x he
      exact (hi _ _ x sources.emptyPresentation.2 he).trans h.normalized
    · intro m n p x y z he
      exact (hi _ _ z (sources.sumPresentation ⟨m,x⟩ ⟨n,y⟩).2 he).trans (h.product _ _)
    · intro m n x y he
      exact (hi _ _ y (conjugation.onPresentation ⟨m,x⟩).2 he).trans (h.reality _)

end Bordism

end Wormholes.Source.SmoothStack.GermRep
