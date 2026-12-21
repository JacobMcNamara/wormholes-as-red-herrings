module

public import Wormholes.SourceConjugation

/-!
# The kinematic axioms for ζ (§4.1)

The paper calls Axioms 4.1–4.4 kinematic. They give a unique
continuous function on the moduli space of closed 𝓧-manifolds
that takes disjoint union to multiplication, ∅ to 1 and conjugation
to complex conjugation. Reflection positivity is imposed separately
on all finite families of bordisms ∅ ⟶ B.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

open GeometricAmplitude
open scoped Topology

variable (conjugation : sources.Conjugation) (structureTopology : sources.XStructureTopology) (ζ : ∀ M,
  sources.XStructureOnClosed M → ℂ)

/-- Axioms 4.1–4.4 on representatives (M,x). Axiom 4.1 includes
finiteness, expressed by the codomain ℂ. -/
structure Kinematic : Prop where
  invariant : ∀ M N (x : sources.XStructureOnClosed M) (y : sources.XStructureOnClosed N) (f : M.val ≅ N.val),
    (x ≅ (sources.pull f.hom).obj y) → ζ M x = ζ N y
  reality : ∀ m : sources.ClosedXManifold,
    ζ (conjugation.onPresentation m).1 (conjugation.onPresentation m).2 = star (ζ m.1 m.2)
  normalized : ζ sources.emptyPresentation.1 sources.emptyPresentation.2 = 1
  product : ∀ m n : sources.ClosedXManifold,
    ζ (sources.sumPresentation m n).1 (sources.sumPresentation m n).2 = ζ m.1 m.2 * ζ n.1 n.2
  continuous : ∀ M, Continuous[structureTopology.onStructures M, inferInstance] (ζ M)

/-- Passage to the quotient is reversible. The value at the
class of (M,x) must equal ζ(M,x). -/
theorem kinematic_iff :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    Kinematic conjugation structureTopology ζ ↔ ∃! Z : sources.ClosedIsoClass →* ℂ, Continuous Z ∧
      (∀ c, Z (conjugation.onClasses c) = star (Z c)) ∧ ∀ M x, Z (sources.classOf M x) = ζ M x := by
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  constructor
  · intro h
    obtain ⟨z, ⟨hz, val⟩, hu⟩ := continuous_on_closedIsoClasses structureTopology ζ h.invariant h.continuous
    let Z : sources.ClosedIsoClass →* ℂ := {
      toFun := z
      map_one' := (val sources.emptyPresentation.1 sources.emptyPresentation.2).trans h.normalized
      map_mul' := by
        intro a b
        obtain ⟨m, rfl⟩ := sources.exists_presentation a
        obtain ⟨n, rfl⟩ := sources.exists_presentation b
        rw [sources.classOf_mul m n, val, val, val]
        exact h.product m n }
    refine ⟨Z, ⟨hz, ?_, val⟩, ?_⟩
    · intro c
      obtain ⟨m,rfl⟩ := sources.exists_presentation c
      change z (sources.classOf (conjugation.onPresentation m).1 (conjugation.onPresentation m).2) =
        star (z (sources.classOf m.1 m.2))
      rw [val, val]
      exact h.reality m
    · intro Y hy
      exact MonoidHom.ext (congrFun (hu Y ⟨hy.1, hy.2.2⟩))
  · rintro ⟨Z, ⟨hz, hbar, val⟩, _⟩
    constructor
    · intro M N x y f i
      rw [← val, ← val, (sources.classOf_eq M N x y).mpr ⟨f,⟨i⟩⟩]
    · intro m
      rw [← val, ← val]
      exact hbar (sources.classOf m.1 m.2)
    · rw [← val]
      exact Z.map_one
    · intro m n
      rw [← val, ← val, ← val]
      exact Z.map_mul (sources.classOf m.1 m.2) (sources.classOf n.1 n.2)
    · intro M
      have he : ζ M = fun x => Z (sources.classOf M x) := (funext (val M)).symm
      rw [he]
      exact (GeometricAmplitude.continuous_iff sources.classOf Z).mp hz M

end Wormholes.Source.SmoothStack
