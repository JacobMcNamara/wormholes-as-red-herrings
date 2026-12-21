module

public import Wormholes.SourceHigherTopology
public import Wormholes.SourceZetaEquiv

/-!
# Axioms 4.1–4.5 for ζ on closed 𝓧-manifolds

`X.Closed` consists of pairs (M,x) with M closed and x ∈ 𝓧(M).
We use representatives throughout the statement. Thus Axiom 4.1
requires ζ(M,x) = ζ(N,y) given a diffeomorphism f : M ≅ N and a path
x ∼ f* y. There is no dependence on a choice of representative of
the path up to homotopy.

For Axiom 4.5, `M i` represents Mᵢ : ∅ ⟶ B and `overlap i j` represents
Mᵢ† ∘ Mⱼ in (4.2)–(4.3). The condition `IsOverlap` says that gluing
Mⱼ to the reflected Mᵢ gives the class of this closed 𝓧-manifold.
The inequality (4.4) is in ℂ, including vanishing imaginary part.

`iff_descends` proves equivalence with the axioms on the path
groupoids of 𝓧. That formulation tests the real part in (4.4).
Reality of ζ and conjugation of the overlaps make the Gram matrix
Hermitian, so the quadratic form is real. See `of_descends` and
`PositiveKernel.finite_nonneg`. No extra positivity assumption is used.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped unitInterval


universe u v h r
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe w
open TopologicalSpace SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
variable (X : HigherSheaf.{u,v,h,r} smoothModel)

open scoped Topology ComplexOrder
variable {X} {boundaryModel : Set ModelSpace}
  {unitaryStructure : UnitaryStructure.{u,v,h,r,r,w} X.pathGroupoids boundaryModel}
  {variation : X.Variation} {ζ : X.Closed → ℂ}

/-- The hypotheses on ζ in Theorem 1.1. The geometric data specify
the spaces of structures, conjugation and reflection. -/
structure Axioms (variation : X.Variation) (unitaryStructure : UnitaryStructure.{u,v,h,r,r,w} X.pathGroupoids
    boundaryModel)
    (ζ : X.Closed → ℂ) : Prop where
  /-- Axiom 4.1. Finiteness is expressed by the codomain ℂ.
  An 𝓧-isomorphism preserves ζ. -/
  invariant : ∀ (m n : X.Closed) (f : m.1.val ≅ n.1.val),
    Path m.2 (X.pull f.hom n.2) → ζ m = ζ n
  /-- Axiom 4.2. Conjugation of the 𝓧-manifold conjugates ζ. -/
  reality : ∀ m, ζ (X.conjugate unitaryStructure.conjugation m) = star (ζ m)
  /-- Axiom 4.3 for the empty manifold. -/
  normalized : ζ X.empty = 1
  /-- Axiom 4.3 for disjoint union. -/
  product : ∀ m n, ζ (X.union m n) = ζ m * ζ n
  /-- Axiom 4.4. Vary x in 𝓧(M) with the closed manifold M fixed.
  The topology comes from `variation.onSections`. -/
  continuous : ∀ M : CompactBase.{u} smoothModel,
    Continuous[variation.onSections M.val,inferInstance] (fun x => ζ ⟨M,x⟩)
  /-- Axiom 4.5 for every B, including disconnected B. The family
  `boundaryUnion` realizes the disjoint union of the boundary germs. The
  quantifiers allow repetitions and all complex coefficients. -/
  positive : ∀ (B : unitaryStructure.Boundaries) (boundaryUnion : BoundaryUnion (boundaryComponents
    unitaryStructure.forgetHermitian B))
    (n : ℕ) (M : Fin n → Filling unitaryStructure.forgetHermitian B) (overlap : Fin n → Fin n → X.Closed),
    (∀ i j, (M i).IsOverlap unitaryStructure.conjugation unitaryStructure.reflection boundaryUnion (M j)
      (X.classOf (overlap i j).1 (overlap i j).2)) →
      ∀ c : Fin n → ℂ, 0 ≤ ∑ i, ∑ j, star (c i) * c j * ζ (overlap i j)

namespace Axioms

/-- Pass from paths of 𝓧-structures to their homotopy classes and
restrict the inequality to its real part. -/
theorem descends (h : Axioms variation unitaryStructure ζ) :
    unitaryStructure.Axioms variation.structureTopology (X.zetaOnPathGroupoids ζ) where
  invariant m n x y f a := by
    let p := (X.identifications f.hom (X.structuresEquiv m.val x) (X.structuresEquiv n.val y)).symm a
    obtain ⟨b,_⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact h.invariant (X.presentation.symm ⟨m,x⟩) (X.presentation.symm ⟨n,y⟩) f b
  reality m := h.reality (X.presentation.symm m)
  normalized := h.normalized
  product m n := h.product (X.presentation.symm m) (X.presentation.symm n)
  continuous m := (variation.continuous_iff m ζ).mpr (h.continuous m)
  positive B boundaryUnion n M overlapBase overlapStructure isOverlap c := (Complex.nonneg_iff.mp
    (h.positive B boundaryUnion n M (fun i j => X.presentation.symm ⟨overlapBase i j,overlapStructure i j⟩) isOverlap c)).1

variable [LocallyCompactSpace ModelSpace]

/-- Recover the complex inequality (4.4) on representatives from
the positive semidefinite kernel on preparations ∅ ⟶ B up to
𝓧-isomorphism relative to B. -/
theorem of_descends (h : unitaryStructure.Axioms variation.structureTopology (X.zetaOnPathGroupoids ζ)) :
    Axioms variation unitaryStructure ζ where
  invariant m n f p :=
    h.invariant m.1 n.1 (X.presentation m).2 (X.presentation n).2 f
      (X.identifications f.hom m.2 n.2 (Path.Homotopic.Quotient.mk p))
  reality m := h.reality (X.presentation m)
  normalized := h.normalized
  product m n := h.product (X.presentation m) (X.presentation n)
  continuous m := (variation.continuous_iff m ζ).mp (h.continuous m)
  positive B boundaryUnion n M overlap isOverlap c := by
    let _ := unitaryStructure.closedTopology variation.structureTopology
    choose bordismClass represents using fun i => (M i).represents unitaryStructure.reverses
    have eq (i j) : ζ (overlap i j) = h.zetaOnClasses
        (unitaryStructure.category.bordisms.reflection.overlap (B := B) (bordismClass i) (bordismClass j)) := by
      change ζ (overlap i j) = h.toKinematic.value _
      rw [← (unitaryStructure.pairing boundaryUnion (represents i) (represents j) _).mp (isOverlap i j)]
      exact (h.toKinematic.value_spec.2.2 (overlap i j).1 (X.presentation (overlap i j)).2).symm
    simp only [eq]
    exact h.categorical.positive B n bordismClass c

theorem iff_descends : Axioms variation unitaryStructure ζ ↔
    unitaryStructure.Axioms variation.structureTopology (X.zetaOnPathGroupoids ζ) :=
  ⟨descends,of_descends⟩

end Axioms
end Wormholes.Source.HigherSheaf
