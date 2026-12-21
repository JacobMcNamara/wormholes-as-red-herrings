module

public import Wormholes.GluingMatchingShape

/-!
# Which boundary components are identified by a gluing diagram?

On A ⊔ B^∨ the matching pairs each component with one having the
opposite arrow of time. The isomorphisms on the paired components
record any internal symmetries. The matching is independent of
the choice of decomposition, including the order of the two
components of each pair.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

/-- A downward matching in outward coordinates. -/
structure Matching (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) where
  mate : A.sum (hermitianData.dual B) ⟶ hermitianData.dual (A.sum (hermitianData.dual B))
  twice : mate ≫ hermitianData.inverseDualIso mate = hermitianData.eta _
  distinct : ∀ i, mate.indexEquiv i ≠ i
  target : ∀ i : B.Index, ∃ j : A.Index, mate.indexEquiv (Sum.inr i) = Sum.inl j

/-- Discard the order and chosen orientations of the contracted edges. -/
def Decomposition.matching (r : Decomposition hermitianData A B) : Matching hermitianData A B where
  mate := r.mate
  twice := r.mate_twice
  distinct := r.mate_ne
  target := r.mate_target

variable (diagram₁ : GluingDiagram hermitianData A B)

/-- The labelled matching of any generated gluing diagram. -/
def matching : Matching hermitianData A B := (Classical.choose diagram₁.exists_decomposition).matching

theorem matching_of_decomposition (s : Decomposition hermitianData A B) (he : s.rel = diagram₁.rel) :
    diagram₁.matching.mate = s.mate :=
  ((Classical.choose diagram₁.exists_decomposition).rel_eq_iff_mate (s := s)).mp
    ((Classical.choose_spec diagram₁.exists_decomposition).trans he.symm)

theorem Decomposition.diagram_matching (s : Decomposition hermitianData A B) : s.diagram.matching.mate =
    s.mate :=
  s.diagram.matching_of_decomposition s s.diagram_rel.symm

/-- Recover every family of test maps relation directly from the mate map. -/
theorem rel_iff_matching (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B) :
    diagram₁.rel p a b ↔ pull p.componentFunctor diagram₁.matching.mate (p.forgetArrowOfTime.incoming
      (p.asOutgoing b a)) = p.asOutgoing b a := by
  obtain ⟨s, hs⟩ := diagram₁.exists_decomposition
  rw [diagram₁.matching_of_decomposition s hs, ← s.mate_criterion, s.valid_asOutgoing, hs]

theorem eq_iff_mate (diagram₂ : GluingDiagram hermitianData A B) : diagram₁ = diagram₂ ↔
    diagram₁.matching.mate = diagram₂.matching.mate := by
  refine ⟨by rintro rfl; rfl, fun h => ?_⟩
  ext p a b
  rw [rel_iff_matching, rel_iff_matching, h]

theorem matching_injective : Function.Injective (matching (hermitianData := hermitianData) (A := A) (B := B)) :=
  fun diagram₁ s h => (diagram₁.eq_iff_mate s).mpr (congrArg Matching.mate h)

/-- Equality of the actual transported flags characterizes gluing diagram equality. -/
theorem eq_iff_carry (diagram₂ : GluingDiagram hermitianData A B) :
    diagram₁ = diagram₂ ↔ Boundary.carry diagram₁.matching.mate = Boundary.carry diagram₂.matching.mate :=
  (diagram₁.eq_iff_mate diagram₂).trans Boundary.carry_injective.eq_iff.symm

/-- Signed representables with Boolean values give a complete test.
Inclusion in just one direction already implies equality. -/
theorem eq_of_signed {diagram₂ : GluingDiagram hermitianData A B}
    (h : ∀ K a b, diagram₁.rel (BoundaryTest.signed hermitianData K) a b → diagram₂.rel (BoundaryTest.signed
      hermitianData K) a b) :
    diagram₁ = diagram₂ := by
  obtain ⟨x,hx⟩ := diagram₁.exists_decomposition
  obtain ⟨y,hy⟩ := diagram₂.exists_decomposition
  rw [eq_iff_mate, diagram₁.matching_of_decomposition x hx, diagram₂.matching_of_decomposition y hy]
  exact (x.mate_of_signed (s := y) (by rw [hx,hy]; exact h)).symm

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
