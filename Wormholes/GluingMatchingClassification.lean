module

public import Wormholes.GluingMatchingTransport

/-!
# Classification by downward matchings

List the paired components of the original boundary in any order. Moving unglued components to the
target and contracting the ordered pairs gives a generated gluing diagram with
the prescribed mate isomorphism. The construction is independent of the
chosen order because the matching of boundary components detects equality.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Matching

variable (m : Matching hermitianData A B) [LinearOrder A.Index]

def inside : Boundary.{w} Component :=
  ⟨m.Edge, fun e => A.piece e.val.2⟩

/-- List all the source indices with the identifications at both kinds
of edge. -/
def layout : B.sum (m.inside.sum (hermitianData.dual m.inside)) ⟶ A :=
  ⟨Equiv.ofBijective _ ⟨m.position_injective, m.position_surjective⟩, fun
    | .inl i => m.throughIso i
    | .inr (.inl _) => Iso.refl _
    | .inr (.inr e) => m.insideIso e⟩

def decomposition : Decomposition hermitianData A B := ⟨m.inside, inv m.layout⟩

variable (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B)

theorem chart_layout (h : m.decomposition.rel p a b) :
    ∃ x : p.Maps m.inside, pull p.componentFunctor m.layout a = join p.componentFunctor b (p.asOutgoing x
      x) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x, ?_⟩
  rw [← hx]
  change pull p.componentFunctor m.layout (pull p.componentFunctor (inv m.layout) _) = _
  erw [← pull_comp, IsIso.hom_inv_id, pull_id]
  rfl

theorem target_fixed (h : m.decomposition.rel p a b) (i : B.Index) :
    m.matchComponents p (p.asOutgoing b a) (Sum.inr i) = p.asOutgoing b a (Sum.inr i) := by
  obtain ⟨x,hx⟩ := m.chart_layout p a b h
  exact m.matchComponents_target p a b i (congrFun hx (Sum.inl i))

theorem inside_fixed (h : m.decomposition.rel p a b) (e : m.Edge) :
    m.matchComponents p (p.asOutgoing b a) (Sum.inl e.val.1) = p.asOutgoing b a (Sum.inl e.val.1) := by
  obtain ⟨x,hx⟩ := m.chart_layout p a b h
  have hv : p.componentFunctor.map (𝟙 (A.piece e.val.2)) ≫ a e.val.2 = x e :=
    congrFun hx (Sum.inr (Sum.inl e))
  rw [p.componentFunctor.map_id, Category.id_comp] at hv
  apply m.matchComponents_inside
  rw [hv]
  exact congrFun hx (Sum.inr (Sum.inr e))

theorem fixed (h : m.decomposition.rel p a b) : m.matchComponents p (p.asOutgoing b a) = p.asOutgoing b a := by
  funext i
  rcases i with i | i
  · obtain ⟨u,rfl⟩ := m.position_surjective i
    rcases u with j | e | e
    · have hx := m.other_end p _ (.inr j) (m.target_fixed p a b h j)
      rw [m.next_target] at hx
      exact hx
    · have hx := m.other_end p _ (.inl e.val.1) (m.inside_fixed p a b h e)
      rw [m.first] at hx
      exact hx
    · exact m.inside_fixed p a b h e
  · exact m.target_fixed p a b h i

theorem chart_mate : m.decomposition.mate = m.mate := by
  symm
  apply m.decomposition.mate_unique
  intro K z
  induction z using (BoundaryTest.signed hermitianData K).cases_asOutgoing with
  | h b a =>
    rw [m.decomposition.valid_asOutgoing]
    exact m.fixed _ a b

end GluingDiagram.Matching

namespace GluingDiagram

theorem matching_surjective : Function.Surjective (matching (hermitianData := hermitianData) (A := A)
    (B := B)) := by
  intro m
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A.Index
  let := LinearOrder.lift' e e.injective
  refine ⟨m.decomposition.diagram, ?_⟩
  have hm := m.decomposition.diagram_matching.trans m.chart_mate
  exact (show Function.Injective (Matching.mate (hermitianData := hermitianData) (A := A) (B := B)) from by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ he
    cases he
    rfl) hm

/-- A semantic gluing diagram is exactly an unoriented downward matching with
isomorphisms on the components, including all internal symmetries. -/
def matchingEquiv (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) :
    GluingDiagram hermitianData A B ≃ Matching hermitianData A B :=
  Equiv.ofBijective matching ⟨matching_injective, matching_surjective⟩

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
