module

public import Wormholes.GluingMatching

/-!
# Isomorphisms in the category of gluing diagrams

A gluing diagram admitting even a single arrow back cannot have contracted
any components, by finiteness. Its unique change of boundary identification is recovered without
forgetting the component isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

theorem seq_reindex_reindex (hermitianData : Boundary.HermitianData Component) (f : A ⟶ B) (g : B ⟶ X) :
    (reindex hermitianData f).seq (reindex hermitianData g) = reindex hermitianData (f ≫ g) := by
  ext p a x
  change (∃ b, pull p.componentFunctor f b = a ∧ pull p.componentFunctor g x = b) ↔ pull p.componentFunctor
    (f ≫ g) x = a
  rw [pull_comp, exists_eq_right']

namespace Decomposition

def through (r : Decomposition hermitianData A B) : B.Index ↪ A.Index where
  toFun j := r.split.indexEquiv.symm (.inl j)
  inj' _ _ h := Sum.inl.inj (r.split.indexEquiv.symm.injective h)

theorem empty_of_reverse (r : Decomposition hermitianData A B) (s : Decomposition hermitianData B A) :
    IsEmpty r.inside.Index := by
  constructor
  intro i
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (r.through.injective.comp s.through.injective)
    (r.split.indexEquiv.symm (.inr (.inl i)))
  exact Sum.inl_ne_inr (r.split.indexEquiv.symm.injective hj)

theorem reindex_of_reverse (r : Decomposition hermitianData A B) (s : Decomposition hermitianData B A) :
    ∃ f : A ⟶ B, r.rel = MatchingRelation.reindex hermitianData f := by
  let he := r.empty_of_reverse s
  let E := r.inside.sum (hermitianData.dual r.inside)
  let hi : IsEmpty E.Index := by
    constructor
    rintro (i | i) <;> exact he.elim i
  let u : B ⟶ B.sum E := ⟨(Equiv.sumEmpty _ _).symm, fun _ => Iso.refl _⟩
  refine ⟨r.split ≫ inv u, ?_⟩
  funext p a b
  apply propext
  have h (x : p.Maps r.inside) :
      pull p.componentFunctor r.split (join p.componentFunctor b (p.asOutgoing x x)) = pull p.componentFunctor
        (r.split ≫ inv u) b := by
    have hu : pull p.componentFunctor u (join p.componentFunctor b (p.asOutgoing x x)) = b := by
      funext i
      change p.componentFunctor.map (𝟙 _) ≫ b i = b i
      rw [p.componentFunctor.map_id, Category.id_comp]
    rw [pull_comp, p.pull_inv hu]
  exact ⟨fun ⟨x,hx⟩ => (h x).symm.trans hx,
    fun k => ⟨(fun i => he.elim i), (h _).trans k⟩⟩

end Decomposition

theorem reindex_of_reverse (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ :
    GluingDiagram hermitianData B A) :
    ∃! f : A ⟶ B, reindex hermitianData f = diagram₁ := by
  obtain ⟨x,hx⟩ := diagram₁.exists_decomposition
  obtain ⟨y,_⟩ := diagram₂.exists_decomposition
  obtain ⟨f,hf⟩ := x.reindex_of_reverse y
  have hr : reindex hermitianData f = diagram₁ := by
    ext p a b
    change MatchingRelation.reindex hermitianData f p a b ↔ _
    rw [← hf,hx]
  exact ⟨f, hr, fun _ h => reindex_injective hermitianData (h.trans hr.symm)⟩

theorem invertible_iff_reindex (diagram₁ : GluingDiagram hermitianData A B) :
    (∃ diagram₂ : GluingDiagram hermitianData B A, diagram₁.seq diagram₂ = reindex hermitianData (𝟙 A) ∧
      diagram₂.seq diagram₁ = reindex hermitianData (𝟙 B)) ↔
      ∃! f : A ⟶ B, reindex hermitianData f = diagram₁ := by
  refine ⟨fun ⟨diagram₂,_⟩ => diagram₁.reindex_of_reverse diagram₂, ?_⟩
  rintro ⟨f, rfl, _⟩
  exact ⟨reindex hermitianData (inv f), by rw [seq_reindex_reindex, IsIso.hom_inv_id],
    by rw [seq_reindex_reindex, IsIso.inv_hom_id]⟩

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
