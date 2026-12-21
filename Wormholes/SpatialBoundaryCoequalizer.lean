module

public import Wormholes.SpatialGluingAndUnion

/-!
# Gluing two parts of the boundary of one region

For each component of A there are two maps into M. A map from
the glued region amounts to a map out of M equalizing these pairs.
This is the universal property used for the super-trace (3.27).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

open ComponentMaps
variable {M N Q S : E}

structure BoundaryCoequalizer (x y : ComponentMaps componentFunctor A M) where
  apex : E
  map : M ⟶ apex
  match_ends : post componentFunctor x map = post componentFunctor y map
  universal : ∀ {T : E} (f : M ⟶ T),
    post componentFunctor x f = post componentFunctor y f → ∃! k : apex ⟶ T, map ≫ k = f

namespace BoundaryCoequalizer

variable {x y : ComponentMaps componentFunctor A M} (p : BoundaryCoequalizer x y)

theorem comm (f : p.apex ⟶ T) :
    post componentFunctor x (p.map ≫ f) = post componentFunctor y (p.map ≫ f) := by
  rw [post_comp, post_comp, p.match_ends]

theorem ext {f g : p.apex ⟶ T} (h : p.map ≫ f = p.map ≫ g) : f = g :=
  (p.universal _ (p.comm g)).unique h rfl

theorem comparison (q : BoundaryCoequalizer x y) :
    ∃ i : p.apex ≅ q.apex, p.map ≫ i.hom = q.map := by
  obtain ⟨f,hf,_⟩ := p.universal _ q.match_ends
  obtain ⟨g,hg,_⟩ := q.universal _ p.match_ends
  exact ⟨⟨f,g,p.ext (by rw [← Category.assoc,hf,hg,Category.comp_id]),
    q.ext (by rw [← Category.assoc,hg,hf,Category.comp_id])⟩,hf⟩

def rebase (i : M ≅ N) : BoundaryCoequalizer (post componentFunctor x i.hom)
    (post componentFunctor y i.hom) where
  apex := p.apex
  map := i.inv ≫ p.map
  match_ends := by
    rw [← post_comp, ← post_comp, Iso.hom_inv_id_assoc, p.match_ends]
  universal := by
    intro T f hf
    obtain ⟨g,hg,_⟩ := p.universal (i.hom ≫ f) (by rw [post_comp,post_comp,hf])
    refine ⟨g,by dsimp only; rw [Category.assoc,hg,Iso.inv_hom_id_assoc],?_⟩
    intro k hk
    apply p.ext
    rw [hg,← hk,Category.assoc,Iso.hom_inv_id_assoc]

end BoundaryCoequalizer

end Wormholes.Spatial.Germ.Outward
