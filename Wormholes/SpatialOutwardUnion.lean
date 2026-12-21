module

public import Wormholes.GermOutward
public import Wormholes.SpatialBoundaryOutward

/-!
# Disjoint union of regions with specified outgoing boundary

The isomorphism ∂M ⊔ ∂N ≅ ∂(M ⊔ N) combines the given boundary
identifications. Naturality ensures that the result depends only
on the two bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]

/-- Disjoint union of regions and the natural boundary identification. -/
structure Union (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) where
  join : RegionIndex → RegionIndex → RegionIndex
  onIso : ∀ {X X' Y Y' : RegionIndex}, (X ⟶ X') → (Y ⟶ Y') → (join X Y ⟶ join X' Y')
  compare : ∀ X Y, (boundaryFunctor.obj X).sum (boundaryFunctor.obj Y) ⟶ boundaryFunctor.obj (join X Y)
  natural : ∀ {X X' Y Y' : RegionIndex} (p : X ⟶ X') (q : Y ⟶ Y'),
    Boundary.paired (boundaryFunctor.map p) (boundaryFunctor.map q) ≫ compare X' Y' =
      compare X Y ≫ boundaryFunctor.map (onIso p q)

namespace Union

variable {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (unionData : Union boundaryFunctor)
  {A B A' B' : Boundary.{w} Component}

def pairRep (p : Representative boundaryFunctor A) (q : Representative boundaryFunctor B) :
    Representative boundaryFunctor (A.sum B) :=
  ⟨unionData.join p.region q.region, Boundary.paired p.boundaryIso q.boundaryIso ≫
    unionData.compare p.region q.region⟩

theorem pairRep_congr {p p' : Representative boundaryFunctor A} {q q' : Representative boundaryFunctor B}
    (hp : (relation boundaryFunctor A).r p p') (hq : (relation boundaryFunctor B).r q q') :
    (relation boundaryFunctor (A.sum B)).r (unionData.pairRep p q) (unionData.pairRep p' q') := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  refine ⟨unionData.onIso f g, ?_⟩
  change (Boundary.paired p.boundaryIso q.boundaryIso ≫ unionData.compare p.region q.region) ≫
    boundaryFunctor.map (unionData.onIso f g) =
    Boundary.paired p'.boundaryIso q'.boundaryIso ≫ unionData.compare p'.region q'.region
  rw [Category.assoc, ← unionData.natural, ← Category.assoc, Boundary.pair_trans, hf, hg]

def pair : OutgoingIsoClass boundaryFunctor A → OutgoingIsoClass boundaryFunctor B →
    OutgoingIsoClass boundaryFunctor (A.sum B) :=
  Quotient.map₂ unionData.pairRep (fun _ _ hp _ _ hq => unionData.pairRep_congr hp hq)

theorem pair_present (X Y : RegionIndex) (i : A ⟶ boundaryFunctor.obj X) (j : B ⟶ boundaryFunctor.obj Y) :
    unionData.pair (present X i) (present Y j) =
      present (unionData.join X Y) (Boundary.paired i j ≫ unionData.compare X Y) := rfl

theorem pair_precomposeBoundary (u : A' ⟶ A) (v : B' ⟶ B) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    unionData.pair (precomposeBoundary u x) (precomposeBoundary v y) = precomposeBoundary (Boundary.pair u v)
      (unionData.pair x y) := by
  obtain ⟨X, i, rfl⟩ := presentation x
  obtain ⟨Y, j, rfl⟩ := presentation y
  rw [precomposeBoundary_present, precomposeBoundary_present, pair_present, pair_present,
    precomposeBoundary_present, ← Category.assoc, Boundary.pair_trans]

theorem pair_relabelBoundary (u : A ⟶ A') (v : B ⟶ B') (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    unionData.pair (relabelBoundary u x) (relabelBoundary v y) = relabelBoundary (Boundary.pair u v)
      (unionData.pair x y) := by
  change unionData.pair (precomposeBoundary (inv u) x) (precomposeBoundary (inv v) y) =
    precomposeBoundary (inv (Boundary.paired u v)) (unionData.pair x y)
  rw [Boundary.pair_inv]
  exact unionData.pair_precomposeBoundary (inv u) (inv v) x y

end Union

end Wormholes.Spatial.Germ.Outward
