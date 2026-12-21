module

public import Wormholes.BoundaryGeometry

/-!
# Naturality of the exchange of the two copies of A

In A ⊔ B ⊔ A exchange the outer components and apply θ_B to
the middle one. Naturality for bordisms follows from naturality
of the associator, the symmetry and the twist. We check both
parenthesizations.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry

universe a u₀ v₀ w₀ r₀

variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj}
  {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData}
  {cylinders : bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
    {boundaryOps : BoundaryOps kets}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A B C X : Obj}

include boundaryGeometry

private theorem twistedSwap_simultaneous (f : bordisms.Hom A A) (g : bordisms.Hom B B) :
    boundaryOps.post (boundaryOps.twistedSwap A B) (boundaryOps.pre (boundaryOps.twistedSwap A B)
      (disjointUnion.pair f g)) =
      disjointUnion.pair g f := by
  rw [twistedSwap, boundaryGeometry.action.comp, boundaryGeometry.action.pre_comp,
    boundaryGeometry.action.post_pre,
    boundaryGeometry.action.pre_pair, boundaryGeometry.action.pair, boundaryGeometry.action.pre_ident,
      boundaryGeometry.action.ident,
    boundaryGeometry.twist, boundaryGeometry.swap]

private theorem reassoc_natural (f : bordisms.Hom A A) (g : bordisms.Hom B B) (h : bordisms.Hom C C)
    (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj B C))) :
    boundaryOps.post (boundaryOps.reassoc A B C) (bordisms.comp (disjointUnion.pair f (disjointUnion.pair g
      h)) x) =
      bordisms.comp (disjointUnion.pair (disjointUnion.pair f g) h) (boundaryOps.post (boundaryOps.reassoc
        A B C) x) := by
  apply (boundaryGeometry.action.post_equiv (boundaryOps.assoc A B C)).injective
  rw [← boundaryGeometry.action.comp, boundaryGeometry.carrier.assoc_reassoc, boundaryGeometry.action.ident,
    boundaryGeometry.action.natural (boundaryGeometry.assoc f g h), ← boundaryGeometry.action.comp,
    boundaryGeometry.carrier.assoc_reassoc, boundaryGeometry.action.ident]

/-- Naturality on (A ⊔ B) ⊔ A. -/
theorem exchangeOuterLeft_natural (a : bordisms.Hom A A) (b : bordisms.Hom B B) (c : bordisms.Hom A A)
    (x : bordisms.Hom X (disjointUnion.obj (disjointUnion.obj A B) A)) :
    boundaryOps.post (boundaryOps.exchangeOuterLeft A B) (bordisms.comp (disjointUnion.pair
      (disjointUnion.pair a b) c) x) =
      bordisms.comp (disjointUnion.pair (disjointUnion.pair c b) a)
        (boundaryOps.post (boundaryOps.exchangeOuterLeft A B) x) := by
  have hp : boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twistedSwap A B))
      (boundaryOps.pre (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twistedSwap A B))
        (disjointUnion.pair c (disjointUnion.pair a b))) =
        disjointUnion.pair c (disjointUnion.pair b a) := by
    rw [boundaryGeometry.action.pre_pair, boundaryGeometry.action.pair, boundaryGeometry.action.pre_ident,
      boundaryGeometry.action.ident,
      boundaryGeometry.twistedSwap_simultaneous]
  simp only [exchangeOuterLeft, boundaryGeometry.action.comp]
  rw [boundaryGeometry.action.natural (boundaryGeometry.swap (disjointUnion.pair a b) c),
    boundaryGeometry.action.natural hp,
    boundaryGeometry.reassoc_natural c b a]

/-- Naturality on A ⊔ (B ⊔ A). -/
theorem exchangeOuterRight_natural (a : bordisms.Hom A A) (b : bordisms.Hom B B) (c : bordisms.Hom A A)
    (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj B A))) :
    boundaryOps.post (boundaryOps.exchangeOuterRight B A) (bordisms.comp (disjointUnion.pair a
      (disjointUnion.pair b c)) x) =
      bordisms.comp (disjointUnion.pair c (disjointUnion.pair b a))
        (boundaryOps.post (boundaryOps.exchangeOuterRight B A) x) := by
  have hp : boundaryOps.post (boundaryOps.pair (boundaryOps.twistedSwap B A) (boundaryOps.ident A))
      (boundaryOps.pre (boundaryOps.pair (boundaryOps.twistedSwap B A) (boundaryOps.ident A))
        (disjointUnion.pair (disjointUnion.pair b c) a)) =
        disjointUnion.pair (disjointUnion.pair c b) a := by
    rw [boundaryGeometry.action.pre_pair, boundaryGeometry.action.pair, boundaryGeometry.action.pre_ident,
      boundaryGeometry.action.ident,
      boundaryGeometry.twistedSwap_simultaneous]
  simp only [exchangeOuterRight, boundaryGeometry.action.comp]
  rw [boundaryGeometry.action.natural (boundaryGeometry.swap a (disjointUnion.pair b c)),
    boundaryGeometry.action.natural hp,
    boundaryGeometry.action.natural (boundaryGeometry.assoc c b a)]

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry
