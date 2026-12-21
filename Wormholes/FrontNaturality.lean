module

public import Wormholes.PartialCompositionCoherence
public import Wormholes.PartialDualitySymmetry

/-!
# Naturality of the swap on the first two outputs

Reassociation is natural because the associator acts bijectively on
bordisms. A positive output collar then exposes a pair of genuine arrows
on which the swap and the spectator identity can act separately.
-/

@[expose] public section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} (boundaryOps : BoundaryOps.{i} kets)

/-- Functoriality on boundary labels and cancellation of reassociation. -/
structure PostLaws : Prop where
  ident : ∀ {X A} (x : bordisms.Hom X A), boundaryOps.post (boundaryOps.ident A) x = x
  comp : ∀ {X A B C} (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) (x : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.comp u v) x = boundaryOps.post u (boundaryOps.post v x)
  pair : ∀ {A B C E X Y} (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E)
    (x : bordisms.Hom X A) (y : bordisms.Hom Y C),
    boundaryOps.post (boundaryOps.pair u v) (disjointUnion.pair x y) = disjointUnion.pair (boundaryOps.post
      u x) (boundaryOps.post v y)
  assoc_reassoc : ∀ {X A B C} (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj B C))),
    boundaryOps.post (boundaryOps.assoc A B C) (boundaryOps.post (boundaryOps.reassoc A B C) x) = x

namespace PostLaws

variable {boundaryOps} (postLaws : boundaryOps.PostLaws) {ketBoundaryIsos : boundaryOps.KetBoundaryIsos}
  {gluing : boundaryOps.Gluing}
  (h : ketBoundaryIsos.Coherent gluing) {A B C E M N X : Obj}

include postLaws h

/-- The naturality square for the inverse associator follows by
postcomposing both sides with the associator. -/
theorem reassoc_natural (f : bordisms.Hom A B) (g : bordisms.Hom C E) (a : bordisms.Hom M N)
    (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj C M))) :
    boundaryOps.post (boundaryOps.reassoc B E N) (bordisms.comp (disjointUnion.pair f (disjointUnion.pair g
      a)) x) =
      bordisms.comp (disjointUnion.pair (disjointUnion.pair f g) a) (boundaryOps.post (boundaryOps.reassoc
        A C M) x) := by
  apply (ketBoundaryIsos.post_equiv (boundaryOps.assoc B E N)).injective
  rw [postLaws.assoc_reassoc, h.assoc, postLaws.assoc_reassoc]

/-- The swap is natural in the presence of an arbitrary third strand. -/
theorem pair_swap_natural (f : bordisms.Hom A B) (g : bordisms.Hom C E) (a : bordisms.Hom M N)
    (x : bordisms.Hom X (disjointUnion.obj (disjointUnion.obj A C) M)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.swap B E) (boundaryOps.ident N))
      (bordisms.comp (disjointUnion.pair (disjointUnion.pair f g) a) x) =
      bordisms.comp (disjointUnion.pair (disjointUnion.pair g f) a) (boundaryOps.post (boundaryOps.pair
        (boundaryOps.swap A C) (boundaryOps.ident M)) x) := by
  obtain ⟨t, _, y, rfl⟩ := h.naturality.cut_pair x
  rw [← bordisms.assoc, ← disjointUnion.interchange, ← gluing.post_comp, postLaws.pair, postLaws.ident,
    h.swap, disjointUnion.interchange, bordisms.assoc, ← gluing.post_comp, postLaws.pair, postLaws.ident]

/-- On a right-associated triple, the first two endomorphisms can be
exchanged across the front swap while leaving the third unchanged. -/
theorem front_natural (f g : bordisms.Hom A A) (a : bordisms.Hom B B)
    (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj A B))) :
    boundaryOps.post (boundaryOps.frontSwap A B) (bordisms.comp (disjointUnion.pair f (disjointUnion.pair g
      a)) x) =
      bordisms.comp (disjointUnion.pair g (disjointUnion.pair f a)) (boundaryOps.post (boundaryOps.frontSwap
        A B) x) := by
  unfold frontSwap
  simp only [postLaws.comp]
  rw [postLaws.reassoc_natural h, postLaws.pair_swap_natural h, h.assoc]

end PostLaws
end Wormholes.TracePairingData.BoundaryOps
