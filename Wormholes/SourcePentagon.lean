module

public import Wormholes.SwapPentagon
public import Wormholes.BUExchangeOuter

/-!
# The pentagon on projection images

The two paths give the same isomorphism of spatial manifolds.
Their actions by postcomposition therefore induce the same
morphism between projection images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

/-- The associator pentagon for the original boundary identifications. -/
def Pentagon (boundaryOps : BoundaryOps kets) : Prop :=
  ∀ A B C E, boundaryOps.comp (boundaryOps.assoc A B (disjointUnion.obj C E))
    (boundaryOps.assoc (disjointUnion.obj A B) C E) =
    boundaryOps.comp (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.assoc B C E))
      (boundaryOps.assoc A (disjointUnion.obj B C) E))
      (boundaryOps.pair (boundaryOps.assoc A B C) (boundaryOps.ident E))

namespace SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

/-- Equal geometric relabelings determine equal arrows after restriction. -/
theorem eq_of_realizesPost {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    {u v : boundaryOps.Iso X.obj Y.obj}
    {f g : X ⟶ Y} (hf : symmetricLaws.RealizesPost u f) (hg : symmetricLaws.RealizesPost v g) (h : u = v) :
    f = g := by
  subst v
  exact Subtype.ext (Eq.trans hf (Eq.symm hg))

/-- The source pentagon descends to every four represented projections. -/
theorem assocPentagon_of_pentagon (hp : boundaryOps.Pentagon) :
    symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds) := by
  intro A B C E a b c e
  have hl := symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_assoc (symmetricLaws.prodHSProjector a b) c e)
    (symmetricLaws.realizesPost_assoc a b (symmetricLaws.prodHSProjector c e))
  have hr := symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_tensor (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector a b)
      c) e _ _ _ _
      (symmetricLaws.realizesPost_assoc a b c) (symmetricLaws.realizesPost_ident E))
    (symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_assoc a (symmetricLaws.prodHSProjector b c) e)
      (symmetricLaws.realizesPost_tensor a (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector b
        c) e) _ _ _ _
        (symmetricLaws.realizesPost_ident A) (symmetricLaws.realizesPost_assoc b c e)))
  exact symmetricLaws.eq_of_realizesPost hl hr (hp A.obj B.obj C.obj E.obj)

end SymmetricLaws
end Wormholes.TracePairingData.BoundaryOps
