module

public import Wormholes.PartialDualityNaturality
public import Wormholes.GeometricActionNaturality
public import Wormholes.GeometricCoherence
public import Wormholes.BoundaryPermutationLift
public import Wormholes.SectorDimension

/-!
# Gluing and symmetry laws from the action of boundary isomorphisms
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe a u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps

/-- Geometric relabelings and naturality of the disjoint union. The
identifications act faithfully on a disjoint sum of carriers, which may
record lifted isomorphisms in addition to maps on points. -/
structure BoundaryGeometry (boundaryOps : BoundaryOps kets) where
  action : boundaryOps.BoundaryAction
  carrier : boundaryOps.FaithfulCarrier.{a}
  twist_invol : ∀ A, boundaryOps.comp (boundaryOps.twist A) (boundaryOps.twist A) = boundaryOps.ident A
  twist_pair : ∀ A B, boundaryOps.twist (disjointUnion.obj A B) = boundaryOps.pair (boundaryOps.twist A)
    (boundaryOps.twist B)
  twist : boundaryOps.TwistNatural
  swap : boundaryOps.SwapNatural
  assoc : boundaryOps.AssocNatural
  left : ∀ {A B} (f : bordisms.Hom A B),
    boundaryOps.post (boundaryOps.unitL B) (boundaryOps.pre (boundaryOps.unitL A) f) = disjointUnion.pair
      (spatial.closed.symm 1) f
  right : ∀ {A B} (f : bordisms.Hom A B),
    boundaryOps.post (boundaryOps.unitR B) (boundaryOps.pre (boundaryOps.unitR A) f) = disjointUnion.pair f
      (spatial.closed.symm 1)
  toConjugateKetBoundary : ∀ X C, boundaryOps.Iso (disjointUnion.obj C (kets.bar X))
    (kets.bar (disjointUnion.obj X (kets.bar C)))

namespace BoundaryGeometry
variable {boundaryOps : BoundaryOps kets} (boundaryGeometry : boundaryOps.BoundaryGeometry)

def ketBoundaryIsos : boundaryOps.KetBoundaryIsos := boundaryGeometry.action.ketBoundaryIsos
    boundaryGeometry.toConjugateKetBoundary

include boundaryGeometry

theorem empty_unique (f g : boundaryOps.Iso spatial.empty spatial.empty) : f = g :=
  boundaryGeometry.carrier.ext (fun x => (boundaryGeometry.carrier.empty.false x).elim)

theorem twistLaws : boundaryOps.TwistLaws :=
  boundaryGeometry.action.twistLaws boundaryGeometry.twist boundaryGeometry.twist_pair
    (boundaryGeometry.empty_unique _ _)

theorem unitorLaws : boundaryOps.UnitorLaws := boundaryGeometry.action.unitorLaws boundaryGeometry.left
    boundaryGeometry.right

theorem postLaws : boundaryOps.PostLaws := boundaryGeometry.action.posts boundaryGeometry.carrier.assoc_reassoc

theorem swapCoherence : boundaryOps.SwapCoherence :=
  boundaryGeometry.action.swapCoherence boundaryGeometry.twist_invol boundaryGeometry.carrier.swap_invol
    boundaryGeometry.twist boundaryGeometry.swap

/-- Compatibility of the cylinders with disjoint union and naturality of
the conjugate boundary identification imply the remaining partial duality identities. -/
theorem coherent (gluing : boundaryOps.Gluing)
    (hc : ∀ A B r, 0 < r → cylinders.cyl (disjointUnion.obj A B) r = disjointUnion.pair (cylinders.cyl A r)
      (cylinders.cyl B r))
    (hm : boundaryGeometry.ketBoundaryIsos.ConjugateKetBoundaryNatural gluing) :
      boundaryGeometry.ketBoundaryIsos.Coherent gluing :=
  boundaryGeometry.action.coherent boundaryGeometry.ketBoundaryIsos gluing hc boundaryGeometry.swap
    boundaryGeometry.assoc hm

/-- Collect the identities for gluing, the symmetry and the trace.
Here partial duality on C_A(t) ⊔ C_{B ⊔ C}(t) is required only when
A = B. The construction of the fiber functor also uses general A, B. -/
def symmetricLaws (boundaryGeometry : boundaryOps.BoundaryGeometry) (gluing : boundaryOps.Gluing)
    (hc : ∀ A B r, 0 < r → cylinders.cyl (disjointUnion.obj A B) r = disjointUnion.pair (cylinders.cyl A r)
      (cylinders.cyl B r))
    (hm : boundaryGeometry.ketBoundaryIsos.ConjugateKetBoundaryNatural gluing) (ht : boundaryOps.TraceSwap)
    (hs : ∀ A C, boundaryGeometry.ketBoundaryIsos.DualityOnCylinderPairs A A C) : boundaryOps.SymmetricLaws where
  glue := gluing
  ketBoundaryIsos := boundaryGeometry.ketBoundaryIsos
  coherent := boundaryGeometry.coherent gluing hc hm
  trace := ht
  posts := boundaryGeometry.postLaws
  swaps := boundaryGeometry.swapCoherence
  dualityAndSymmetry := boundaryGeometry.action.dualityAndSymmetry boundaryGeometry.ketBoundaryIsos gluing
    boundaryGeometry.postLaws (boundaryGeometry.coherent gluing hc hm) hs
  perms := boundaryGeometry.carrier.permutations

end BoundaryGeometry

end BoundaryOps
end Wormholes.TracePairingData
