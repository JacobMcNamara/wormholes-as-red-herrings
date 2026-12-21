module

public import Wormholes.SpatialOutwardGeometry

/-!
# Cyclic permutation of the three components in the cylinder contractions

The cyclic permutation relates the two reversals of three
components. After twisting the first two components, the two
copies of θ on the middle component cancel by (3.20).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory TracePairingData

universe w u v i j c

private theorem carrier_cycle {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
    [TopologicalSpace Closed] {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
    {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
      bordisms.CylinderSemigroup}
    {kets : KetBordisms spatial disjointUnion cylinders} (boundaryOps : BoundaryOps kets)
      (E : boundaryOps.FaithfulCarrier)
    (hp : ∀ X Y, boundaryOps.twist (disjointUnion.obj X Y) = boundaryOps.pair (boundaryOps.twist X)
      (boundaryOps.twist Y))
    (hi : ∀ X, boundaryOps.comp (boundaryOps.twist X) (boundaryOps.twist X) = boundaryOps.ident X) (A : Obj) :
    let B := kets.bar A
    let Z := kets.bar B
    let k := boundaryOps.comp (boundaryOps.pair (boundaryOps.exchange A) (boundaryOps.ident B))
      (boundaryOps.swap B (disjointUnion.obj A B))
    boundaryOps.comp k (boundaryOps.exchangeOuterRight A B) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.twist (disjointUnion.obj B Z)) (boundaryOps.ident B))
        (boundaryOps.comp (boundaryOps.exchangeOuterLeft B Z) k) := by
  have ht (X : Obj) (x : E.carrier X) :
      E.map (boundaryOps.twist X) (E.map (boundaryOps.twist X) x) = x := by
    rw [← E.comp, hi, E.ident]
  dsimp only
  apply E.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (E.tensor (kets.bar A) (disjointUnion.obj A (kets.bar A))).symm.surjective x
  · simp [BoundaryOps.exchange, BoundaryOps.exchangeOuterRight, BoundaryOps.exchangeOuterLeft,
      BoundaryOps.twistedSwap, E.comp, E.ident, hp]
  · obtain ⟨x | x, rfl⟩ := (E.tensor A (kets.bar A)).symm.surjective x <;>
      simp [BoundaryOps.exchange, BoundaryOps.exchangeOuterRight, BoundaryOps.exchangeOuterLeft,
        BoundaryOps.twistedSwap, E.comp, E.ident, hp, ht]

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
  {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
  (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
  [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

local notation "boundaryOperations" => gluing.ops K ht hc
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

def cycle (A : Boundary.{w} Component) :
    (boundaryOperations).Iso ((conjugateBoundary A).sum (A.sum (conjugateBoundary A)))
      (((conjugateBoundary A).sum (conjugateBoundary (conjugateBoundary A))).sum (conjugateBoundary A)) :=
  (boundaryOperations).comp ((boundaryOperations).pair ((boundaryOperations).exchange A)
    ((boundaryOperations).ident (conjugateBoundary A))) ((boundaryOperations).swap (conjugateBoundary A)
    (A.sum (conjugateBoundary A)))

def front (A : Boundary.{w} Component) :
    (boundaryOperations).Iso (((conjugateBoundary A).sum (conjugateBoundary (conjugateBoundary A))).sum
      (conjugateBoundary A)) (((conjugateBoundary A).sum (conjugateBoundary (conjugateBoundary A))).sum
      (conjugateBoundary A)) :=
  (boundaryOperations).pair ((boundaryOperations).twist ((conjugateBoundary A).sum (conjugateBoundary
    (conjugateBoundary A)))) ((boundaryOperations).ident (conjugateBoundary A))

theorem cycle_reverse (A : Boundary.{w} Component) :
    (boundaryOperations).comp (gluing.cycle K ht hc A) ((boundaryOperations).exchangeOuterRight A
      (conjugateBoundary A)) =
      (boundaryOperations).comp (gluing.front K ht hc A)
        ((boundaryOperations).comp ((boundaryOperations).exchangeOuterLeft (conjugateBoundary A)
          (conjugateBoundary (conjugateBoundary A))) (gluing.cycle K ht hc A)) :=
  carrier_cycle (boundaryOperations) (Boundary.componentIsoAction (K.ketBordisms ht (gluing.conjugation K
    hc)) rfl rfl gluing.post
    hermitianData.twistIso (hermitianData.doubleRho rfl hermitianLaws.comm))
      (Boundary.twist_pair hermitianData.twistIso) (hermitianData.family_laws hermitianLaws).square A

end Wormholes.Spatial.Germ.Outward.BordismGluing
