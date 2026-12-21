module

public import Wormholes.CylinderStates
public import Wormholes.GradedFactorization

/-!
# Unitary isomorphisms of spatial 𝓧-manifolds (§§3.1–3.2)

A unitary isomorphism f from B to B′ acts on a bordism N from A to B
by changing its outgoing boundary identification. We write `post f N`
for f ∘ N. This makes sense without an identity bordism. In the
application, `Iso` consists of the unitary isomorphisms between the
chosen pairs (B,ρ_B).

`QFTWithBilinearTensorMap` gives the tensor product of a QFT by its
bilinear map on vectors. `FunctorialQFT` uses the unitary on the
completed tensor product (4.9). Neither definition imposes
spin–statistics.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


/-- Unitary isomorphisms of spatial manifolds and their action by
postcomposition, including the symmetry of disjoint union and θ_B. -/
structure BoundaryOps (kets : KetBordisms spatial disjointUnion cylinders) where
  Iso : Obj → Obj → Type i
  post : ∀ {A B C}, Iso B C → bordisms.Hom A B → bordisms.Hom A C
  ident : ∀ A, Iso A A
  comp : ∀ {A B C}, Iso B C → Iso A B → Iso A C
  pair : ∀ {A B C E}, Iso A B → Iso C E → Iso (disjointUnion.obj A C) (disjointUnion.obj B E)
  unitL : ∀ A, Iso A (disjointUnion.obj spatial.empty A)
  unitR : ∀ A, Iso A (disjointUnion.obj A spatial.empty)
  assoc : ∀ A B C, Iso (disjointUnion.obj (disjointUnion.obj A B) C) (disjointUnion.obj A (disjointUnion.obj
    B C))
  reassoc : ∀ A B C, Iso (disjointUnion.obj A (disjointUnion.obj B C))
    (disjointUnion.obj (disjointUnion.obj A B) C)
  swap : ∀ A B, Iso (disjointUnion.obj A B) (disjointUnion.obj B A)
  twist : ∀ A, Iso A A
  double : ∀ A, Iso A (kets.bar (kets.bar A))

namespace BoundaryOps
variable (boundaryOps : BoundaryOps kets)

/-- The isomorphism s_{A,B} ∘ (1_A ⊔ θ_B). -/
def twistedSwap (A B : Obj) : boundaryOps.Iso (disjointUnion.obj A B) (disjointUnion.obj B A) :=
  boundaryOps.comp (boundaryOps.swap A B) (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist B))

/-- Exchange the two copies of A in (A ⊔ B) ⊔ A and twist B. -/
def exchangeOuterLeft (A B : Obj) : boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj A B) A)
    (disjointUnion.obj (disjointUnion.obj A B) A) :=
  boundaryOps.comp (boundaryOps.reassoc A B A) (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A)
    (boundaryOps.twistedSwap A B))
    (boundaryOps.swap (disjointUnion.obj A B) A))

/-- Exchange the two copies of B in B ⊔ (A ⊔ B), twisting the
rightmost B before the exchange. -/
def exchangeOuterRight (A B : Obj) : boundaryOps.Iso (disjointUnion.obj B (disjointUnion.obj A B))
    (disjointUnion.obj B (disjointUnion.obj A B)) :=
  boundaryOps.comp (boundaryOps.assoc B A B) (boundaryOps.comp (boundaryOps.pair (boundaryOps.twistedSwap A B)
    (boundaryOps.ident B))
    (boundaryOps.swap B (disjointUnion.obj A B)))

/-- For the two components of |N⟩_Bord with N : A ⟶ A, twist Ā
before the symmetry, identifying A with Ā̄. By (3.24) this amounts
to twisting A after the symmetry as in the correction to (A.32). -/
def exchange (A : Obj) : boundaryOps.Iso (disjointUnion.obj A (kets.bar A)) (disjointUnion.obj (kets.bar A)
    (kets.bar (kets.bar A))) :=
  boundaryOps.comp (boundaryOps.pair (boundaryOps.ident _) (boundaryOps.double A))
    (boundaryOps.twistedSwap A (kets.bar A))

/-- The part of (3.23)–(3.24) used here. For composable bordisms
g : X ⟶ A and f : A ⟶ B, compose θ_B ∘ f = f ∘ θ_A on the right
with g. This states naturality using only `post`. The geometric
hypothesis is naturality on all bordisms. The remaining equations
give θ on disjoint unions and ∅. -/
structure TwistLaws (boundaryOps : BoundaryOps kets) : Prop where
  natural : ∀ (A B X : Obj) (f : bordisms.Hom A B) (g : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.twist B) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
      (boundaryOps.twist A) g)
  pair : ∀ A B, boundaryOps.twist (disjointUnion.obj A B) = boundaryOps.pair (boundaryOps.twist A)
    (boundaryOps.twist B)
  empty : boundaryOps.twist spatial.empty = boundaryOps.ident spatial.empty

end BoundaryOps

/-- Definition 4.6 with the tensor product specified on pairs of
vectors. `map` is the action of unitary isomorphisms of spatial
𝓧-manifolds. Spin–statistics is proved separately. -/
structure QFTWithBilinearTensorMap (boundaryOps : BoundaryOps kets) (partitionFunction :
    PartitionFunction reflection) where
  evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders
  gradedTensor : evolution.GradedFactorization disjointUnion
  map : ∀ {A B}, boundaryOps.Iso A B → (evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B)
  post : ∀ {A B C} (u : boundaryOps.Iso B C) (f : bordisms.Hom A B) x,
    evolution.op (boundaryOps.post u f) x = map u (evolution.op f x)
  ident : ∀ A x, map (boundaryOps.ident A) x = x
  comp : ∀ {A B C} (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) x, map (boundaryOps.comp u v) x =
    map u (map v x)
  pair : ∀ {A B C E} (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) x y,
    map (boundaryOps.pair u v) (gradedTensor.pure A C x y) = gradedTensor.pure B E (map u x) (map v y)
  unitL : ∀ A x, map (boundaryOps.unitL A) x = gradedTensor.pure spatial.empty A evolution.one x
  unitR : ∀ A x, map (boundaryOps.unitR A) x = gradedTensor.pure A spatial.empty x evolution.one
  assoc : ∀ A B C x y z, map (boundaryOps.assoc A B C) (gradedTensor.pure _ C (gradedTensor.pure A B x y) z) =
    gradedTensor.pure A _ x (gradedTensor.pure B C y z)
  reassoc : ∀ A B C x y z, map (boundaryOps.reassoc A B C) (gradedTensor.pure A _ x (gradedTensor.pure B C
    y z)) =
    gradedTensor.pure _ C (gradedTensor.pure A B x y) z
  swap : ∀ A B (p q : Bool) x y,
    (gradedTensor.grade A).Homogeneous p x → (gradedTensor.grade B).Homogeneous q y →
    map (boundaryOps.swap A B) (gradedTensor.pure A B x y) =
      (if p && q then (-1 : ℂ) else 1) • gradedTensor.pure B A y x

namespace QFTWithBilinearTensorMap

variable {boundaryOps : BoundaryOps.{i} kets} (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)
  {A B : Obj}

/-- Boundary unitaries are even because every positive bordism is even. -/
theorem even_map (u : boundaryOps.Iso A B) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.gradedTensor.grade B).parity (𝒵.map u x) = 𝒵.map u ((𝒵.gradedTensor.grade A).parity x) := by
  apply tendsto_nhds_unique
    ((𝒵.gradedTensor.grade B).parity.continuous.continuousAt.tendsto.comp
      ((𝒵.map u).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x)))
  apply ((𝒵.map u).continuous.continuousAt.tendsto.comp
    (𝒵.evolution.nondegenerate A ((𝒵.gradedTensor.grade A).parity x))).congr'
  refine Eventually.of_forall fun t => ?_
  simpa only [𝒵.post, Function.comp_apply] using
    (𝒵.gradedTensor.even_op (boundaryOps.post u (cylinders.cyl A t)) x).symm

end QFTWithBilinearTensorMap
end Wormholes.TracePairingData
