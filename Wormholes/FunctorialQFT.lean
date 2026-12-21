module

public import Wormholes.BoundaryActions
public import Wormholes.PureTensorsAndTensorUnitaries

/-!
# Unitary functorial QFTs (Definition 4.6)

For `𝒵 : FunctorialQFT boundaryOps partitionFunction` the first field `𝒵.evolution` contains
the Hilbert spaces ℋ̃_B and operators N̂ of (4.5)–(4.7).
In particular `𝒵.evolution.nondegenerate` is (4.8),

    Ĉ_B(β)x ⟶ x    as β ↓ 0, for every x ∈ ℋ̃_B.

The limit is in norm for each x. No cylinder at β = 0 is needed.
For the QFT of Theorem 1.1(a), `fiberOp_strong` proves this
on the extended Hilbert space (9.10).

`𝒵.evolution.emptyUnitary` and `𝒵.tensor` give the unitary identifications
in (4.9). The equations on pure tensors determine the maps on the
completed tensor products. `𝒵.swap` includes the Koszul sign.
`𝒵.evolution.adjoint` is (4.10). The antiunitary 𝒯̂_B in (4.11) is
constructed by contracting the state |C_B(t)⟩ and taking t ↓ 0,
as proved in CylinderAntiunitary. The expansion (5.13) of the
thermofield double then determines 𝒯̂_B at any one β > 0.

`QFTWithBilinearTensorMap` expresses the same tensor structure by bilinear maps.
The two presentations are equivalent.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

/-- A non-degenerate unitary symmetric monoidal functor to sHilb
with partition function ζ (Definition 4.6). -/
structure FunctorialQFT (boundaryOps : BoundaryOps kets) (partitionFunction : PartitionFunction reflection) where
  /-- The Hilbert spaces, bordism operators, identification at ∅
  and adjoints. Non-degeneracy (4.8) is the field `evolution.nondegenerate`. -/
  evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders
  grade : ∀ A, Grading (evolution.stateSpace A)
  /-- The unitary ℋ̃_A ⊗ ℋ̃_B ≃ ℋ̃_{A ⊔ B} of (4.9). -/
  tensor : ∀ A B, HilbertTensor (evolution.stateSpace A) (evolution.stateSpace B) ≃ₗᵢ[ℂ] evolution.stateSpace
    (disjointUnion.obj A B)
  even_unit : (grade spatial.empty).parity evolution.one = evolution.one
  even_op : ∀ {A B} (f : bordisms.Hom A B) (x : evolution.stateSpace A),
    (grade B).parity (evolution.op f x) = evolution.op f ((grade A).parity x)
  even_tensor : ∀ A B (x : evolution.stateSpace A) (y : evolution.stateSpace B),
    (grade (disjointUnion.obj A B)).parity (tensor A B (HilbertTensor.pure x y)) =
      tensor A B (HilbertTensor.pure ((grade A).parity x) ((grade B).parity y))
  tensor_naturality : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C),
    evolution.op (disjointUnion.pair f g) (tensor A C (HilbertTensor.pure x y)) =
      tensor B E (HilbertTensor.pure (evolution.op f x) (evolution.op g y))
  /-- Unitary isomorphisms of spatial manifolds act on ℋ̃. Their
  action is even by non-degeneracy applied to positive cylinders. -/
  map : ∀ {A B}, boundaryOps.Iso A B → (evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B)
  /-- Changing the outgoing boundary identification by u acts by û. -/
  post : ∀ {A B C} (u : boundaryOps.Iso B C) (f : bordisms.Hom A B) x,
    evolution.op (boundaryOps.post u f) x = map u (evolution.op f x)
  ident : ∀ A x, map (boundaryOps.ident A) x = x
  comp : ∀ {A B C} (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) x,
    map (boundaryOps.comp u v) x = map u (map v x)
  pair : ∀ {A B C E} (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) x y,
    map (boundaryOps.pair u v) (tensor A C (HilbertTensor.pure x y)) =
      tensor B E (HilbertTensor.pure (map u x) (map v y))
  unitL : ∀ A x, map (boundaryOps.unitL A) x =
    tensor spatial.empty A (HilbertTensor.pure evolution.one x)
  unitR : ∀ A x, map (boundaryOps.unitR A) x =
    tensor A spatial.empty (HilbertTensor.pure x evolution.one)
  assoc : ∀ A B C x y z,
    map (boundaryOps.assoc A B C)
      (tensor (disjointUnion.obj A B) C (HilbertTensor.pure (tensor A B (HilbertTensor.pure x y)) z)) =
    tensor A (disjointUnion.obj B C) (HilbertTensor.pure x (tensor B C (HilbertTensor.pure y z)))
  reassoc : ∀ A B C x y z,
    map (boundaryOps.reassoc A B C)
      (tensor A (disjointUnion.obj B C) (HilbertTensor.pure x (tensor B C (HilbertTensor.pure y z)))) =
    tensor (disjointUnion.obj A B) C (HilbertTensor.pure (tensor A B (HilbertTensor.pure x y)) z)
  /-- The symmetry of super-Hilbert spaces. Spin–statistics, which
  identifies the operator of θ_B with fermion parity, is proved separately. -/
  swap : ∀ A B (p q : Bool) x y,
    (grade A).Homogeneous p x → (grade B).Homogeneous q y →
    map (boundaryOps.swap A B) (tensor A B (HilbertTensor.pure x y)) =
      (if p && q then (-1 : ℂ) else 1) • tensor B A (HilbertTensor.pure y x)

namespace FunctorialQFT

variable {boundaryOps : BoundaryOps.{i} kets} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- The bilinear pure tensors induced by the supplied tensor unitary. -/
def pure (A B : Obj) : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B →L[ℂ] 𝒵.evolution.stateSpace
    (disjointUnion.obj A B) :=
  (HilbertPair.ofUnitary (𝒵.tensor A B)).pure

@[simp]
theorem pure_apply (A B : Obj) (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    𝒵.pure A B x y = 𝒵.tensor A B (HilbertTensor.pure x y) := rfl

/-- The graded bilinear factorization equivalent to the tensor unitaries. -/
def gradedFactorization : 𝒵.evolution.GradedFactorization disjointUnion where
  toFactorization := EuclideanEvolution.Factorization.ofTensorUnitary 𝒵.tensor 𝒵.tensor_naturality
  grade := 𝒵.grade
  even_unit := 𝒵.even_unit
  even_op := 𝒵.even_op
  even_pure := 𝒵.even_tensor

/-- Pass to the bilinear formulation, retaining the evolution, grading, and
boundary action definitionally. -/
def toQFTWithBilinearTensorMap : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction where
  evolution := 𝒵.evolution
  gradedTensor := 𝒵.gradedFactorization
  map := 𝒵.map
  post := 𝒵.post
  ident := 𝒵.ident
  comp := 𝒵.comp
  pair := 𝒵.pair
  unitL := 𝒵.unitL
  unitR := 𝒵.unitR
  assoc := 𝒵.assoc
  reassoc := 𝒵.reassoc
  swap := 𝒵.swap

@[simp]
theorem toQFTWithBilinearTensorMap_evolution : 𝒵.toQFTWithBilinearTensorMap.evolution = 𝒵.evolution := rfl

@[simp]
theorem toQFTWithBilinearTensorMap_grade (A : Obj) :
    𝒵.toQFTWithBilinearTensorMap.gradedTensor.grade A = 𝒵.grade A := rfl

@[simp]
theorem toQFTWithBilinearTensorMap_map {A B : Obj} (u : boundaryOps.Iso A B) :
    𝒵.toQFTWithBilinearTensorMap.map u = 𝒵.map u := rfl

@[simp]
theorem toQFTWithBilinearTensorMap_pure (A B : Obj) (x : 𝒵.evolution.stateSpace A)
    (y : 𝒵.evolution.stateSpace B) :
    𝒵.toQFTWithBilinearTensorMap.gradedTensor.pure A B x y = 𝒵.tensor A B (HilbertTensor.pure x y) := rfl

/-- The boundary action is even, by non-degeneracy (4.8). -/
theorem even_map {A B : Obj} (u : boundaryOps.Iso A B) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.grade B).parity (𝒵.map u x) = 𝒵.map u ((𝒵.grade A).parity x) :=
  𝒵.toQFTWithBilinearTensorMap.even_map u x

end FunctorialQFT

namespace QFTWithBilinearTensorMap

variable {boundaryOps : BoundaryOps.{i} kets} (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)

/-- Replace bilinear factorization by its canonical Hilbert tensor unitaries. -/
def toFunctorialQFT : FunctorialQFT.{h} boundaryOps partitionFunction where
  evolution := 𝒵.evolution
  grade := 𝒵.gradedTensor.grade
  tensor := 𝒵.gradedTensor.toFactorization.tensorUnitary
  even_unit := 𝒵.gradedTensor.even_unit
  even_op := 𝒵.gradedTensor.even_op
  even_tensor A B x y := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.gradedTensor.even_pure A B x y
  tensor_naturality := 𝒵.gradedTensor.toFactorization.tensorUnitary_naturality
  map := 𝒵.map
  post := 𝒵.post
  ident := 𝒵.ident
  comp := 𝒵.comp
  pair u v x y := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.pair u v x y
  unitL A x := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.unitL A x
  unitR A x := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.unitR A x
  assoc A B C x y z := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.assoc A B C x y z
  reassoc A B C x y z := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.reassoc A B C x y z
  swap A B p q x y hx hy := by
    simpa only [EuclideanEvolution.Factorization.tensorUnitary_pure] using 𝒵.swap A B p q x y hx hy

@[simp]
theorem toFunctorialQFT_evolution : 𝒵.toFunctorialQFT.evolution = 𝒵.evolution := rfl

@[simp]
theorem toFunctorialQFT_grade (A : Obj) :
    𝒵.toFunctorialQFT.grade A = 𝒵.gradedTensor.grade A := rfl

@[simp]
theorem toFunctorialQFT_map {A B : Obj} (u : boundaryOps.Iso A B) :
    𝒵.toFunctorialQFT.map u = 𝒵.map u := rfl

@[simp]
theorem toFunctorialQFT_tensor_pure (A B : Obj) (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    𝒵.toFunctorialQFT.tensor A B (HilbertTensor.pure x y) = 𝒵.gradedTensor.pure A B x y :=
  𝒵.gradedTensor.toFactorization.tensorUnitary_pure A B x y

end QFTWithBilinearTensorMap
end Wormholes.TracePairingData
