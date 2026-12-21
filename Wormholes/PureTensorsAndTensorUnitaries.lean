module

public import Wormholes.HilbertPair
public import Wormholes.TensorRepresentation

/-!
# The two formulations of Hilbert space factorization (4.9)

A bilinear pure tensor map satisfying the inner product formula and
the density condition extends to a unitary from the completed Hilbert
tensor product onto the Hilbert space of the disjoint union. Naturality
with respect to pairs of bordisms is equivalent in the two formulations.
The coherence conditions of Definition 4.6 are imposed separately.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {disjointUnion : bordisms.TensorData}

namespace Factorization

@[ext]
theorem ext_pure {V W : Factorization evolution disjointUnion}
    (h : ∀ A B (x : evolution.stateSpace A) (y : evolution.stateSpace B), V.pure A B x y = W.pure A B x y) :
      V = W := by
  have hp : V.pure = W.pure := by
    funext A B
    ext x y
    exact h A B x y
  cases V
  cases W
  cases hp
  rfl

variable (V : Factorization evolution disjointUnion)

/-- The pure tensors of a supplied factorization form a Hilbert tensor pair. -/
def hilbertPair (A B : Obj) : HilbertPair (evolution.stateSpace A) (evolution.stateSpace B)
    (evolution.stateSpace (disjointUnion.obj A B)) where
  pure := V.pure A B
  pure_inner := V.pure_inner A B
  pure_dense := V.pure_dense A B

/-- The canonical completed tensor product realizes the supplied factorization. -/
def tensorUnitary (A B : Obj) :
    HilbertTensor (evolution.stateSpace A) (evolution.stateSpace B) ≃ₗᵢ[ℂ] evolution.stateSpace
      (disjointUnion.obj A B) :=
  (V.hilbertPair A B).toUnitary

@[simp]
theorem tensorUnitary_pure (A B : Obj) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    V.tensorUnitary A B (HilbertTensor.pure x y) = V.pure A B x y :=
  (V.hilbertPair A B).toUnitary_pure x y

@[simp]
theorem tensorUnitary_symm_pure (A B : Obj) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    (V.tensorUnitary A B).symm (V.pure A B x y) = HilbertTensor.pure x y := by
  rw [← V.tensorUnitary_pure, LinearIsometryEquiv.symm_apply_apply]

/-- Geometric disjoint union is natural under the canonical tensor unitary. -/
theorem tensorUnitary_naturality {A B C E : Obj}
    (f : bordisms.Hom A B) (g : bordisms.Hom C E) (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    evolution.op (disjointUnion.pair f g) (V.tensorUnitary A C (HilbertTensor.pure x y)) =
      V.tensorUnitary B E (HilbertTensor.pure (evolution.op f x) (evolution.op g y)) := by
  simp only [V.tensorUnitary_pure]
  exact V.naturality f g x y

/-- A natural family of tensor unitaries supplies factorization data. -/
def ofTensorUnitary
    (T : ∀ A B, HilbertTensor (evolution.stateSpace A) (evolution.stateSpace B) ≃ₗᵢ[ℂ] evolution.stateSpace
      (disjointUnion.obj A B))
    (hT : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
      (x : evolution.stateSpace A) (y : evolution.stateSpace C),
      evolution.op (disjointUnion.pair f g) (T A C (HilbertTensor.pure x y)) =
        T B E (HilbertTensor.pure (evolution.op f x) (evolution.op g y))) :
          Factorization evolution disjointUnion where
  pure A B := (HilbertPair.ofUnitary (T A B)).pure
  pure_inner A B := (HilbertPair.ofUnitary (T A B)).pure_inner
  pure_dense A B := (HilbertPair.ofUnitary (T A B)).pure_dense
  naturality f g x y := by
    simpa only [HilbertPair.ofUnitary_pure] using hT f g x y

@[simp]
theorem ofTensorUnitary_pure
    (T : ∀ A B, HilbertTensor (evolution.stateSpace A) (evolution.stateSpace B) ≃ₗᵢ[ℂ] evolution.stateSpace
      (disjointUnion.obj A B))
    (hT : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
      (x : evolution.stateSpace A) (y : evolution.stateSpace C),
      evolution.op (disjointUnion.pair f g) (T A C (HilbertTensor.pure x y)) =
        T B E (HilbertTensor.pure (evolution.op f x) (evolution.op g y)))
    (A B : Obj) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    (ofTensorUnitary T hT).pure A B x y = T A B (HilbertTensor.pure x y) :=
  HilbertPair.ofUnitary_pure (T A B) x y

@[simp]
theorem ofTensorUnitary_tensorUnitary :
    ofTensorUnitary V.tensorUnitary
      (fun f g x y => V.tensorUnitary_naturality f g x y) = V := by
  apply ext_pure
  intro A B x y
  exact V.tensorUnitary_pure A B x y

@[simp]
theorem tensorUnitary_ofTensorUnitary
    (T : ∀ A B, HilbertTensor (evolution.stateSpace A) (evolution.stateSpace B) ≃ₗᵢ[ℂ] evolution.stateSpace
      (disjointUnion.obj A B))
    (hT : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
      (x : evolution.stateSpace A) (y : evolution.stateSpace C),
      evolution.op (disjointUnion.pair f g) (T A C (HilbertTensor.pure x y)) =
        T B E (HilbertTensor.pure (evolution.op f x) (evolution.op g y)))
    (A B : Obj) : (ofTensorUnitary T hT).tensorUnitary A B = T A B := by
  change (HilbertPair.ofUnitary (T A B)).toUnitary = T A B
  exact HilbertPair.toUnitary_ofUnitary (T A B)

end Factorization
end Wormholes.TracePairingData.EuclideanEvolution
