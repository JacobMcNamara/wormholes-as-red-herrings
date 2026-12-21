module

public import Wormholes.BUCategoryTensor
public import Wormholes.BUCanonicalFunctorProducts
public import Wormholes.BUQFTCoherent
public import Wormholes.BUEmbeddingTensorUnit
public import Wormholes.BUEmbeddingTensorSwap

/-!
# The canonical symmetric monoidal theory on the completion

The boundary symmetry acts by the postcomposition multiplier. Products,
associators, unit maps and swaps use the one-term comparison of the
canonical tensor category, and the tensor unit is the Hartle–Hawking object ∅.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBU CBUvN

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws)

attribute [local irreducible] CBU.instCategory tensor tensorMap embeddingTensor
attribute [local irreducible] tensorSwap tensorAssoc insertL insertR

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

section

attribute [local irreducible] embedding

theorem canonicalFunctor_assoc (A B X : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (embeddingTensor symmetricLaws d[A] d[B]).hom ▷ (canonicalFunctor.{w} partitionFunction traceFolds).obj X ≫
      (embeddingTensor symmetricLaws d[disjointUnion.obj A B] d[X]).hom ≫ ofBoundaryIso symmetricLaws
        (boundaryOps.assoc A B X) =
      (α_ ((canonicalFunctor.{w} partitionFunction traceFolds).obj A)
        ((canonicalFunctor.{w} partitionFunction traceFolds).obj B) ((canonicalFunctor.{w} partitionFunction
        traceFolds).obj X)).hom ≫
      (canonicalFunctor.{w} partitionFunction traceFolds).obj A ◁ (embeddingTensor symmetricLaws d[B] d[X]).hom ≫
      (embeddingTensor symmetricLaws d[A] d[disjointUnion.obj B X]).hom :=
  (embeddingTensor_assoc.{w} symmetricLaws d[A] d[B] d[X]).symm

theorem canonicalFunctor_swap (A B : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws C unitorLaws
    (β_ ((canonicalFunctor.{w} partitionFunction traceFolds).obj A) ((canonicalFunctor.{w} partitionFunction
      traceFolds).obj B)).hom ≫
      (embeddingTensor symmetricLaws d[B] d[A]).hom =
      (embeddingTensor symmetricLaws d[A] d[B]).hom ≫ ofBoundaryIso symmetricLaws (boundaryOps.swap A B) :=
  embeddingTensor_swap.{w} symmetricLaws d[A] d[B]

end

theorem unit_left_identity {T : Type*} [Category* T] [MonoidalCategory T]
    {X Y : T} {m : 𝟙_ T ⊗ X ⟶ Y} {i : X ⟶ Y} (h : (λ_ X).inv ≫ m = i) :
    (λ_ X).inv ≫ (Iso.refl (𝟙_ T)).hom ▷ X ≫ m = i := by
  rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, h]

theorem unit_right_identity {T : Type*} [Category* T] [MonoidalCategory T]
    {X Y : T} {m : X ⊗ 𝟙_ T ⟶ Y} {i : X ⟶ Y} (h : (ρ_ X).inv ≫ m = i) :
    (ρ_ X).inv ≫ X ◁ (Iso.refl (𝟙_ T)).hom ≫ m = i := by
  rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp, h]

theorem canonicalFunctor_left (A : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (λ_ ((canonicalFunctor.{w} partitionFunction traceFolds).obj A)).inv ≫
      (embeddingTensor symmetricLaws d[spatial.empty] d[A]).hom =
      ofBoundaryIso symmetricLaws (boundaryOps.unitL A) :=
  embeddingTensor_insertL.{w} symmetricLaws unitorLaws d[A]

theorem canonicalFunctor_right (A : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (ρ_ ((canonicalFunctor.{w} partitionFunction traceFolds).obj A)).inv ≫
      (embeddingTensor symmetricLaws d[A] d[spatial.empty]).hom =
      ofBoundaryIso symmetricLaws (boundaryOps.unitR A) :=
  embeddingTensor_insertR.{w} symmetricLaws unitorLaws d[A]

/-- The geometric theory has exactly the prescribed closed amplitudes. -/
def canonicalMonoidal :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws C unitorLaws
    (canonicalFunctor.{w} partitionFunction traceFolds).UnitarySymmetricMonoidal boundaryOps partitionFunction :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    symmetric symmetricLaws C unitorLaws
  { tensor_dagger := (tensorAction.{w} (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) symmetricLaws C unitorLaws).adjoint
    tensorator := fun A B => embeddingTensor symmetricLaws d[A] d[B]
    unitary := fun A B => (embeddingTensor.{w} symmetricLaws d[A] d[B]).isUnitary_hom_iff.mpr
      (embeddingTensor_unitary.{w} symmetricLaws d[A] d[B]).symm
    natural := fun {_ _ _ _} f g => canonicalFunctor_pair.{w} symmetricLaws f g
    iso := fun {_ _} p => ofBoundaryIso.{w} symmetricLaws p
    iso_unitary := fun {_ _} p => ofBoundaryIso_unitary.{w} symmetricLaws p
    post := fun {_ _ _} p f => canonicalFunctor_post.{w} symmetricLaws p f
    nonzero := canonicalFunctor_nonzero.{w} cylinders spatial
    scalar := canonicalFunctor_scalar.{w} spatial
    unitIso := Iso.refl _
    unitary_ε := IsUnitary.id _
    left := fun A => unit_left_identity (canonicalFunctor_left.{w} (partitionFunction := partitionFunction)
      (traceFolds := traceFolds) symmetricLaws C unitorLaws A)
    right := fun A => unit_right_identity (canonicalFunctor_right.{w} (partitionFunction := partitionFunction)
      (traceFolds := traceFolds) symmetricLaws C unitorLaws A)
    assoc := fun A B X => canonicalFunctor_assoc.{w} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) symmetricLaws C unitorLaws A B X
    swap := fun A B => canonicalFunctor_swap.{w} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) symmetricLaws C unitorLaws A B }

end Wormholes.TracePairingData.CBU
