module

public import Wormholes.BUTensoratorFromBordisms
public import Wormholes.BUQFTBraided
public import Wormholes.BUQFTFaithful

/-!
# The monoidal universal property of the Cauchy completion

A normal extension of a nondegenerate unitary theory acquires the
symmetric monoidal structure, with a monoidal comparison on the original
bordisms. The comparison between any two such extensions is monoidal.
The generation and norm theorems also give faithfulness.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

open scoped CBU CBUvN

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {𝒵 : BordismDaggerFunctor bordisms C} {targetStructure : WStar.Presentation C}

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

def WStarExtension.comparison (E : WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure) :
    Restriction (CBU.canonicalFunctor.{w} partitionFunction traceFolds) 𝒵 E.functor where
  app := E.restriction
  unitary := E.unitary
  natural := E.natural

variable [MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds)]
  [SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalCategory C] [SymmetricCategory C]

/-- An extension to the completed category with unitary tensor product and
unit constraints and a monoidal restriction to all original bordisms. -/
structure SymmetricMonoidalExtension
    (T : (CBU.canonicalFunctor.{w} partitionFunction traceFolds).UnitarySymmetricMonoidal boundaryOps
      partitionFunction) (L : 𝒵.UnitarySymmetricMonoidal boundaryOps partitionFunction)
    (targetStructure : WStar.Presentation C) extends WStarExtension.{w} 𝒵 partitionFunction traceFolds
      targetStructure where
  [braided : functor.Braided]
  unitary_unit : IsUnitary (ε functor)
  unitary_product : ∀ X Y, IsUnitary (μ functor X Y)
  monoidal : toWStarExtension.comparison.IsMonoidal T L

attribute [instance] SymmetricMonoidalExtension.braided

variable [MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (T : (CBU.canonicalFunctor.{w} partitionFunction traceFolds).UnitarySymmetricMonoidal boundaryOps
    partitionFunction) (L : 𝒵.UnitarySymmetricMonoidal boundaryOps partitionFunction)
  (s : (CBU.presentation.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).TensorAction)
  (t : targetStructure.TensorNormal) (n : 𝒵.Nondegenerate targetStructure cylinders)

attribute [local irreducible] CBU.embedding CBU.presentation

include s t n in
theorem WStarExtension.exists_braided (E : WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure) :
    ∃ b : E.functor.Braided, letI := b
      IsUnitary (ε E.functor) ∧ (∀ X Y, IsUnitary (μ E.functor X Y)) ∧
        E.comparison.IsMonoidal T L := by
  let a : targetStructure.TensorAction := { toTensorNormal := t, adjoint := L.tensor_dagger }
  obtain ⟨m, hm⟩ := CBU.tensorator_of_bordisms cylinders E.normal s a
    (E.comparison.product T L) (E.comparison.product_unitary T L)
    (fun {_ _ _ _} f g => E.comparison.product_natural T L f g)
  exact E.comparison.exists_braided T L CBU.embedding_generates
    (fun X => ⟨X.obj, rfl⟩) E.normal a n m hm

variable {T L}

namespace SymmetricMonoidalExtension

variable (E N : SymmetricMonoidalExtension T L targetStructure) (gluing : boundaryOps.Gluing)

include t n gluing in
omit [MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds)]
    [MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds)] in
theorem existsUnique_comparison :
    ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
      ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.{w}.obj ⟨A⟩) = (N.restriction A).hom := by
  obtain ⟨e, ⟨he, hr⟩, hu⟩ := E.toWStarExtension.existsUnique_comparison
    (L.toTensorProductData.bounded gluing traceFolds) n N.toWStarExtension
  have hm := E.toWStarExtension.comparison.monoidal_comparison T L CBU.embedding_generates
    (fun X => ⟨X.obj, rfl⟩) E.normal ⟨t, L.tensor_dagger⟩ N.toWStarExtension.comparison
    E.monoidal N.monoidal e.hom hr
  exact ⟨e, ⟨he, hm, hr⟩, fun i hi => hu i ⟨hi.1, hi.2.2⟩⟩

end SymmetricMonoidalExtension

variable (T L)

include s t n in
theorem universal_symmetric_extension (gluing : boundaryOps.Gluing) (c : WStar.IsCauchyComplete.{w} C) :
    ∃ E : SymmetricMonoidalExtension T L targetStructure, E.functor.Faithful ∧
      ∀ N : SymmetricMonoidalExtension T L targetStructure,
        ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
          ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.{w}.obj ⟨A⟩) =
            (N.restriction A).hom := by
  obtain ⟨E⟩ := exists_extension (L.toTensorProductData.bounded gluing traceFolds) n c
  obtain ⟨b, hu, hm, hr⟩ := E.exists_braided T L s t n
  let V : SymmetricMonoidalExtension T L targetStructure := {
    toWStarExtension := E, braided := b,
    unitary_unit := hu, unitary_product := hm, monoidal := hr }
  exact ⟨V, E.faithful L.toTensorProductData gluing n, fun N => V.existsUnique_comparison t n N gluing⟩

end Wormholes.TracePairingData.BordismDaggerFunctor
