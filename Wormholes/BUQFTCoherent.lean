module

public import Wormholes.BUQFTTensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The unitary symmetric monoidal structure of (C.1)

The unitary ε identifies the tensor unit with 𝒵(∅), and μ is
the tensorator for disjoint union. We impose the left and right
unit, associativity and symmetry diagrams. Together with
`Nondegenerate` this describes the 𝒟-valued unitary QFT of
Definition C.1 with partition function ζ.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] [SymmetricCategory C]

/-- The unitary symmetric monoidal structure and the partition function condition. -/
structure UnitarySymmetricMonoidal (𝒵 : BordismDaggerFunctor bordisms C) (boundaryOps : BoundaryOps kets)
    (partitionFunction : PartitionFunction reflection)
    extends 𝒵.TensorProductData boundaryOps partitionFunction where
  unitIso : 𝟙_ C ≅ 𝒵.obj spatial.empty
  unitary_ε : IsUnitary unitIso.hom
  left : ∀ A, (λ_ (𝒵.obj A)).inv ≫ unitIso.hom ▷ 𝒵.obj A ≫ (tensorator spatial.empty A).hom = iso (boundaryOps.unitL A)
  right : ∀ A, (ρ_ (𝒵.obj A)).inv ≫ 𝒵.obj A ◁ unitIso.hom ≫ (tensorator A spatial.empty).hom = iso (boundaryOps.unitR A)
  assoc : ∀ A B V, (tensorator A B).hom ▷ 𝒵.obj V ≫ (tensorator (disjointUnion.obj A B) V).hom ≫ iso (boundaryOps.assoc A B V) =
    (α_ (𝒵.obj A) (𝒵.obj B) (𝒵.obj V)).hom ≫ 𝒵.obj A ◁ (tensorator B V).hom ≫ (tensorator A (disjointUnion.obj B V)).hom
  swap : ∀ A B, (β_ (𝒵.obj A) (𝒵.obj B)).hom ≫ (tensorator B A).hom =
    (tensorator A B).hom ≫ iso (boundaryOps.swap A B)

end Wormholes.TracePairingData.BordismDaggerFunctor
