module

public import WStar.CStarTensor
public import Wormholes.BUBordismDaggerFunctor
public import Wormholes.BoundaryGluing

/-!
# Tensor products for a 𝒟-valued unitary QFT (Definition C.1)

The operator norm calculation needs the unitary tensorator, its
naturality, the action of unitary isomorphisms of spatial manifolds
and the values ζ(M) on closed manifolds. We also record compatibility
of ⊗ with † in 𝒟 and that 𝒵(∅) is nonzero. The latter follows for
a QFT with simple tensor unit. Coherence is supplied separately
by `UnitarySymmetricMonoidal`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}

/-- The part of the data in (C.1) used to compare operator norms in (C.4)–(C.5). -/
structure TensorProductData (𝒵 : BordismDaggerFunctor bordisms C) (boundaryOps : BoundaryOps kets)
    (partitionFunction : PartitionFunction reflection) where
  tensor_dagger : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
    TauCeti.dagger (f ⊗ₘ g) = TauCeti.dagger f ⊗ₘ TauCeti.dagger g
  tensorator : ∀ A B, 𝒵.obj A ⊗ 𝒵.obj B ≅ 𝒵.obj (disjointUnion.obj A B)
  unitary : ∀ A B, IsUnitary (tensorator A B).hom
  natural : ∀ {A B X Y} (f : bordisms.Hom A B) (g : bordisms.Hom X Y),
    (𝒵.map f ⊗ₘ 𝒵.map g) ≫ (tensorator B Y).hom = (tensorator A X).hom ≫ 𝒵.map (disjointUnion.pair f g)
  iso : ∀ {A B}, boundaryOps.Iso A B → (𝒵.obj A ⟶ 𝒵.obj B)
  iso_unitary : ∀ {A B} (u : boundaryOps.Iso A B), IsUnitary (iso u)
  post : ∀ {A B X} (u : boundaryOps.Iso B X) (f : bordisms.Hom A B), 𝒵.map (boundaryOps.post u f) = 𝒵.map f ≫
    iso u
  nonzero : ¬ Limits.IsZero (𝒵.obj spatial.empty)
  scalar : ∀ f, 𝒵.map f = partitionFunction.ζ (spatial.closed f) • 𝟙 (𝒵.obj spatial.empty)

namespace TensorProductData

variable (T : 𝒵.TensorProductData boundaryOps partitionFunction) {A B X Y V W : Obj}


/-- Product of target arrows in the coordinates of the bordism objects. -/
def pair (f : 𝒵.obj A ⟶ 𝒵.obj B) (g : 𝒵.obj X ⟶ 𝒵.obj Y) :
    𝒵.obj (disjointUnion.obj A X) ⟶ 𝒵.obj (disjointUnion.obj B Y) :=
  (T.tensorator A X).inv ≫ (f ⊗ₘ g) ≫ (T.tensorator B Y).hom

theorem pair_map (f : bordisms.Hom A B) (g : bordisms.Hom X Y) :
    T.pair (𝒵.map f) (𝒵.map g) = 𝒵.map (disjointUnion.pair f g) := by
  rw [pair, T.natural, Iso.inv_hom_id_assoc]

theorem pair_comp (f : 𝒵.obj A ⟶ 𝒵.obj B) (g : 𝒵.obj X ⟶ 𝒵.obj Y)
    (h : 𝒵.obj B ⟶ 𝒵.obj V) (i : 𝒵.obj Y ⟶ 𝒵.obj W) :
    T.pair f g ≫ T.pair h i = T.pair (f ≫ h) (g ≫ i) := by
  simp only [pair, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_comp_tensorHom]

section Linear

variable [MonoidalPreadditive C]
  (f f' : 𝒵.obj A ⟶ 𝒵.obj B) (g g' : 𝒵.obj X ⟶ 𝒵.obj Y)

@[simp] theorem pair_zero : T.pair f (0 : 𝒵.obj X ⟶ 𝒵.obj Y) = 0 := by
  simp [pair]

@[simp] theorem zero_pair : T.pair (0 : 𝒵.obj A ⟶ 𝒵.obj B) g = 0 := by
  simp [pair]

theorem pair_add : T.pair f (g + g') = T.pair f g + T.pair f g' := by
  simp only [pair, MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]

theorem add_pair : T.pair (f + f') g = T.pair f g + T.pair f' g := by
  simp only [pair, MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]

variable [MonoidalLinear ℂ C]

theorem pair_smul (a : ℂ) : T.pair f (a • g) = a • T.pair f g := by
  simp only [pair, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

theorem smul_pair (a : ℂ) : T.pair (a • f) g = a • T.pair f g := by
  simp only [pair, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

end Linear

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

open scoped WStar.HomNorm

theorem norm_pair_le (f : 𝒵.obj A ⟶ 𝒵.obj B) (g : 𝒵.obj X ⟶ 𝒵.obj Y) :
    ‖T.pair f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [pair, ← (T.tensorator A X).dagger_hom_eq_inv_of_isUnitary (T.unitary A X),
    WStar.norm_unitary_comp (T.unitary A X).dagger, WStar.norm_comp_unitary _ (T.unitary B Y)]
  exact WStar.norm_tensorHom_le T.tensor_dagger f g

end TensorProductData

end Wormholes.TracePairingData.BordismDaggerFunctor
