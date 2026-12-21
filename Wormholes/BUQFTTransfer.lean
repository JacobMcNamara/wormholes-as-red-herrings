module

public import Wormholes.BUQFTCoherent
public import WStar.Tensorator

/-!
# Product comparisons forced by a restriction to bordisms

Naturality on positive cylinders determines the action of boundary
isomorphisms. The unit and product comparisons on the generating
objects are forced by the corresponding data of the two theories.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [Preadditive E] [Linear ℂ E] [DaggerCategory E]

/-- A unitary comparison on the original bordisms. -/
structure Restriction (𝒵₁ : BordismDaggerFunctor bordisms C) (𝒵₂ : BordismDaggerFunctor bordisms E)
    (H : C ⥤ E) where
  app : ∀ A, 𝒵₂.obj A ≅ H.obj (𝒵₁.obj A)
  unitary : ∀ A, IsUnitary (app A).hom
  natural : ∀ {A B} (f : bordisms.Hom A B), 𝒵₂.map f ≫ (app B).hom = (app A).hom ≫ H.map (𝒵₁.map f)

namespace Restriction

attribute [reassoc] natural

variable {𝒵₁ : BordismDaggerFunctor bordisms C} {𝒵₂ : BordismDaggerFunctor bordisms E} {H : C ⥤ E}
  (r : Restriction 𝒵₁ 𝒵₂ H)
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory E] [SymmetricCategory E]
  (T : 𝒵₁.UnitarySymmetricMonoidal boundaryOps partitionFunction) (L : 𝒵₂.UnitarySymmetricMonoidal boundaryOps
    partitionFunction)

@[reassoc]
theorem iso_natural [∀ X Y : E, Norm (X ⟶ Y)] {targetStructure : WStar.Presentation E}
    (n : 𝒵₂.Nondegenerate targetStructure cylinders) {A B} (p : boundaryOps.Iso A B) :
    L.iso p ≫ (r.app B).hom = (r.app A).hom ≫ H.map (T.iso p) := by
  apply targetStructure.ext_of_approx (n A)
  intro t
  rw [← Category.assoc, ← L.post, r.natural, T.post, Functor.map_comp, r.natural_assoc]

def unit : 𝟙_ E ≅ H.obj (𝟙_ C) :=
  L.unitIso ≪≫ r.app spatial.empty ≪≫ H.mapIso T.unitIso.symm

def product (A B : Obj) : H.obj (𝒵₁.obj A) ⊗ H.obj (𝒵₁.obj B) ⟶ H.obj (𝒵₁.obj A ⊗ 𝒵₁.obj B) :=
  ((r.app A).inv ⊗ₘ (r.app B).inv) ≫ (L.tensorator A B).hom ≫ (r.app (disjointUnion.obj A B)).hom ≫
    H.map (T.tensorator A B).inv

private theorem unitary_inv {K : Type*} [Category* K] [DaggerCategory K] {X Y : K}
    (i : X ≅ Y) (h : IsUnitary i.hom) : IsUnitary i.inv := by
  rw [← i.dagger_hom_eq_inv_of_isUnitary h]
  exact h.dagger

theorem unit_unitary [H.PreservesDagger] : IsUnitary (r.unit T L).hom :=
  L.unitary_ε.comp ((r.unitary _).comp (H.map_isUnitary (unitary_inv _ T.unitary_ε)))

theorem product_unitary [H.PreservesDagger] (A B : Obj) : IsUnitary (r.product T L A B) :=
  (WStar.isUnitary_tensorHom L.tensor_dagger (unitary_inv _ (r.unitary A))
    (unitary_inv _ (r.unitary B))).comp ((L.unitary A B).comp
      ((r.unitary _).comp (H.map_isUnitary (unitary_inv _ (T.unitary A B)))))

@[reassoc]
theorem unit_eq :
    (r.unit T L).hom ≫ H.map T.unitIso.hom = L.unitIso.hom ≫ (r.app spatial.empty).hom := by
  simp only [unit, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ← H.map_comp, Iso.inv_hom_id, H.map_id, Category.comp_id]

@[reassoc]
theorem product_eq (A B : Obj) :
    ((r.app A).hom ⊗ₘ (r.app B).hom) ≫ r.product T L A B ≫ H.map (T.tensorator A B).hom =
      (L.tensorator A B).hom ≫ (r.app (disjointUnion.obj A B)).hom := by
  simp only [product, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp, ← H.map_comp, Iso.inv_hom_id, H.map_id, Category.comp_id]

theorem product_natural {A B X Y} (f : bordisms.Hom A B) (g : bordisms.Hom X Y) :
    (H.map (𝒵₁.map f) ⊗ₘ H.map (𝒵₁.map g)) ≫ r.product T L B Y =
      r.product T L A X ≫ H.map (𝒵₁.map f ⊗ₘ 𝒵₁.map g) := by
  apply (cancel_epi ((r.app A).hom ⊗ₘ (r.app X).hom)).mp
  apply (cancel_mono (H.map (T.tensorator B Y).hom)).mp
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← r.natural, ← r.natural, ← tensorHom_comp_tensorHom_assoc,
    r.product_eq, ← H.map_comp, T.natural, H.map_comp, r.product_eq_assoc, ← r.natural,
    ← Category.assoc, L.natural, Category.assoc]

end Restriction
end Wormholes.TracePairingData.BordismDaggerFunctor
