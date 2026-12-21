module

public import Wormholes.BUQFTTransfer
public import WStar.TensoratorCoherence

/-!
# Coherence of the transferred tensorator on the bordism objects

Each coherence equation is proved by conjugation with the product
comparisons. This reduces the diagrams to the equations of the two
theories and naturality for the corresponding boundary isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor.Restriction

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  {𝒵₁ : BordismDaggerFunctor bordisms C} {𝒵₂ : BordismDaggerFunctor bordisms E} {H : C ⥤ E}
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory E] [SymmetricCategory E]
  (r : Restriction 𝒵₁ 𝒵₂ H) (T : 𝒵₁.UnitarySymmetricMonoidal boundaryOps partitionFunction)
    (L : 𝒵₂.UnitarySymmetricMonoidal boundaryOps partitionFunction)
  (m : WStar.Tensorator H)
  [∀ X Y : E, Norm (X ⟶ Y)] {targetStructure : WStar.Presentation E}
  (n : 𝒵₂.Nondegenerate targetStructure cylinders)
  (h : ∀ A B, ((r.app A).hom ⊗ₘ (r.app B).hom) ≫ (m.app (𝒵₁.obj A) (𝒵₁.obj B)).hom ≫
    H.map (T.tensorator A B).hom = (L.tensorator A B).hom ≫ (r.app (disjointUnion.obj A B)).hom)

include n h

theorem unitLeft (A : Obj) : m.UnitLeft (r.unit T L) (𝒵₁.obj A) := by
  unfold WStar.Tensorator.UnitLeft
  apply (cancel_epi (r.app A).hom).mp
  apply (cancel_mono (H.map (T.unitIso.hom ▷ 𝒵₁.obj A ≫ (T.tensorator spatial.empty A).hom))).mp
  simp only [Category.assoc]
  rw [← H.map_comp, T.left, H.map_comp, ← m.natural_left_assoc, ← comp_whiskerRight_assoc,
    r.unit_eq, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
    ← whiskerRight_comp_tensorHom_assoc, h, ← r.iso_natural T L n, ← L.left]
  simp only [Category.assoc]

theorem unitRight (A : Obj) : m.UnitRight (r.unit T L) (𝒵₁.obj A) := by
  unfold WStar.Tensorator.UnitRight
  apply (cancel_epi (r.app A).hom).mp
  apply (cancel_mono (H.map (𝒵₁.obj A ◁ T.unitIso.hom ≫ (T.tensorator A spatial.empty).hom))).mp
  simp only [Category.assoc]
  rw [← H.map_comp, T.right, H.map_comp, ← m.natural_right_assoc, ← whiskerLeft_comp_assoc,
    r.unit_eq, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    ← whiskerLeft_comp_tensorHom_assoc, h, ← r.iso_natural T L n, ← L.right]
  simp only [Category.assoc]

theorem swap (A B : Obj) : m.Swap (𝒵₁.obj A) (𝒵₁.obj B) := by
  unfold WStar.Tensorator.Swap
  apply (cancel_epi ((r.app A).hom ⊗ₘ (r.app B).hom)).mp
  apply (cancel_mono (H.map (T.tensorator B A).hom)).mp
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_assoc, h, ← H.map_comp, T.swap, H.map_comp,
    reassoc_of% h, ← r.iso_natural T L n, ← Category.assoc, L.swap, Category.assoc]

set_option maxHeartbeats 600000 in
theorem assoc (A B X : Obj) : m.Assoc (𝒵₁.obj A) (𝒵₁.obj B) (𝒵₁.obj X) := by
  unfold WStar.Tensorator.Assoc
  apply (cancel_epi (((r.app A).hom ⊗ₘ (r.app B).hom) ⊗ₘ (r.app X).hom)).mp
  apply (cancel_mono (H.map (𝒵₁.obj A ◁ (T.tensorator B X).hom ≫
    (T.tensorator A (disjointUnion.obj B X)).hom))).mp
  simp only [Category.assoc]
  rw [← H.map_comp, ← T.assoc, H.map_comp, H.map_comp, ← m.natural_left_assoc,
    tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerRight_assoc, Category.assoc,
    h, ← whiskerRight_comp_tensorHom_assoc, reassoc_of% h, ← r.iso_natural T L n,
    associator_naturality_assoc, H.map_comp, ← m.natural_right_assoc,
    tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_whiskerLeft_assoc, Category.assoc,
    h, ← whiskerLeft_comp_tensorHom_assoc, h, ← reassoc_of% L.assoc]

end Wormholes.TracePairingData.BordismDaggerFunctor.Restriction
