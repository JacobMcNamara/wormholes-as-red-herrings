module
public import Wormholes.SectorDecomposition

/-!
# Composition and equality of morphisms between finite direct sums

The sum of the projections followed by their inclusions is the identity. Inserting this resolution gives scalar
expansion formulas and detects equality by all inclusions or all retractions.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {X Y A B :
    ProjectorImage bordisms partitionFunction traceFolds}
  (T : sectors.SectorDecomposition X)

/-- Insert the decomposition of the identity between two morphisms. -/
theorem expand_hom (f : A ⟶ X) (g : X ⟶ B) :
    f ≫ g = ∑ p, (f ≫ T.retr p) ≫ (T.incl p ≫ g) := by
  calc
    _ = f ≫ (∑ p, T.retr p ≫ T.incl p) ≫ g := by
      rw [T.total_id]
      simp only [Category.id_comp]
    _ = _ := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]

/-- Scalar expansion through a direct sum, allowing independent endpoint labels. -/
theorem expand (cylinders : bordisms.CylinderSemigroup) {i j : sectors.Index}
    (f : sectors.rep i ⟶ X) (g : X ⟶ sectors.rep j) :
    sectors.scalar cylinders (f ≫ g) =
      ∑ p, sectors.scalar cylinders (f ≫ T.retr p) * sectors.scalar cylinders (T.incl p ≫ g) := by
  rw [T.expand_hom f g, sectors.scalar_sum]
  exact Finset.sum_congr rfl fun p _ => sectors.scalar_comp cylinders _ _

/-- Scalar expansion of an arrow using the decompositions of the source and target. -/
theorem expand_comp (V : sectors.SectorDecomposition Y) (cylinders : bordisms.CylinderSemigroup) (x : X ⟶ Y)
    {i j : sectors.Index} (f : sectors.rep i ⟶ X) (g : Y ⟶ sectors.rep j) :
    sectors.scalar cylinders (f ≫ x ≫ g) =
      ∑ p, ∑ q, sectors.scalar cylinders (f ≫ T.retr p) *
        sectors.scalar cylinders (T.incl p ≫ x ≫ V.retr q) * sectors.scalar cylinders (V.incl q ≫ g) := by
  rw [T.expand cylinders f (x ≫ g)]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Category.assoc, V.expand cylinders (T.incl p ≫ x) g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Category.assoc, mul_assoc]

/-- Equality of morphisms from a direct sum is detected on its inclusions. -/
theorem comp_ext (_R : bordisms.CylinderSemigroup) {f g : X ⟶ Y}
    (he : ∀ p, T.incl p ≫ f = T.incl p ≫ g) : f = g := by
  calc
    f = ∑ p, T.retr p ≫ (T.incl p ≫ f) := by
      simpa only [Category.id_comp] using T.expand_hom (𝟙 X) f
    _ = ∑ p, T.retr p ≫ (T.incl p ≫ g) := by simp_rw [he]
    _ = g := by simpa only [Category.id_comp] using (T.expand_hom (𝟙 X) g).symm

/-- Equality of morphisms to a direct sum is detected on its retractions. -/
theorem precomp_ext (_R : bordisms.CylinderSemigroup) {f g : Y ⟶ X}
    (he : ∀ p, f ≫ T.retr p = g ≫ T.retr p) : f = g := by
  calc
    f = ∑ p, (f ≫ T.retr p) ≫ T.incl p := by
      simpa only [Category.comp_id] using T.expand_hom f (𝟙 X)
    _ = ∑ p, (g ≫ T.retr p) ≫ T.incl p := by simp_rw [he]
    _ = g := by simpa only [Category.comp_id] using (T.expand_hom g (𝟙 X)).symm

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
