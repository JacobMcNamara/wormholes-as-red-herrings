module

public import Wormholes.SectorDecompositionColumn
public import Wormholes.DecompositionOfResolution

/-!
# Multiplicity as the dimension of a morphism space

A finite decomposition into simple summands identifies arrows from a simple representative with the
coordinates on occurrences of its label. The dagger gives the analogous
row coordinates for arrows into the representative. Applied to a
resolution, both dimensions are its label multiplicity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {X : ProjectorImage bordisms partitionFunction traceFolds}

namespace SectorDecomposition

variable (T : sectors.SectorDecomposition X) (cylinders : bordisms.CylinderSemigroup)

/-- The scalar coefficients of an arrow out of a simple representative. -/
def columnCoordinates (i : sectors.Index) :
    (sectors.rep i ⟶ X) →ₗ[ℂ] ({p : T.Index // T.sectorIndex p = i} → ℂ) where
  toFun f p := sectors.scalar cylinders (f ≫ T.retr p.val)
  map_add' f g := by
    funext p
    change sectors.scalar cylinders ((f + g) ≫ T.retr p.val) =
      sectors.scalar cylinders (f ≫ T.retr p.val) + sectors.scalar cylinders (g ≫ T.retr p.val)
    rw [Preadditive.add_comp, sectors.scalar_add]
  map_smul' c f := by
    funext p
    change sectors.scalar cylinders ((c • f) ≫ T.retr p.val) = c * sectors.scalar cylinders (f ≫ T.retr p.val)
    rw [Linear.smul_comp, sectors.scalar_smul]

/-- Column coefficients are a linear coordinate system for this morphism space. -/
def sectorEquiv (i : sectors.Index) :
    (sectors.rep i ⟶ X) ≃ₗ[ℂ] ({p : T.Index // T.sectorIndex p = i} → ℂ) :=
  LinearEquiv.ofBijective (T.columnCoordinates cylinders i) ⟨by
    intro f g h
    apply T.hom_ext_scalar cylinders
    intro p hp
    exact congrFun h ⟨p, hp.symm⟩, by
    intro v
    refine ⟨T.column i (fun p hp => v ⟨p, hp.symm⟩), ?_⟩
    funext p
    exact T.column_scalar cylinders i _ p.val p.property.symm⟩

/-- The scalar coefficients of an arrow into a simple representative. -/
def rowCoordinates (i : sectors.Index) :
    (X ⟶ sectors.rep i) →ₗ[ℂ] ({p : T.Index // T.sectorIndex p = i} → ℂ) where
  toFun f p := sectors.scalar cylinders (T.incl p.val ≫ f)
  map_add' f g := by
    funext p
    change sectors.scalar cylinders (T.incl p.val ≫ (f + g)) =
      sectors.scalar cylinders (T.incl p.val ≫ f) + sectors.scalar cylinders (T.incl p.val ≫ g)
    rw [Preadditive.comp_add, sectors.scalar_add]
  map_smul' c f := by
    funext p
    change sectors.scalar cylinders (T.incl p.val ≫ (c • f)) = c * sectors.scalar cylinders (T.incl p.val ≫ f)
    rw [Linear.comp_smul, sectors.scalar_smul]

theorem rowCoordinates_dagger (i : sectors.Index) (f : sectors.rep i ⟶ X) :
    T.rowCoordinates cylinders i (imageDagger partitionFunction traceFolds f) =
      star (T.columnCoordinates cylinders i f) := by
  funext p
  change sectors.scalar cylinders (T.incl p.val ≫ imageDagger partitionFunction traceFolds f) =
    star (sectors.scalar cylinders (f ≫ T.retr p.val))
  rw [← sectors.scalar_dagger, imageDagger_comp, T.retr_eq_dagger, imageDagger_invol]

theorem columnCoordinates_dagger (i : sectors.Index) (f : X ⟶ sectors.rep i) :
    T.columnCoordinates cylinders i (imageDagger partitionFunction traceFolds f) =
      star (T.rowCoordinates cylinders i f) := by
  funext p
  change sectors.scalar cylinders (imageDagger partitionFunction traceFolds f ≫ T.retr p.val) =
    star (sectors.scalar cylinders (T.incl p.val ≫ f))
  rw [← sectors.scalar_dagger, imageDagger_comp, T.retr_eq_dagger]

/-- Row coefficients are a linear coordinate system for the reverse morphism space. -/
def rowEquiv (i : sectors.Index) :
    (X ⟶ sectors.rep i) ≃ₗ[ℂ] ({p : T.Index // T.sectorIndex p = i} → ℂ) :=
  LinearEquiv.ofBijective (T.rowCoordinates cylinders i) ⟨by
    intro f g h
    have hd : imageDagger partitionFunction traceFolds f = imageDagger partitionFunction traceFolds g := by
      apply (T.sectorEquiv cylinders i).injective
      change T.columnCoordinates cylinders i (imageDagger partitionFunction traceFolds f) =
        T.columnCoordinates cylinders i (imageDagger partitionFunction traceFolds g)
      rw [T.columnCoordinates_dagger, T.columnCoordinates_dagger, h]
    simpa only [imageDagger_invol] using congrArg (imageDagger partitionFunction traceFolds) hd, by
    intro v
    let z := (T.sectorEquiv cylinders i).symm (star v)
    refine ⟨imageDagger partitionFunction traceFolds z, ?_⟩
    rw [T.rowCoordinates_dagger]
    have hz : T.columnCoordinates cylinders i z = star v :=
      (T.sectorEquiv cylinders i).apply_symm_apply (star v)
    rw [hz, star_star]⟩

include cylinders in
theorem finrank_hom (i : sectors.Index) :
    Module.finrank ℂ (sectors.rep i ⟶ X) = Fintype.card {p : T.Index // T.sectorIndex p = i} :=
  (T.sectorEquiv cylinders i).finrank_eq.trans (Module.finrank_pi ℂ)

include cylinders in
theorem finrank_hom_rev (i : sectors.Index) :
    Module.finrank ℂ (X ⟶ sectors.rep i) = Fintype.card {p : T.Index // T.sectorIndex p = i} :=
  (T.rowEquiv cylinders i).finrank_eq.trans (Module.finrank_pi ℂ)

end SectorDecomposition

namespace Resolution

variable (resolution : sectors.Resolution X) (cylinders : bordisms.CylinderSemigroup)

include cylinders in
/-- Multiplicity counts the dimension of arrows from a representative. -/
theorem finrank_hom (i : sectors.Index) :
    Module.finrank ℂ (sectors.rep i ⟶ X) = resolution.multiplicity i := by
  rw [resolution.decomposition.finrank_hom cylinders i]
  exact Fintype.card_subtype _

include cylinders in
/-- Multiplicity also counts the dimension of arrows into a representative. -/
theorem finrank_hom_rev (i : sectors.Index) :
    Module.finrank ℂ (X ⟶ sectors.rep i) = resolution.multiplicity i := by
  rw [resolution.decomposition.finrank_hom_rev cylinders i]
  exact Fintype.card_subtype _

end Resolution
end Wormholes.TracePairingData.SectorRepresentatives
