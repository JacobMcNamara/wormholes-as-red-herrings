module

public import Wormholes.PartialTransposeSymmetry

/-!
# Pairing a transported amplitude with an arbitrary test

Transporting only the first amplitude moves the inverse transport to
the other side of the pairing.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.ProjectorImage.HSProjector

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

theorem outKet_transport_move (x : X.HSProjector) (cylinders : bordisms.CylinderSemigroup)
    (x' : X'.HSProjector) (y : Y.HSProjector) (e : X ≅ X') (d : Y ≅ Y')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hd : d.inv = imageDagger partitionFunction traceFolds d.hom) (f : X ⟶ Y) (g : X' ⟶ Y') :
    inner ℂ (x'.outKet (e.inv ≫ f ≫ d.hom)) (x'.outKet g) =
    inner ℂ (x.outKet f) (x.outKet (e.hom ≫ g ≫ d.inv)) := by
  have h := x.outKet_inner_transport cylinders x' y e d he hd f (e.hom ≫ g ≫ d.inv)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

end Wormholes.TracePairingData.ProjectorImage.HSProjector
