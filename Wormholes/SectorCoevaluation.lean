module

public import Wormholes.KetMorphism
public import Wormholes.TransposeMinimal
public import Wormholes.TensoratorComponents

/-!
# The ket of 1_X as coevaluation (8.9)

For the image X of a Hilbert–Schmidt projector this ket is a morphism
∅ → X ⊔ X̄. Its squared norm is the projector's squared Hilbert–Schmidt
norm. For a simple object μ this number is d_μ.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem dual_sector (h : X.IsMinimal) : (symmetricLaws.dualObj x).IsMinimal := by
  apply symmetricLaws.ketBoundaryIsos.transpose_minimal partitionFunction traceFolds symmetricLaws.glue x.ket
  rwa [x.eq]

theorem dual_dimension (h : X.IsMinimal) :
    (symmetricLaws.dualObj x).dimension cylinders (symmetricLaws.dual_sector x h) = X.dimension cylinders h := by
  rw [(symmetricLaws.dualObj x).dimension_eq cylinders _ _ (symmetricLaws.dualHSProjector x).eq,
    X.dimension_eq cylinders _ _ x.eq, symmetricLaws.dual_norm]

theorem ketMorphism_pairing (f g : X ⟶ Y) :
    symmetricLaws.ketMorphism x y g ≫ imageDagger partitionFunction traceFolds (symmetricLaws.ketMorphism x
      y f) =
      (inner ℂ (x.outKet f) (x.outKet g)) • 𝟙 (identityProjector partitionFunction traceFolds
        spatial.empty) := by
  have h := spatial.preparation_dagger_comp partitionFunction traceFolds (symmetricLaws.ketMorphism x y f)
    (symmetricLaws.ketMorphism x y g) _ _
    ((emptyRep partitionFunction traceFolds spatial).outKet_regular _).symm ((emptyRep partitionFunction
      traceFolds spatial).outKet_regular _).symm
  rw [symmetricLaws.ketMorphism_ket, symmetricLaws.ketMorphism_ket] at h
  exact h.trans (congrArg (fun c : ℂ => c • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty))
    ((kets.ketHomUnitary partitionFunction X.obj Y.obj).inner_map_map _ _))

/-- The ket of 1_X gives coev_X : ∅ → X ⊔ X̄. Here 1_X is represented
by the Hilbert–Schmidt projector with image X. -/
def coev : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod X
    (symmetricLaws.dualObj x) :=
  symmetricLaws.ketMorphism x x (𝟙 X)

theorem coev_ket :
    (emptyRep partitionFunction traceFolds spatial).outKet (symmetricLaws.coev x) =
      kets.ketHomUnitary partitionFunction _ _ x.ket := by
  rw [coev, symmetricLaws.ketMorphism_ket, x.outKet_id cylinders]

theorem coev_pairing :
    symmetricLaws.coev x ≫ imageDagger partitionFunction traceFolds (symmetricLaws.coev x) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  rw [coev, symmetricLaws.ketMorphism_pairing, x.outKet_id cylinders, inner_self_eq_norm_sq_to_K]
  simp

theorem coev_dimension (h : X.IsMinimal) :
    symmetricLaws.coev x ≫ imageDagger partitionFunction traceFolds (symmetricLaws.coev x) =
      (X.dimension cylinders h : ℂ) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  rw [symmetricLaws.coev_pairing, X.dimension_eq cylinders _ _ x.eq]

theorem coev_size (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index) :
    symmetricLaws.coev (repHSProjector cylinders sectors i) ≫ imageDagger partitionFunction traceFolds
      (symmetricLaws.coev (repHSProjector cylinders sectors i)) =
      (sectors.d cylinders i : ℂ) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  rw [symmetricLaws.coev_dimension _ (sectors.minimal i), ← Complex.ofReal_natCast,
    sectors.d_eq_sectorDimension cylinders (symmetricLaws.integralSectorDimensions sectors)]
  rfl

theorem coev_ne_zero (h : X.IsMinimal) : symmetricLaws.coev x ≠ 0 := by
  intro hz
  have he := symmetricLaws.coev_ket x
  rw [hz, ProjectorImage.HSProjector.outKet_zero] at he
  have h0 : x.ket = 0 := (kets.ketHomUnitary partitionFunction _ _).injective (he.symm.trans (map_zero _).symm)
  have h1 := X.dimension_ge_one cylinders h
  rw [X.dimension_eq cylinders _ _ x.eq, h0, norm_zero] at h1
  norm_num at h1

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
