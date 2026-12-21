module

public import Wormholes.LabelCup
public import Wormholes.FrobeniusReciprocity

/-!
# Conjugate μ-sectors

By duality and simplicity, Hom(∅, μ ⊔ ν) is nonzero precisely when
μ is isomorphic to the conjugate of ν. Applying this to coevaluation
shows that conjugation on isomorphism classes is involutive.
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
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (i j : sectors.Index)

def homFromUnitEquiv :
    (identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.pairObj sectors i j) ≃ₗ[ℂ]
      (sectors.rep (symmetricLaws.dualSectorIndex sectors j) ⟶ sectors.rep i) :=
  (symmetricLaws.dualizeRightOutputEquiv (emptyRep partitionFunction traceFolds spatial)
    (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors j)).trans
    (ProjectorImage.homRebase
      (symmetricLaws.dualSectorIso sectors j ≪≫ symmetricLaws.unitLIso (symmetricLaws.dualHSProjector
        (repHSProjector cylinders sectors j)) unitorLaws) (Iso.refl _))

include unitorLaws

theorem unitSummand_iff :
    (∃ f : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.pairObj sectors i j,
      f ≠ 0) ↔ symmetricLaws.dualSectorIndex sectors j = i := by
  let e := symmetricLaws.homFromUnitEquiv sectors unitorLaws i j
  constructor
  · rintro ⟨f,hf⟩
    by_contra hn
    apply hf
    exact e.injective ((sectors.separate _ _ hn (e f)).trans (map_zero e).symm)
  · rintro rfl
    let e' := symmetricLaws.homFromUnitEquiv sectors unitorLaws (symmetricLaws.dualSectorIndex sectors j) j
    refine ⟨e'.symm (𝟙 _), ?_⟩
    intro h
    apply sectors.rep_id_ne_zero (symmetricLaws.dualSectorIndex sectors j)
    exact e'.symm.injective (h.trans (map_zero e'.symm).symm)

theorem dualSectorIndex_involutive : Function.Involutive (symmetricLaws.dualSectorIndex sectors) := by
  intro k
  exact (symmetricLaws.unitSummand_iff sectors unitorLaws k (symmetricLaws.dualSectorIndex sectors k)).mp
    ⟨symmetricLaws.sectorCoev sectors k, symmetricLaws.sectorCoev_nonzero sectors k⟩

theorem unitSummand_unique (f : identityProjector partitionFunction traceFolds spatial.empty ⟶
    symmetricLaws.pairObj sectors i (symmetricLaws.dualSectorIndex sectors i)) :
    ∃! c : ℂ, f = c • symmetricLaws.sectorCoev sectors i := by
  let e := symmetricLaws.homFromUnitEquiv sectors unitorLaws i (symmetricLaws.dualSectorIndex sectors i)
  have h := symmetricLaws.dualSectorIndex_involutive sectors unitorLaws i
  have aux (j : sectors.Index) (hji : j = i) (p q : sectors.rep j ⟶ sectors.rep i) (hq : q ≠ 0) :
      ∃! c : ℂ, p = c • q := by
    subst j
    have hq' : sectors.scalar cylinders q ≠ 0 := by
      intro hz
      apply hq
      exact (sectors.scalar_same cylinders q).trans (by rw [hz, zero_smul])
    refine ⟨sectors.scalar cylinders p / sectors.scalar cylinders q, ?_, ?_⟩
    · calc
        p = sectors.scalar cylinders p • 𝟙 (sectors.rep i) := sectors.scalar_same cylinders p
        _ = _ := by
          conv_rhs => rhs; rw [sectors.scalar_same cylinders q]
          rw [smul_smul, div_mul_cancel₀ _ hq']
    · intro y hy
      rw [hy, sectors.scalar_smul, mul_div_cancel_right₀ _ hq']
  have hn : e (symmetricLaws.sectorCoev sectors i) ≠ 0 := fun he =>
    symmetricLaws.sectorCoev_nonzero sectors i (e.injective (he.trans (map_zero e).symm))
  obtain ⟨c,hc,hu⟩ := aux _ h (e f) (e (symmetricLaws.sectorCoev sectors i)) hn
  refine ⟨c, e.injective (hc.trans (map_smul e _ _).symm), ?_⟩
  intro d hd
  apply hu d
  rw [hd, map_smul]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
