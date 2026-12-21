module

public import Wormholes.BUHalfERBridges

/-!
# Hilbert–Schmidt morphisms from A to a simple object μ

Present μ as the image of a minimal projector P. The equation Pz = z
picks out the Hilbert–Schmidt morphisms to μ. Taking the dagger
exchanges this subspace with the one defined by zP = z for morphisms
from μ. Using the normalized identification for ℋ_A^μ, we obtain a
unitary from ⟨⟨A|μ⟩⟩ onto the subspace Pz = z.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open CategoryTheory BoundaryOps.SymmetricLaws

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index) (A : Obj)

/-- The closed subspace Pz = z in the Hilbert–Schmidt norm. -/
abbrev HSToSector : Submodule ℂ (bordisms.HSHom partitionFunction A (sectors.rep i).obj) :=
  projSpace (regularL partitionFunction traceFolds (repHSProjector cylinders sectors i).ket A)

theorem mem_HSToSector (z : bordisms.HSHom partitionFunction A (sectors.rep i).obj) :
    z ∈ HSToSector sectors cylinders i A ↔
      compose partitionFunction traceFolds A (sectors.rep i).obj (sectors.rep i).obj (repHSProjector cylinders
        sectors i).ket z = z :=
  mem_projSpace _ z

/-- The dagger gives an antiunitary from `HSFromSector` to `HSToSector`. -/
def hsSectorDagger : sectors.HSFromSector cylinders i A ≃ₗᵢ⋆[ℂ] HSToSector sectors cylinders i A where
  toFun x := ⟨bordisms.dagger partitionFunction x.val, by
    apply (mem_HSToSector sectors cylinders i A _).mpr
    have hx : compose partitionFunction traceFolds _ _ _ x.val (repHSProjector cylinders sectors i).ket =
      x.val := projSpace_fixed _ x
    have h := congrArg (bordisms.dagger partitionFunction) hx
    rw [dagger_compose, (repHSProjector cylinders sectors i).self cylinders] at h
    exact h⟩
  invFun y := ⟨bordisms.dagger partitionFunction y.val, by
    apply (mem_projSpace _ _).mpr
    have h := congrArg (bordisms.dagger partitionFunction) ((mem_HSToSector sectors cylinders i A _).mp
      y.property)
    rw [dagger_compose, (repHSProjector cylinders sectors i).self cylinders] at h
    exact h⟩
  left_inv x := Subtype.ext (bordisms.dagger_invol partitionFunction x.val)
  right_inv y := Subtype.ext (bordisms.dagger_invol partitionFunction y.val)
  map_add' x y := Subtype.ext (map_add (bordisms.dagger partitionFunction) x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ (bordisms.dagger partitionFunction) c x.val)
  norm_map' x := (bordisms.dagger partitionFunction).norm_map x.val

theorem hsSectorDagger_val (x : sectors.HSFromSector cylinders i A) :
    (hsSectorDagger sectors cylinders i A x).val = bordisms.dagger partitionFunction x.val := rfl

/-- The multiplicity space retains the original normed hom space. -/
def forgetMultiplicity {μ : CBU.{w} bordisms partitionFunction traceFolds} (h : IsSector μ)
    (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (multiplicity h X).space ≃ₗᵢ[ℂ] (μ ⟶ X) :=
  LinearIsometryEquiv.refl ℂ (μ ⟶ X)

/-- Identify ⟨⟨A|μ⟩⟩ unitarily with the Hilbert–Schmidt morphisms satisfying Pz = z. -/
def toHSToSector : HomToSector.{w} sectors cylinders i A ≃ₗᵢ[ℂ] HSToSector sectors cylinders i A :=
  let e := (forgetMultiplicity (μ := ofProjector.{w} (sectors.rep i))
    (sector_simple.{w} sectors cylinders i) (ofProjector.{w} (identityProjector partitionFunction traceFolds
      A))).trans
      (sectorEquiv.{w} sectors cylinders i A)
  let d : HomFromSector.{w} sectors cylinders i A ≃ₗᵢ⋆[ℂ] HomToSector.{w} sectors cylinders i A :=
    multiplicityDagger (sector_simple.{w} sectors cylinders i) (prepared partitionFunction traceFolds A)
  let k : HomToSector.{w} sectors cylinders i A ≃ₗᵢ⋆[ℂ] sectors.HSFromSector cylinders i A := d.symm.trans e
  k.trans (hsSectorDagger sectors cylinders i A)

theorem toHSToSector_val (x : HomToSector.{w} sectors cylinders i A) :
    (toHSToSector sectors cylinders i A x).val = bordisms.dagger partitionFunction (sectorEquiv sectors
      cylinders i A (dagger x)).val := rfl

theorem toHSToSector_compressToSectorDagger (x : HomToSector.{w} sectors cylinders i A) :
    (toHSToSector sectors cylinders i A x).val =
      (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • bordisms.dagger partitionFunction
        ((repHSProjector cylinders sectors i).outKet (compressToSectorDagger sectors cylinders x)) := by
  change bordisms.dagger partitionFunction ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ •
    (repHSProjector cylinders sectors i).outKet (compressToSectorDagger sectors cylinders x)) = _
  rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal]

end Wormholes.TracePairingData.CBU
