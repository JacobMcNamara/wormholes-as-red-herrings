module

public import Wormholes.BUSectorEquiv
public import Wormholes.MultiplierProduct

/-!
# Composition through a simple object μ (§7.4.1)

Represent μ as the image of a minimal projector. Given f : μ ⟶ B
and g : μ ⟶ A, `bridge` is the Hilbert–Schmidt vector for f ∘ g†.
On ℋ_A^μ this morphism acts by x ↦ f ⟨g,x⟩. In the regular
representation (7.15) with X fixed, the μ-summand in (7.58) is

    ℋ_A^μ ⊗ ℋ_{X̄}^{μ̄}.

The action on this summand is |f⟩⟨g| ⊗ 1. See `pairHalfERBridges_left`
in BUOverlapAction for the action on the first factor.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i j : sectors.Index} {A B C : Obj}

/-- The space ⟨⟨μ|A⟩⟩ in the category of images of projectors, before adjoining direct sums. -/
abbrev ProjectorHomFromSector (i : sectors.Index) (A : Obj) := sectors.rep i ⟶
    identityProjector partitionFunction traceFolds A

/-- Compose the two half-ER bridges, taking the adjoint of g. -/
def bridge (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    bordisms.HSHom partitionFunction A B :=
  let v := repHSProjector cylinders sectors i
  compose partitionFunction traceFolds A (sectors.rep i).obj B (v.outKet f) (bordisms.dagger partitionFunction
    (v.outKet g))

theorem bridge_dagger (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    bordisms.dagger partitionFunction (bridge sectors cylinders f g) = bridge sectors cylinders g f := by
  unfold bridge
  dsimp only
  erw [dagger_compose, bordisms.dagger_invol]

/-- Left multiplication by this vector is composition with f ∘ g†. -/
theorem bridge_regular (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    regularL partitionFunction traceFolds (bridge sectors cylinders f g) =
      (imageDagger partitionFunction traceFolds g ≫ f).val := by
  let v := repHSProjector cylinders sectors i
  have he : bordisms.dagger partitionFunction (v.outKet g) = v.inKet (imageDagger partitionFunction traceFolds
    g) := by
    rw [ProjectorImage.HSProjector.inKet, imageDagger_invol]
  change regularL partitionFunction traceFolds (compose partitionFunction traceFolds _ _ _ (v.outKet f)
    (bordisms.dagger partitionFunction (v.outKet g))) = _
  rw [regularL_compose, he, v.inKet_regular, v.outKet_regular]
  rfl

theorem bridge_coeff (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A)
    (z : bordisms.HSHom partitionFunction A B) :
    inner ℂ (bridge sectors cylinders f g) z =
      inner ℂ ((repHSProjector cylinders sectors i).outKet f)
        (compose partitionFunction traceFolds (sectors.rep i).obj A B z ((repHSProjector cylinders sectors
          i).outKet g)) := by
  let v := repHSProjector cylinders sectors i
  change inner ℂ (((compose partitionFunction traceFolds A (sectors.rep i).obj B).flip (bordisms.dagger
    partitionFunction (v.outKet g)))
    (v.outKet f)) z = _
  erw [← ContinuousLinearMap.adjoint_inner_right, flip_compose_adjoint, bordisms.dagger_invol]
  rfl

/-- The matrix coefficient of a bridge is computed by one categorical
composition through the other simple object. -/
theorem bridge_pair (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A)
    (u : ProjectorHomFromSector sectors j B) (v : ProjectorHomFromSector sectors j A) :
    inner ℂ (bridge sectors cylinders f g) (bridge sectors cylinders u v) =
      inner ℂ ((repHSProjector cylinders sectors i).outKet f)
        ((repHSProjector cylinders sectors i).outKet ((g ≫ imageDagger partitionFunction traceFolds v) ≫
          u)) := by
  rw [bridge_coeff]
  let w := repHSProjector cylinders sectors i
  change inner ℂ (w.outKet f) (regularL partitionFunction traceFolds (bridge sectors cylinders u v)
    (sectors.rep i).obj (w.outKet g)) = _
  rw [bridge_regular]
  rfl

theorem bridge_orthogonal (h : i ≠ j) (f : ProjectorHomFromSector sectors i B)
    (g : ProjectorHomFromSector sectors i A)
    (u : ProjectorHomFromSector sectors j B) (v : ProjectorHomFromSector sectors j A) :
    inner ℂ (bridge sectors cylinders f g) (bridge sectors cylinders u v) = 0 := by
  rw [bridge_pair, sectors.separate i j h (g ≫ imageDagger partitionFunction traceFolds v), Limits.zero_comp,
    ProjectorImage.HSProjector.outKet_zero,
    inner_zero_right]

theorem bridge_gram (f u : ProjectorHomFromSector sectors i B) (g v : ProjectorHomFromSector sectors i A) :
    inner ℂ (bridge sectors cylinders f g) (bridge sectors cylinders u v) =
      sectors.scalar cylinders (u ≫ imageDagger partitionFunction traceFolds f) *
        sectors.scalar cylinders (g ≫ imageDagger partitionFunction traceFolds v) *
        (‖(repHSProjector cylinders sectors i).ket‖ : ℂ) ^ 2 := by
  rw [bridge_pair]
  conv_lhs => rw [sectors.scalar_same cylinders (g ≫ imageDagger partitionFunction traceFolds v)]
  rw [
    Linear.smul_comp, Category.id_comp, ProjectorImage.HSProjector.outKet_smul,
    inner_smul_right]
  have h := sectors.sectorKet_gram cylinders f u
  change inner ℂ ((repHSProjector cylinders sectors i).outKet f) ((repHSProjector cylinders sectors i).outKet
    u) = _ at h
  rw [h]
  ring

end Wormholes.TracePairingData.CBU
