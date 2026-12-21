module

public import Wormholes.BUBridge
public import Wormholes.BURegularVectors

/-!
# Normalization of the half-ER bridges in (7.58)

Write μ = im(P_μ) with P_μ minimal. The squared Hilbert–Schmidt
norm of |P_μ⟩ is d_μ (`ProjectorImage.dimension_eq`). The
inner product of two composites through μ has this extra factor.
Divide each composite by ‖|P_μ⟩‖ to obtain the tensor product
inner product. To prove density, test the left action of a vector
orthogonal to all such composites on each μ-sector.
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

/-- The vector |f ∘ g†⟩ / √d_μ, normalized as in the unitary (7.58). -/
def normalizedBridge (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    bordisms.HSHom partitionFunction A B :=
  (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • bridge sectors cylinders f g

theorem normalizedBridge_dagger (f : ProjectorHomFromSector sectors i B)
    (g : ProjectorHomFromSector sectors i A) :
    bordisms.dagger partitionFunction (normalizedBridge sectors cylinders f g) =
      normalizedBridge sectors cylinders g f := by
  rw [normalizedBridge, map_smulₛₗ, bridge_dagger, map_inv₀, Complex.conj_ofReal]
  rfl

theorem normalizedBridge_orthogonal (h : i ≠ j) (f : ProjectorHomFromSector sectors i B)
    (g : ProjectorHomFromSector sectors i A)
    (u : ProjectorHomFromSector sectors j B) (v : ProjectorHomFromSector sectors j A) :
    inner ℂ (normalizedBridge sectors cylinders f g) (normalizedBridge sectors cylinders u v) = 0 := by
  rw [normalizedBridge, normalizedBridge, inner_smul_left, inner_smul_right,
    bridge_orthogonal sectors cylinders h, mul_zero, mul_zero]

theorem normalizedBridge_gram (f u : ProjectorHomFromSector sectors i B)
    (g v : ProjectorHomFromSector sectors i A) :
    inner ℂ (normalizedBridge sectors cylinders f g) (normalizedBridge sectors cylinders u v) =
      sectors.scalar cylinders (u ≫ imageDagger partitionFunction traceFolds f) *
        sectors.scalar cylinders (g ≫ imageDagger partitionFunction traceFolds v) := by
  rw [normalizedBridge, normalizedBridge, inner_smul_left, inner_smul_right, bridge_gram,
    map_inv₀, Complex.conj_ofReal]
  have hn := Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i)
  field_simp

/-- Under left multiplication, the state |f ∘ g†⟩ / √d_μ corresponds
to the morphism (f ∘ g†) / √d_μ. -/
theorem normalizedBridge_regularArrow (f : ProjectorHomFromSector sectors i B)
    (g : ProjectorHomFromSector sectors i A) :
    regularArrow partitionFunction traceFolds (normalizedBridge sectors cylinders f g) =
      (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • (imageDagger partitionFunction traceFolds g ≫ f) := by
  rw [normalizedBridge, regularArrow_smul]
  exact congrArg (_ • ·) (Subtype.ext (bridge_regular sectors cylinders f g))

theorem normalizedBridge_detect {z : bordisms.HSHom partitionFunction A B}
    (h : ∀ i (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A),
      inner ℂ (normalizedBridge sectors cylinders f g) z = 0) :
    z = 0 := by
  apply regularArrow_ext sectors cylinders
  intro i g
  let w := repHSProjector cylinders sectors i
  let f := g ≫ regularArrow partitionFunction traceFolds z
  have hc := h i f g
  rw [normalizedBridge, inner_smul_left, map_inv₀, Complex.conj_ofReal, bridge_coeff] at hc
  have hn := Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i)
  have hz : inner ℂ (w.outKet f) (w.outKet f) = 0 :=
    (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hn)
  rw [regularArrow_zero, Limits.comp_zero]
  apply w.outKet_injective
  rw [ProjectorImage.HSProjector.outKet_zero]
  exact inner_self_eq_zero.mp hz

/-- The normalized composites through simple objects span a dense subspace of 𝒞_BU^HS(A → B). -/
theorem normalizedBridge_dense (M : Submodule ℂ (bordisms.HSHom partitionFunction A B))
    (h : ∀ i (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A),
      normalizedBridge sectors cylinders f g ∈ M) :
    M.topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  exact normalizedBridge_detect sectors cylinders fun i f g =>
    Submodule.inner_right_of_mem_orthogonal (h i f g) hz

end Wormholes.TracePairingData.CBU
