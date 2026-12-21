module

public import Wormholes.BUBlockDecomposition

/-!
# Sector decomposition of the endomorphism algebra in Section 7

The bounded product description respects multiplication, the identity,
the star and the norm. No individual sector is assumed to occur.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData

section Abstract

variable {A ι : Type*} [CStarAlgebra A] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
  (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))

def starEquivOfBijection {B C : Type*}
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (e : B →⋆ₙₐ[ℂ] C) (he : Function.Bijective e) : B ≃⋆ₐ[ℂ] C :=
  StarAlgEquiv.ofBijective e he

def operatorBlockEquiv (hinj : ∀ a b : A, (∀ i, ρ i a = ρ i b) → a = b)
    (hsurj : ∀ T : lp (fun i => H i →L[ℂ] H i) ∞, ∃ a, ∀ i, ρ i a = T i) :=
  starEquivOfBijection (blockRepresentation ρ) (by
    constructor
    · intro a b h
      apply hinj
      exact fun i => congrArg (fun f : lp (fun j => H j →L[ℂ] H j) ∞ => f i) h
    · intro T
      obtain ⟨a,ha⟩ := hsurj T
      exact ⟨a,lp.ext (funext ha)⟩)

end Abstract

namespace CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

theorem sectorEnd_surjective (X : CBU.{w} bordisms partitionFunction traceFolds)
    (T : lp (fun i => sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i X) ∞) :
    ∃ f : End X, ∀ i, sectorEnd sectors cylinders X i f = T i := by
  obtain ⟨f,hf,_⟩ := exists_unique_of_blocks sectors cylinders (X := X) (Y := X) (fun i => T i)
    (norm_nonneg T) (lp.norm_apply_le_norm ENNReal.top_ne_zero T)
  exact ⟨End.of f,hf⟩

/-- The star-algebra isomorphism onto the bounded product of the
operator algebras of the sector multiplicities. -/
def endBlockEquiv (X : CBU.{w} bordisms partitionFunction traceFolds) :=
  operatorBlockEquiv (sectorEnd sectors cylinders X) (sectorEnd_ext sectors cylinders X)
    (sectorEnd_surjective sectors cylinders X)

@[simp] theorem endBlockEquiv_apply (f : End X) (i : sectors.Index) :
    endBlockEquiv sectors cylinders X f i = sectorMap sectors cylinders i f.asHom := rfl

theorem endBlockEquiv_one (X : CBU.{w} bordisms partitionFunction traceFolds) (i : sectors.Index) :
    endBlockEquiv sectors cylinders X 1 i = ContinuousLinearMap.id ℂ _ := sectorMap_id sectors cylinders i X

theorem endBlockEquiv_norm (f : End X) :
    ‖endBlockEquiv sectors cylinders X f‖ = ‖f‖ :=
  blockRepresentation_norm (sectorEnd sectors cylinders X) (sectorEnd_ext sectors cylinders X) f

end CBU
end Wormholes.TracePairingData
