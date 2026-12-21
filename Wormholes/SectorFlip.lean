module

public import Wormholes.SignedFlip
public import Wormholes.SwapMatrixTrace
public import Wormholes.PairSymmetry

/-!
# The symmetry diagram for φ_{μν} in (9.11)

The domain of the tensorator has basis indexed by pairs (a,b).
The codomain has basis indexed by a copy of ρ in the fusion and
an index in ℂ^{d_ρ}. Interchanging the inputs on the domain
introduces the Koszul sign. On the codomain it acts by the symmetry
μ ⊔ ν ≅ ν ⊔ μ on the fusion spaces.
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

/-- ℂ^{d_μ} ⊗ ℂ^{d_ν}, with the tensor product basis. -/
abbrev TensoratorDomain (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i j : sectors.Index) :=
  EuclideanSpace ℂ (sectors.InputIndex cylinders i j)

/-- ⨁_ρ 𝒱_{μν}^ρ ⊗ ℂ^{d_ρ}, in chosen orthonormal bases of the fusion spaces in (8.12). -/
abbrev TensoratorCodomain (i j : sectors.Index) :=
  EuclideanSpace ℂ (sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing i j)

/-- A single unitary φ_{μν} as in (9.11). -/
abbrev Tensorator (i j : sectors.Index) := TensoratorDomain cylinders sectors i j ≃ₗᵢ[ℂ]
    symmetricLaws.TensoratorCodomain sectors i j

def chooseTensorator (i j : sectors.Index) : symmetricLaws.Tensorator sectors i j :=
  sectors.pairwiseUnitary cylinders _ _ (symmetricLaws.integralSectorDimensions sectors) i j

def family (V : ∀ i j, symmetricLaws.Tensorator sectors i j) : symmetricLaws.TensoratorMatrices sectors :=
  fun b => ⟨_, V b.1 b.2, rfl⟩

theorem eval_family (V : ∀ i j, symmetricLaws.Tensorator sectors i j) (i j : sectors.Index)
    (p : symmetricLaws.FusionBasisIndex sectors i j) (z : FiberIndex cylinders sectors
      (symmetricLaws.outputSector sectors i j p))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
    (symmetricLaws.entryIndex sectors i j p z a b).eval (symmetricLaws.family sectors V) =
      V i j (EuclideanSpace.single (a,b) 1) ⟨p,z⟩ := by
  unfold SectorRepresentatives.TensoratorEntryIndex.eval
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

variable (twistLaws : boundaryOps.TwistLaws)

def inputFlip (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index) : TensoratorDomain cylinders sectors
    i j ≃ₗᵢ[ℂ] TensoratorDomain cylinders sectors j i :=
  signedFlip (FiberIndex cylinders sectors i) (FiberIndex cylinders sectors j)
    (symmetricLaws.exchangeSign sectors twistLaws i j) (symmetricLaws.exchangeSign_sq sectors twistLaws i j)

theorem inputFlip_inverse (i j : sectors.Index) (x : TensoratorDomain cylinders sectors i j) :
    symmetricLaws.inputFlip sectors twistLaws j i (symmetricLaws.inputFlip sectors twistLaws i j x) = x := by
  have he : symmetricLaws.inputFlip sectors twistLaws j i =
      signedFlip (FiberIndex cylinders sectors j) (FiberIndex cylinders sectors i)
        (symmetricLaws.exchangeSign sectors twistLaws i j)
        (symmetricLaws.exchangeSign_sq sectors twistLaws i j) := by
    unfold inputFlip
    congr 1
    exact symmetricLaws.exchangeSign_comm sectors twistLaws j i
  rw [he]
  exact signedFlip_inverse _ _ _ _ x

theorem inputFlip_single (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j) :
    symmetricLaws.inputFlip sectors twistLaws i j (EuclideanSpace.single (a,b) 1) =
      symmetricLaws.exchangeSign sectors twistLaws i j • EuclideanSpace.single (b,a) 1 :=
  signedFlip_single _ _ _ _ a b

theorem inputFlip_trace (i : sectors.Index) :
    LinearMap.trace ℂ _ (symmetricLaws.inputFlip sectors twistLaws i i).toLinearEquiv.toLinearMap =
      symmetricLaws.exchangeSign sectors twistLaws i i * (sectors.d cylinders i : ℂ) := by
  refine (signedFlip_trace (FiberIndex cylinders sectors i) (symmetricLaws.exchangeSign sectors twistLaws i i)
    (symmetricLaws.exchangeSign_sq sectors twistLaws i i)).trans ?_
  exact congrArg (fun n : ℕ => symmetricLaws.exchangeSign sectors twistLaws i i * (n : ℂ)) (Fintype.card_fin _)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
