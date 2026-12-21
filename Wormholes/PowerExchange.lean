module

public import Wormholes.DoublePositive
public import Wormholes.InsertionSymmetry
public import Wormholes.GradedExchangeVectors
public import Wormholes.PositiveDiagram

/-!
# Graded exchange of arbitrary repeated insertions in the one-sector system
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams
variable {J : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector)
local notation "k₀" => repHSProjector cylinders sectors i
local notation "kj" => symmetricLaws.prodHSProjector k₀ j
local notation "d₀" => sectors.d cylinders i
local notation "ε" => symmetricLaws.sign twistLaws sectors i
local notation "mixedPower" => symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh


attribute [local irreducible] MorphismDiagrams.eval mixedPowerDiagrams positiveSwap

theorem powerInsertion_exchanges (c d : Fin d₀) :
    TensorInsertion.Exchanges (symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi hc hp hh
      (Pi.single c 1)) k₀
      (symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi hc hp hh (Pi.single d 1)) k₀ ε := by
  rintro T J j ⟨⟨a,n⟩,f,p⟩ ⟨b,g,q⟩
  change star (twoFactorVector ε d₀ a n c d p) ⬝ᵥ
      (MorphismDiagrams.eval mixedPower cylinders (symmetricLaws.integralSectorDimensions sectors) T (a,n+2) b
        (imageDagger partitionFunction traceFolds g ≫ imageDagger partitionFunction traceFolds
          (symmetricLaws.headSwap k₀ k₀ j).hom ≫
          symmetricLaws.doublePositive sectors i j a n f)).mulVec q =
    ε * (star (twoFactorVector ε d₀ a n d c p) ⬝ᵥ
      (MorphismDiagrams.eval mixedPower cylinders (symmetricLaws.integralSectorDimensions sectors) T (a,n+2) b
        (imageDagger partitionFunction traceFolds g ≫ symmetricLaws.doublePositive sectors i j a n f)).mulVec q)
  have hu : (frontMatrix ε d₀ a n, symmetricLaws.positiveSwap sectors i a n) ∈
      MorphismDiagrams.hom mixedPower (a,n+2) (a,n+2) :=
    symmetricLaws.mixedPowerDiagrams_headSwap sectors unitorLaws twistLaws i tri hi hc hp hh a n
  rw [symmetricLaws.doublePositive_exchange sectors unitorLaws i tri hi hp hh j, ← Category.assoc,
    MorphismDiagrams.eval_post mixedPower cylinders (symmetricLaws.integralSectorDimensions sectors) T _
      hu, ← Matrix.mulVec_mulVec]
  exact frontMatrix_pair ε (symmetricLaws.sign_sq twistLaws sectors i) d₀ a n c d p _

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
