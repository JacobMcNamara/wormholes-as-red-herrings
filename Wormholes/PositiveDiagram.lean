module

public import Wormholes.MixedPowerDiagrams
public import Wormholes.PowerHeadSwap
public import Wormholes.WordHeadSwap
public import Wormholes.DoublePositive

/-!
# Positive diagrams with a trailing dual identity

Padding a positive diagram and moving its leading identity block across
the boundary embeds it in the oriented system. The two block signs
cancel, so the positive diagram itself is unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory Matrix
open scoped Kronecker Classical

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

open MorphismDiagrams

/-- Every positive endomorphism diagram remains a diagram after adjoining
the identity of an arbitrary dual power on the right. -/
theorem mixedPowerDiagrams_positive (a n : ℕ)
    (p : MatrixMorphismPair (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i n)
      (PowerBasisIndex (sectors.d cylinders i) n) (PowerBasisIndex (sectors.d cylinders i) n))
    (hmem : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom n n) :
    (p.1 ⊗ₖ (1 : Matrix (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders
      i) a) ℂ),
      symmetricLaws.tensorMap p.2 (𝟙 (symmetricLaws.dualObj (symmetricLaws.powerHSProjector sectors i a)))) ∈
      (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).hom (a,n) (a,n) := by
  let laws := powerBlockLaws symmetricLaws sectors twistLaws i hi hc hp
  let sign := powerSign (symmetricLaws.sign twistLaws sectors i) a a
  have ha := laws.diagonal a
  have hcross : symmetricLaws.partialTransposeBetween (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i a) (symmetricLaws.powerHSProjector sectors i a)
      (symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i a)) p.2) =
        sign • symmetricLaws.tensorMap p.2 (𝟙 (symmetricLaws.dualObj (symmetricLaws.powerHSProjector sectors
          i a))) := by
    rw [symmetricLaws.partialTransposeBetween_same, symmetricLaws.partialTranspose_pad _ _ _ ha.trace
      ha.dualityTensor ha.square ha.real]
  have hm : matrixPartialTransposeBetween (PowerBasisIndex (sectors.d cylinders i) n)
    (PowerBasisIndex (sectors.d cylinders i) n)
      (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders i) a)
      ((1 : Matrix (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders i) a)
        ℂ) ⊗ₖ p.1) =
        p.1 ⊗ₖ (1 : Matrix (PowerBasisIndex (sectors.d cylinders i) a)
          (PowerBasisIndex (sectors.d cylinders i) a) ℂ) := by
    ext ⟨j,b⟩ ⟨k,c⟩
    simp [Matrix.one_apply, eq_comm, mul_comm]
  have hy :
      (sign • (p.1 ⊗ₖ
        (1 : Matrix (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders i) a) ℂ)),
        sign • symmetricLaws.tensorMap p.2 (𝟙 (symmetricLaws.dualObj (symmetricLaws.powerHSProjector sectors
          i a)))) ∈
        (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).hom (a,n) (a,n) := by
    change _ ∈ ((symmetricLaws.powerBlockFront sectors unitorLaws twistLaws i
      (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi).mixedDiagrams laws).hom (a,n) (a,n)
    rw [BlockFront.mixedDiagrams_mem]
    refine ⟨_, symmetricLaws.powerRows_pad sectors unitorLaws twistLaws i a n n p hmem, ?_⟩
    exact Prod.ext (congrArg (sign • ·) hm) hcross
  have hscaled := ((symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).hom (a,n)
    (a,n)).smul_mem
    sign hy
  have hs : sign * sign = 1 := laws.mul_self a a
  simpa only [Prod.smul_mk, smul_smul, hs, one_smul] using hscaled

/-- The positive head swap, with its intrinsic parity sign, is a diagram
at every trailing dual degree. -/
theorem mixedPowerDiagrams_headSwap (a n : ℕ) :
    (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) (n+2) (Equiv.swap 0 1) ⊗ₖ
        (1 : Matrix (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders i) a) ℂ),
      symmetricLaws.positiveSwap sectors i a n) ∈
      (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).hom (a,n+2) (a,n+2) := by
  have hmem :
      (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) (n+2) (Equiv.swap 0 1),
        (symmetricLaws.powerAction sectors i (n+2) (Equiv.swap 0 1)).hom) ∈
        (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (n+2) (n+2) := by
    rw [powerFamilyDiagrams, MorphismDiagrams.family_diag]
    exact Submodule.subset_span ⟨Equiv.swap 0 1, rfl⟩
  have h := symmetricLaws.mixedPowerDiagrams_positive sectors unitorLaws twistLaws i tri hi hc hp hh a (n+2)
    (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) (n+2) (Equiv.swap 0 1),
      (symmetricLaws.powerAction sectors i (n+2) (Equiv.swap 0 1)).hom) hmem
  simpa only [symmetricLaws.powerAction_headSwap, positiveSwap] using h

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
