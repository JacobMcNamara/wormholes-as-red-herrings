module

public import Wormholes.PowerBlockFront
public import Wormholes.BlockEvaluation
public import Wormholes.PowerRowsDegree
public import Wormholes.HeadHexagon

/-!
# Mixed tensor powers of a simple object μ

The index (a,m) denotes μ^⊗m ⊗ (μ^⊗a)^∨, with both degrees
arbitrary. A matrix index is a pair of multi-indices of lengths
m and a with entries in a basis of ℂ^{d_μ}. The matrix identities
below are used in constructing the fiber functor of §9.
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

/-- The object μ^⊗m ⊗ (μ^⊗a)^∨ for p = (a,m). -/
abbrev mixedPower (p : ℕ × ℕ) :=
  symmetricLaws.prod (symmetricLaws.powerObj sectors i p.2) (symmetricLaws.dualObj
    (symmetricLaws.powerHSProjector sectors i p.1))

abbrev mixedPowerHSProjector (p : ℕ × ℕ) : (symmetricLaws.mixedPower sectors i p).HSProjector :=
  symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i p.2) (symmetricLaws.dualHSProjector
    (symmetricLaws.powerHSProjector sectors i p.1))

def mixedPowerResolution (p : ℕ × ℕ) : sectors.Resolution (symmetricLaws.mixedPower sectors i p) :=
  Classical.choice (sectors.exists_resolution _ _ (symmetricLaws.mixedPowerHSProjector sectors i p).eq)

/-- Indices for a tensor product of m basis vectors and a dual basis vectors. -/
abbrev MixedPowerBasisIndex (d : ℕ) (p : ℕ × ℕ) := PowerBasisIndex d p.2 × PowerBasisIndex d p.1

def mixedPowerDiagrams (tri : boundaryOps.Triangles)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
      (symmetricLaws.powerHSProjector sectors i b))
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    MorphismDiagrams (symmetricLaws.mixedPower sectors i) (MixedPowerBasisIndex (sectors.d cylinders i))
      (symmetricLaws.mixedPowerHSProjector sectors i) :=
  (symmetricLaws.powerBlockFront sectors unitorLaws twistLaws i (symmetricLaws.headCoherence_of_hexagon
    unitorLaws tri hp hh) hi).mixedDiagrams
    (powerBlockLaws symmetricLaws sectors twistLaws i hi hc hp)

theorem mixedPowerDiagrams_off (a b m l : ℕ) (hne : m + a ≠ l + b) :
    (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).hom (b,m) (a,l) = ⊥ :=
  symmetricLaws.powerRows_mixed_off sectors unitorLaws twistLaws i _ a b m l hne

variable (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))

theorem mixedPowerDiagrams_eval_off (a b m l : ℕ) (hne : m + a ≠ l + b)
    (f : symmetricLaws.mixedPower sectors i (a,l) ⟶ symmetricLaws.mixedPower sectors i (b,m)) :
    (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T
      (b,m) (a,l) f = 0 := by
  obtain ⟨g,hg⟩ := ((symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).evaluates
    cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (b,m) (a,l) f).1
  rw [symmetricLaws.mixedPowerDiagrams_off sectors unitorLaws twistLaws i tri hi hc hp hh a b m l hne,
    Submodule.mem_bot] at hg
  exact congrArg Prod.fst hg


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
