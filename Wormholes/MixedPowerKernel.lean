module

public import Wormholes.MixedPowerDiagrams
public import Wormholes.DiagramMoments

/-!
# A positive kernel on all pairs of degrees, with a normalized empty test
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
open scoped Classical ComplexOrder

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


open MatrixDiagrams

variable (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))

abbrev mixedPowerMatrices :=
  (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).matrix cylinders
    (symmetricLaws.integralSectorDimensions sectors) T

abbrev MixedPowerTest (K : Type*) :=
  MatrixTest (MixedPowerBasisIndex (sectors.d cylinders i)) (fun j => (T j).decomposition.Ix cylinders) K

theorem mixedPower_kernel_positive {J K : Type*} [Fintype J] [Fintype K]
    (p : J → symmetricLaws.MixedPowerTest sectors i T K) :
    (Matrix.of (fun r s => (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh
      T).kernel
      (p r) (p s))).PosSemidef :=
  (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel_positive p

theorem mixedPower_kernel_off {K : Type*} [Fintype K]
    (p q : symmetricLaws.MixedPowerTest sectors i T K)
    (hne : p.label.2 + q.label.1 ≠ q.label.2 + p.label.1) :
    (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).kernel p q = 0 := by
  let L := symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh
  let M := symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T
  let m := p.matrix * q.matrixᴴ
  have hd : L.hom p.label q.label = ⊥ :=
    symmetricLaws.mixedPowerDiagrams_off sectors unitorLaws twistLaws i tri hi hc hp hh _ _ _ _ hne
  have ht : M.transfer p.label q.label m = 0 := by
    obtain ⟨r,hr,he⟩ := (L.matrix_mem_iff cylinders (symmetricLaws.integralSectorDimensions sectors) T p.label
      q.label _).mp
      (M.project p.label q.label m).property
    rw [hd, Submodule.mem_bot] at hr
    subst r
    exact (congrArg Prod.fst he).symm
  change star p.vector ⬝ᵥ (M.transfer p.label q.label m).mulVec q.vector = 0
  rw [ht, Matrix.zero_mulVec, dotProduct_zero]

def mixedDegreeZero : symmetricLaws.MixedPowerTest sectors i T ((T (0,0)).decomposition.Ix cylinders) where
  label := (0,0)
  matrix := (1 : Matrix ((T (0,0)).decomposition.Ix cylinders) ((T (0,0)).decomposition.Ix cylinders) ℂ)
  vector := fun _ => 1

private theorem identity_eq {I : Type*} (a b : DecidableEq I) :
    @One.one (Matrix I I ℂ) (@Matrix.one I ℂ a _ _) =
      @One.one (Matrix I I ℂ) (@Matrix.one I ℂ b _ _) := by
  rw [Subsingleton.elim a b]

theorem mixedPower_degreeZero :
    (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).pairing ((T
      (0,0)).decomposition.Ix cylinders)
      (term (symmetricLaws.mixedDegreeZero sectors i T)) (term (symmetricLaws.mixedDegreeZero sectors i T)) =
        1 := by
  refine (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh
    T).pairing_identityIndex (0,0)
    (symmetricLaws.mixedDegreeZero sectors i T).matrix (symmetricLaws.mixedDegreeZero sectors i T).vector ?_ ?_
  · change (1 : Matrix ((T (0,0)).decomposition.Ix cylinders) ((T (0,0)).decomposition.Ix cylinders) ℂ) *
      (1 : Matrix ((T (0,0)).decomposition.Ix cylinders) ((T (0,0)).decomposition.Ix cylinders) ℂ)ᴴ = _
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    exact identity_eq _ _
  · change star (fun _ : PowerBasisIndex (sectors.d cylinders i) 0 × PowerBasisIndex (sectors.d cylinders
      i) 0 => (1 : ℂ))
      ⬝ᵥ (fun _ => 1) = 1
    simp [dotProduct, PowerBasisIndex]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
