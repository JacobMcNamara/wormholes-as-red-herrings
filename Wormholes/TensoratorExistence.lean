module

public import Wormholes.FiniteTensoratorCoherence
public import Wormholes.FusionAssocKernel
public import Wormholes.FusionSwapKernel
public import Wormholes.OrderedMoments

/-!
# Choosing the tensorators (9.11) for 𝒞_BU in Theorem 9.2

The dimension formula supplies a unitary for each pair (μ,ν).
It remains to make those choices satisfy the two unit diagrams,
graded symmetry and associativity simultaneously. This is the
existence argument referred to just after (9.11).

Lean writes the equations in bases of the fusion spaces (8.11).
Each polynomial involves finitely many pairs of sectors. For any
finite collection of equations we use insertions of tensor factors
to construct moments satisfying positivity and those equations.
`coherentTensorators_of_eventual` then gives a common solution.
The auxiliary bases and moments occur in this proof. The result
`coherentTensorators_nonempty` has no hypothesis supplying them.

This constructs φ^𝒵 on simple objects. The action on the extended
Hilbert spaces (9.10) is constructed separately.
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


open MorphismDiagrams

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include tri hi hs hp hh

/-- There are unitary φ^𝒵_{μν} as in (9.11) satisfying both unit laws,
graded symmetry and associativity, even for infinitely many sectors. -/
theorem coherentTensorators_nonempty : (symmetricLaws.coherentTensorators sectors unitorLaws
    twistLaws).Nonempty := by
  refine symmetricLaws.coherentTensorators_of_eventual sectors unitorLaws twistLaws tri hi hs hp hh
    (fun A ha => A.graded_commutes unitorLaws twistLaws tri hi hp hh ha) ?_
  rintro ⟨E,hE⟩
  cases hE with
  | left i r z a =>
    refine ⟨(symmetricLaws.unitLEquation sectors unitorLaws i r z a).sectorPairs, ?_⟩
    intro s hs A ha
    exact (A.tensoratorIdentities unitorLaws tri ha.orthonormal).left i r z a hs
  | right i r z a =>
    refine ⟨(symmetricLaws.unitREquation sectors unitorLaws i r z a).sectorPairs, ?_⟩
    intro s hs A ha
    exact (A.tensoratorIdentities unitorLaws tri ha.orthonormal).right i r z a hs
  | exchange i j r z a b =>
    refine ⟨{(i,j),(j,i)}, ?_⟩
    intro s hs A ha
    exact A.kernelCoherence_swap unitorLaws twistLaws tri hi hh ha i j r z a b (hs (by simp)) (hs (by simp))
  | assoc i j k r z a b c =>
    let d := Finset.univ.image (fun l : symmetricLaws.FusionBasisIndex sectors i j =>
      (symmetricLaws.outputSector sectors i j l,k))
    refine ⟨insert (i,j) (insert (j,k) (insert (i,symmetricLaws.outputSector sectors j k r.1) d)), ?_⟩
    intro s hs A ha p q
    exact A.kernelCoherence_assoc unitorLaws twistLaws tri hi hp hh ha i j k a b c p q r z
      (hs (by simp)) (hs (by simp))
      (fun l => hs (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))))
      (hs (by simp))

theorem finite_associativity : symmetricLaws.FiniteAssociativity sectors unitorLaws twistLaws :=
  (symmetricLaws.coherentTensorators_iff_finite_associativity sectors unitorLaws twistLaws).mp
    (symmetricLaws.coherentTensorators_nonempty sectors unitorLaws twistLaws tri hi hs hp hh)

theorem generators_squarePSD : SquarePSD (symmetricLaws.generators sectors unitorLaws twistLaws) :=
  (symmetricLaws.coherentTensorators_iff_squarePSD sectors unitorLaws twistLaws).mp
    (symmetricLaws.coherentTensorators_nonempty sectors unitorLaws twistLaws tri hi hs hp hh)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
