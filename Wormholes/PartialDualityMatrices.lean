module

public import Wormholes.DualLink
public import Wormholes.MorphismEvaluation

/-!
# Partial duality in the comparison with matrices

For f : Xⱼ ⟶ V ⊗ Xᵢ move V to the input to get
Xⱼ ⊗ V^∨ ⟶ Xᵢ. The inner product is unchanged. The second
lemma applies this to the equations that specify the matrix
corresponding to f.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

open Matrix


universe u


open scoped Kronecker

namespace MorphismDiagrams

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (diagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector)
    (B : Type u) [Fintype B]

namespace Leading

variable {diagrams symmetricLaws v B} (A : diagrams.Leading symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

theorem dualizeFirstOutput_inner (i j) (f g : X j ⟶ symmetricLaws.prod V (X i)) :
    inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.dualizeFirstOutput (x i) v (x j) f))
      ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
        (symmetricLaws.dualizeFirstOutput (x i) v (x j) g)) =
    inner ℂ ((x j).outKet f) ((x j).outKet g) :=
  (symmetricLaws.dualizeRightOutputEquiv_inner (x j) (x i) v (f ≫ (symmetricLaws.swapIso v (x i)).hom)
    (g ≫ (symmetricLaws.swapIso v (x i)).hom)).trans
    ((x j).outKet_inner_post (symmetricLaws.swapIso v (x i)) (symmetricLaws.swapIso_unitary v (x i)) f g)

theorem dualizeFirstOutput_evaluates (i j) (f : X j ⟶ symmetricLaws.prod V (X i)) (m : Matrix (B × E i) (E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (x j) (A.hom i j) f m) :
    MatrixMorphismPair.Evaluates (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v))
      ((A.link hv).maps i j) (symmetricLaws.dualizeFirstOutput (x i) v (x j) f) (matrixDualizeFirstOutput (E j)
        (E i) B m) := by
  constructor
  · obtain ⟨g,hg⟩ := he.1
    exact ⟨_,A.link_dualizeFirstOutput hv (m,g) hg⟩
  · rintro _ ⟨p,hp,rfl⟩
    change ((matrixDualizeFirstOutput (E j) (E i) B p.1)ᴴ * matrixDualizeFirstOutput (E j) (E i) B m).trace =
      inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
        (symmetricLaws.dualizeFirstOutput (x i) v (x j) p.2))
        ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
          (symmetricLaws.dualizeFirstOutput (x i) v (x j) f))
    rw [matrixDualizeFirstOutput_pairing, dualizeFirstOutput_inner]
    exact he.2 p hp

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
