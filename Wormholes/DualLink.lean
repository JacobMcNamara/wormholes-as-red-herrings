module

public import Wormholes.Leading
public import Wormholes.MorphismAmplify
public import Wormholes.MorphismLinkMatrix
public import Wormholes.GramWeights

/-!
# Extending a family of diagrams with a dual input

Partial duality identifies the first output with a dual input.
Partial trace is precisely the composition law through a new object.
The construction applies to an arbitrary index family.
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

def link :
    diagrams.Link (diagrams.amplify symmetricLaws (symmetricLaws.dualHSProjector v) B
      ((symmetricLaws.dualHSProjector_inner v).trans hv)) where
  maps i j := (A.hom i j).map (dualizeFirstOutput X E x symmetricLaws v B i j)
  left := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := hb
    refine ⟨_,A.post a p ha hp,Prod.ext ?_ ?_⟩
    · exact (matrixDualizeFirstOutput_post p.1 a.1).symm
    · exact (symmetricLaws.dualizeFirstOutput_post (x j) (x i) v (x k) p.2 a.2).symm
  right := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := (diagrams.amplify_mem_iff symmetricLaws (symmetricLaws.dualHSProjector v) B
      ((symmetricLaws.dualHSProjector_inner v).trans hv) j k b).mp hb
    refine ⟨_,A.pre p q hp hq,Prod.ext ?_ ?_⟩
    · exact (matrixDualizeFirstOutput_pre p.1 q.1).symm
    · exact (symmetricLaws.dualizeFirstOutput_pre (x i) v (x j) (x k) q.2 p.2).symm
  reduce := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := hb
    change (matrixDualizeFirstOutput (E k) (E i) B p.1 * (matrixDualizeFirstOutput (E k) (E j) B q.1)ᴴ,
      imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput (x j) v (x k) q.2) ≫
        symmetricLaws.dualizeFirstOutput (x i) v (x k) p.2)
        ∈ diagrams.hom i j
    rw [matrixDualizeFirstOutput_partial, symmetricLaws.dualizeFirstOutput_partial]
    exact A.close p q hp hq

theorem link_mem_iff (i j) (a) :
    a ∈ (A.link hv).maps i j ↔ ∃ p ∈ A.hom i j, dualizeFirstOutput X E x symmetricLaws v B i j p = a := Iff.rfl

theorem link_dualizeFirstOutput {i j} (a) (ha : a ∈ A.hom i j) :
    (matrixDualizeFirstOutput (E j) (E i) B a.1, symmetricLaws.dualizeFirstOutput (x i) v (x j) a.2) ∈
      (A.link hv).maps i j :=
  ⟨a,ha,rfl⟩

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
