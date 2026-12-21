module

public import Wormholes.PadTop
public import Wormholes.TrailClosure

/-!
# Compatibility of the enlarged transfer with a dual spectator

On all supported arrows the transfer commutes with appending the
identity of the dual factor and with taking its partial trace.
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

namespace Prefix

variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem transfer_trace (i j)
    (g : symmetricLaws.prod (X j) (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v)) :
    matrixTrail (E j) (E i) B (A.topEval hv sectors T T' i j g) =
      diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T i j (symmetricLaws.rightTrace
        (x j) (x i) (symmetricLaws.dualHSProjector v) g) := by
  refine MatrixMorphismPair.Evaluates.unique ?_ (diagrams.evaluates cylinders
    (symmetricLaws.integralSectorDimensions sectors) T i j _)
  refine ⟨?_,A.top_pairing hv sectors T T' i j g⟩
  let p := (A.leading.diagrams hv sectors T T').project (.inr i) (.inr j)
    ((T' j).decomposition.operator cylinders (T' i).decomposition g)
  obtain ⟨h,_,hh⟩ := A.top_closable hv sectors T T' i j p.val p.property
  exact ⟨_,hh⟩

theorem transfer_pad (i j) (f : X j ⟶ X i) :
    A.topEval hv sectors T T' i j (symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj v))) =
      diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T i j f ⊗ₖ (1 :
        Matrix B B ℂ) := by
  have he := diagrams.evaluates cylinders (symmetricLaws.integralSectorDimensions sectors) T i j f
  apply (A.leading.diagrams hv sectors T T').transfer_unique_pairing
  · obtain ⟨g,hg⟩ := he.1
    exact ⟨_,A.pad_member hv sectors T T' i j (_,g) hg⟩
  · intro p hp
    obtain ⟨g,hg,hc⟩ := A.top_closable hv sectors T T' i j p hp
    have h := he.2 _ hc
    change ((matrixTrail (E j) (E i) B p.1)ᴴ * diagrams.eval cylinders (symmetricLaws.integralSectorDimensions
      sectors) T i j f).trace =
      inner ℂ ((x j).outKet (symmetricLaws.rightTrace (x j) (x i) (symmetricLaws.dualHSProjector v) g))
        ((x j).outKet f) at h
    rw [hg, (T' j).operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)) (symmetricLaws.prodHSProjector
        (x i) (symmetricLaws.dualHSProjector v))]
    apply (starRingEnd ℂ).injective
    have hs := congrArg (starRingEnd ℂ) h
    rw [inner_conj_symm, symmetricLaws.rightTrace_pairing, starRingEnd_apply,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at hs
    rw [inner_conj_symm, starRingEnd_apply,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, matrixTrail_pairing]
    exact hs

end Prefix
end MorphismDiagrams
end Wormholes.TracePairingData
