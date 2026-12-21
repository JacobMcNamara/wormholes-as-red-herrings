module

public import Wormholes.TensorPolynomials
public import Wormholes.ColumnBounds
public import Wormholes.EntryGram
public import Wormholes.CoordinateRing

/-!
# Real points of the tensorator equations

The real zeros of the ideal are precisely the entries of solutions.
The column Gram identities give the required coordinate bounds directly
in the quotient, without assuming a zero exists.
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

open ComplexCoordinates

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

theorem residue_bound (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :
    IsSumSq (1 - residueVar (symmetricLaws.relations sectors unitorLaws twistLaws) entryIndex₁ * residueVar
      (symmetricLaws.relations sectors unitorLaws twistLaws) entryIndex₁) := by
  rcases entryIndex₁ with ⟨⟨b,r,c⟩,w⟩
  have hm : (symmetricLaws.gramResidual sectors b c c).1 ∈ symmetricLaws.relations sectors unitorLaws
    twistLaws :=
    Ideal.subset_span (Or.inl ⟨_, Or.inl ⟨b,c,c,rfl⟩, rfl⟩)
  simp only [gramResidual] at hm
  exact column_bound (symmetricLaws.relations sectors unitorLaws twistLaws)
    (fun j : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2 =>
      (⟨b,j,c⟩ : symmetricLaws.TensoratorEntryIndex sectors)) hm r w

theorem coherentTensorators_iff_real_point :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∃ point : symmetricLaws.TensoratorEntryIndex sectors × Bool → ℝ, ∀ p ∈ symmetricLaws.relations
        sectors unitorLaws twistLaws, MvPolynomial.eval point p = 0 := by
  constructor
  · rintro ⟨T,hT⟩
    let point := flatten (fun entryIndex₃ : symmetricLaws.TensoratorEntryIndex sectors =>
      entryIndex₃.eval T)
    refine ⟨point, (eval_components (symmetricLaws.residuals sectors unitorLaws twistLaws)
      point).mpr ?_⟩
    rintro p (⟨b,c,d,rfl⟩ | ⟨q,rfl⟩)
    · exact (symmetricLaws.gram_read sectors point b c d).mpr (symmetricLaws.gram_eval sectors T b c d)
    · exact (symmetricLaws.coherence_read sectors point T (fun _ => rfl) q.val).mpr (hT q)
  · rintro ⟨point,hv⟩
    have hr := (eval_components (symmetricLaws.residuals sectors unitorLaws twistLaws) point).mp hv
    have hg : symmetricLaws.Gram sectors (coord point) :=
      fun b c d => (symmetricLaws.gram_read sectors point b c d).mp (hr _ (Or.inl ⟨b,c,d,rfl⟩))
    obtain ⟨T,he⟩ := symmetricLaws.exists_parameters_of_gram sectors (coord point) hg
    exact ⟨T, fun q => (symmetricLaws.coherence_read sectors point T he q.val).mp (hr _ (Or.inr ⟨q,rfl⟩))⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
