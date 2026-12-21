module

public import Wormholes.InsertionWithRightFactor
public import Wormholes.InsertionPhase
public import Wormholes.PowerInsertion

/-!
# Individual probe coordinates and their exchange on independent factors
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

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}


  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  {I : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
  (A' : TensorInsertion symmetricLaws sectors I diagrams₁) (i : I.HSProjector)

namespace TensorInsertion

/-- Each coordinate of a new probe uses just one old coordinate. -/
def SingleCoord : Prop :=
  ∀ a (u : B (A.withFactor a)), ∃ (j : B a) (z : ℂ), ∀ p, A.insertVector a p u = z * p j

theorem singleCoord_phase (s : κ → ℂ) (hs : diagrams₁.Preserves s) (ha : ∀ a, s (A.withFactor a) = s a)
    (h : A.SingleCoord) : (A.phase s hs ha).SingleCoord := h

variable (diagrams₂ : MorphismDiagrams X E x) (hs : ∀ a, symmetricLaws.DualityTensorIdentity (x a) k)

theorem singleCoord_prefix (h : A.SingleCoord) : (A.withPrefix k diagrams₂ hs).SingleCoord := by
  rintro ⟨a,b⟩ ⟨u,v⟩
  obtain ⟨l,c,hc⟩ := h b v
  exact ⟨(u,l),c,fun p => hc (fun t => p (u,t))⟩

theorem singleCoord_suffix (h : A.SingleCoord) : (A.withSuffix k diagrams₂ hs).SingleCoord := by
  rintro ⟨b,a⟩ ⟨v,u⟩
  obtain ⟨l,c,hc⟩ := h b v
  exact ⟨(l,u),c,fun p => hc (fun t => p (t,u))⟩

theorem independent_vectors (D : TensorInsertion symmetricLaws sectors I diagrams₂)
    (h : A.SingleCoord) (hd : D.SingleCoord) (a : ι) (b : κ) (p : E a × B b → ℂ) :
    suffixVectorMap (D.insertVector a) (prefixVectorMap (A.insertVector b) p) =
      prefixVectorMap (A.insertVector b) (suffixVectorMap (D.insertVector a) p) := by
  funext ⟨u,v⟩
  obtain ⟨l,c,hc⟩ := h b v
  obtain ⟨j,d,hd'⟩ := hd a u
  simp only [suffixVectorMap_apply, prefixVectorMap_apply, hc, hd', mul_left_comm d c]

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
