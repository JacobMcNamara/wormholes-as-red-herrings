module

public import Wormholes.TwinPrefix
public import Wormholes.PartialTransposeComparison
public import Wormholes.CrossEvaluation
public import Wormholes.JoinExact

/-!
# Joining a diagram family with the full system on its dual extensions

The two additional mixed composition laws follow by computing the
products on the positive side, before partial transposition.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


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


variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B) (e : ℂ)

set_option maxHeartbeats 2000000

namespace TwinPrefix

variable {A e} (D : TwinPrefix A e)
  (h : CrossingLaws symmetricLaws v e)

variable (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

def link (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ)) :
    diagrams.Link (D.double.partialTransposeDiagrams h) where
  maps := (A.leading.link hv).maps
  left := (A.leading.link hv).left
  reduce := (A.leading.link hv).reduce
  right := by
    intro k i j a b ha hb
    obtain ⟨g,hg,rfl⟩ := ha
    obtain ⟨p,hp,rfl⟩ := hb
    exact ⟨_,D.mixed_close g p hg hp,(partialTranspose_dualizeFirstOutput_pair symmetricLaws v B e x h g p).symm⟩

theorem through_base (i j k) (a) (ha : a ∈ (D.link h hv).maps k i)
    (b) (hb : b ∈ (D.link h hv).maps k j) :
    (a.1ᴴ * b.1, b.2 ≫ imageDagger partitionFunction traceFolds a.2) ∈ (D.double.partialTransposeDiagrams
      h).hom i j := by
  obtain ⟨g,hg,rfl⟩ := ha
  obtain ⟨f,hf,rfl⟩ := hb
  exact ⟨_,D.mixed_crossed h f g hf hg,partialTranspose_crossed_pair symmetricLaws v B e x h f g⟩

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem join_partialTranspose (i j : ι) :
    ((D.link h hv).join cylinders hi T T').hom (.inr i) (.inr j) =
      (D.double.partialTransposeDiagrams h).hom i j :=
  (D.link h hv).join_top_eq cylinders hi T T' i j (D.through_base h hv i j)

end TwinPrefix
end MorphismDiagrams
end Wormholes.TracePairingData
