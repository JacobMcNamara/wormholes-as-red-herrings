module

public import Wormholes.PowerGrid
public import Wormholes.PowerRowsPad
public import Wormholes.PowerRowsTrace

/-!
# Adding and closing a leading block on triples of positive powers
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

theorem powerGrid_pad (c : ℕ) {a b : ℕ × ℕ} (p)
    (hp : p ∈ (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom a b) :
    ((1 : Matrix (PowerBasisIndex (sectors.d cylinders i) c) (PowerBasisIndex (sectors.d cylinders i) c) ℂ)
      ⊗ₖ p.1,
      symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i c)) p.2) ∈
        (symmetricLaws.powerGrid sectors unitorLaws twistLaws i).hom (c,a) (c,b) := by
  obtain ⟨a,m⟩ := a
  obtain ⟨b,l⟩ := b
  rw [symmetricLaws.powerGrid_mem_iff]
  have h := symmetricLaws.powerRows_pad sectors unitorLaws twistLaws i c (m+a) (l+b) _
    ((symmetricLaws.powerRows_mem_iff sectors unitorLaws twistLaws i a b m l p).mp hp)
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
  exact h

theorem powerGrid_close (c : ℕ) {a b : ℕ × ℕ} (p)
    (hp : p ∈ (symmetricLaws.powerGrid sectors unitorLaws twistLaws i).hom (c,a) (c,b)) :
    (matrixPartialTraceLeft (pairedPowerIx (sectors.d cylinders i) b) (pairedPowerIx (sectors.d cylinders i) a)
      (PowerBasisIndex (sectors.d cylinders i) c) p.1, symmetricLaws.leftTrace
        (symmetricLaws.pairedPowerHSProjector sectors i b)
        (symmetricLaws.pairedPowerHSProjector sectors i a) (symmetricLaws.powerHSProjector sectors i c) p.2) ∈
          (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom a b := by
  obtain ⟨a,m⟩ := a
  obtain ⟨b,l⟩ := b
  rw [symmetricLaws.powerRows_mem_iff]
  have h := symmetricLaws.powerRows_close sectors unitorLaws twistLaws i c (m+a) (l+b) _
    ((symmetricLaws.powerGrid_mem_iff sectors unitorLaws twistLaws i c a c b m l p).mp hp)
  have he := symmetricLaws.leftTrace_natural (symmetricLaws.pairedPowerHSProjector sectors i (b,l))
    (symmetricLaws.pairedPowerHSProjector sectors i (a,m)) (symmetricLaws.powerHSProjector sectors i c)
    (symmetricLaws.powerHSProjector sectors i (l+b)) (symmetricLaws.powerHSProjector sectors i (m+a))
    (symmetricLaws.powerAppend sectors unitorLaws i b l).inv p.2 (symmetricLaws.powerAppend sectors unitorLaws
      i a m).hom
  rw [he] at h
  exact h


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
