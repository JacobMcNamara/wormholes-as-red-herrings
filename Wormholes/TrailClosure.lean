module

public import Wormholes.Prefix
public import Wormholes.LinkTop
public import Wormholes.MatrixTrailing
public import Wormholes.PartialTraceDual

/-!
# Removing an added dual factor from a diagram

The new diagrams may contain products of contractions through an old
object. Closing the last factor of such a product recovers a product
through a positive prefixed object. That product belongs to the base
because its inclusion into the positive family is full.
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

def closable (i j : ι) :=
  (diagrams.hom i j).comap ((matrixTrail (E j) (E i) B).prodMap
    (symmetricLaws.rightTrace (x j) (x i) (symmetricLaws.dualHSProjector v)))

theorem closable_amplified (i j) :
    (diagrams.amplify symmetricLaws (symmetricLaws.dualHSProjector v) B ((symmetricLaws.dualHSProjector_inner
      v).trans hv)).hom i j ≤
      closable (diagrams := diagrams) (symmetricLaws := symmetricLaws) (v := v) (B := B) i j := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := (diagrams.amplify_mem_iff symmetricLaws (symmetricLaws.dualHSProjector v) B
    ((symmetricLaws.dualHSProjector_inner v).trans hv) i j p).mp hp
  change (matrixTrail (E j) (E i) B (q.1 ⊗ₖ (1 : Matrix B B ℂ)),
    symmetricLaws.rightTrace (x j) (x i) (symmetricLaws.dualHSProjector v) (symmetricLaws.tensorMap q.2 (𝟙
      (symmetricLaws.dualObj v)))) ∈ diagrams.hom i j
  rw [matrixTrail_pad, symmetricLaws.rightTrace_pad, symmetricLaws.dualHSProjector_inner, hv]
  exact (diagrams.hom i j).smul_mem _ hq

theorem closable_cross (i j k) :
    ∀ a ∈ (A.leading.link hv).maps k i, ∀ b ∈ (A.leading.link hv).maps k j,
      (a.1ᴴ * b.1,b.2 ≫ imageDagger partitionFunction traceFolds a.2) ∈
        closable (diagrams := diagrams) (symmetricLaws := symmetricLaws) (v := v) (B := B) i j := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change (matrixTrail (E j) (E i) B
      ((matrixDualizeFirstOutput (E i) (E k) B p.1)ᴴ * matrixDualizeFirstOutput (E j) (E k) B q.1),
    symmetricLaws.rightTrace (x j) (x i) (symmetricLaws.dualHSProjector v)
      (symmetricLaws.dualizeFirstOutput (x k) v (x j) q.2 ≫ imageDagger partitionFunction traceFolds
        (symmetricLaws.dualizeFirstOutput (x k) v (x i) p.2))) ∈
    diagrams.hom i j
  rw [matrixTrail_leading, symmetricLaws.rightTrace_dualizeFirstOutput, ← A.base]
  exact A.system.comp (i := .inl i) (j := .inr k) (k := .inl j) _ q
    (A.system.dagger (i := .inr k) (j := .inl i) p hp) hq

theorem top_closable (i j) (p) (hp : p ∈ (A.leading.diagrams hv sectors T T').hom (.inr i) (.inr j)) :
    ∃ g : symmetricLaws.prod (X j) (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v),
      p.2 = (T' j).decomposition.operator cylinders (T' i).decomposition g ∧
        (matrixTrail (E j) (E i) B p.1,symmetricLaws.rightTrace (x j) (x i)
          (symmetricLaws.dualHSProjector v) g) ∈
          diagrams.hom i j := by
  have he := (A.leading.link hv).top_image_le cylinders (symmetricLaws.integralSectorDimensions sectors) T
    T' i j _
    (closable_amplified (diagrams := diagrams) (symmetricLaws := symmetricLaws) hv i j)
      (A.closable_cross hv i j) hp
  obtain ⟨q,hq,rfl⟩ := he
  exact ⟨q.2,rfl,hq⟩

end Prefix
end MorphismDiagrams
end Wormholes.TracePairingData
