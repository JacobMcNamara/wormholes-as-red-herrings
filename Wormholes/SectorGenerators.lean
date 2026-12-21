module

public import Wormholes.ExtendedHilbertSpace

/-!
# Morphisms from μ and vectors in a summand of (9.10)

Every z satisfying zP = z determines a morphism from μ to A.
Tensoring with a basis vector of ℂ^{d_μ} places it in the summand
indexed by μ in ℋ̃_A.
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

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- A Hilbert–Schmidt morphism satisfying zP = z gives a morphism μ → A. -/
def sectorMorphism (x : sectors.HSFromSector cylinders i A) : sectors.rep i ⟶
    identityProjector partitionFunction traceFolds A := by
  refine ⟨regularL partitionFunction traceFolds x.val, regularL_inBicommutant partitionFunction traceFolds _,
    fun _ _ => rfl, ?_⟩
  intro B v
  rw [← (repHSProjector cylinders sectors i).eq]
  change compose partitionFunction traceFolds _ _ _ x.val (compose partitionFunction traceFolds _ _ _
    (repHSProjector cylinders sectors i).ket v) = _
  have hx : compose partitionFunction traceFolds _ _ _ x.val (repHSProjector cylinders sectors i).ket =
    x.val := projSpace_fixed _ x
  rw [← compose_assoc, hx]
  rfl

@[simp] theorem sectorKet_sectorMorphism (x : sectors.HSFromSector cylinders i A) :
    sectors.sectorKet cylinders (sectors.sectorMorphism cylinders x) = x := by
  apply Subtype.ext
  exact projSpace_fixed _ x

@[simp] theorem sectorMorphism_sectorKet (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) :
    sectors.sectorMorphism cylinders (sectors.sectorKet cylinders f) = f :=
  Subtype.ext ((repHSProjector cylinders sectors i).outKet_regular f)

@[simp] theorem basisTensor_zero (a : FiberIndex cylinders sectors i) :
    sectors.basisTensor cylinders a (0 : sectors.rep i ⟶ X) = 0 := by
  have hz : sectors.sectorKet cylinders (0 : sectors.rep i ⟶ X) = 0 := Subtype.ext rfl
  rw [basisTensor, hz, smul_zero, lp.single_zero]

@[simp] theorem basisTensor_add (a : FiberIndex cylinders sectors i) (f g : sectors.rep i ⟶ X) :
    sectors.basisTensor cylinders a (f+g) = sectors.basisTensor cylinders a f +
      sectors.basisTensor cylinders a g := by
  simp only [basisTensor, sectorKet_add, smul_add, lp.single_add]

@[simp] theorem basisTensor_smul (a : FiberIndex cylinders sectors i) (c : ℂ) (f : sectors.rep i ⟶ X) :
    sectors.basisTensor cylinders a (c • f) = c • sectors.basisTensor cylinders a f := by
  rw [basisTensor, basisTensor, sectorKet_smul, smul_comm, lp.single_smul]

def basisTensorLinear (a : FiberIndex cylinders sectors i) : (sectors.rep i ⟶
    X) →ₗ[ℂ] sectors.extendedHilbert cylinders X.obj where
  toFun := sectors.basisTensor cylinders a
  map_add' := sectors.basisTensor_add cylinders a
  map_smul' := sectors.basisTensor_smul cylinders a

theorem basisTensor_sum {ι : Type*} (a : FiberIndex cylinders sectors i) (s : Finset ι) (f : ι →
    (sectors.rep i ⟶ X)) :
    sectors.basisTensor cylinders a (∑ d ∈ s, f d) = ∑ d ∈ s, sectors.basisTensor cylinders a (f d) :=
  map_sum (sectors.basisTensorLinear cylinders (X := X) a) f s

/-- The index of a single spanning vector, including the incoming arrow. -/
abbrev BasisTensorIndex (A : Obj) :=
  Σ i : sectors.Index, FiberIndex cylinders sectors i × (sectors.rep i ⟶ identityProjector partitionFunction
    traceFolds A)

def basic (A : Obj) (d : sectors.BasisTensorIndex cylinders A) : sectors.extendedHilbert cylinders A :=
    sectors.basisTensor cylinders d.2.1 d.2.2

end SectorRepresentatives
end Wormholes.TracePairingData
