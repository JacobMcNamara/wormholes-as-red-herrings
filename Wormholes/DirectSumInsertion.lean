module

public import Wormholes.FiberDensity

/-!
# Continuous insertion in the Hilbert direct sum (9.10)

Precompose with the projector representing μ, normalize, and tensor
with a fixed basis vector in ℂ^{d_μ}. The construction on the full
Hilbert–Schmidt space is continuous, so it preserves convergent sums.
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

theorem regularR_repHSProjector_idem (i : sectors.Index) (A : Obj) :
    let p := regularR partitionFunction traceFolds (repHSProjector cylinders sectors i).ket A
    p.comp p = p := by
  apply ContinuousLinearMap.ext
  intro x
  let a := (repHSProjector cylinders sectors i).ket
  change compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ x a) a =
    compose partitionFunction traceFolds _ _ _ x a
  rw [compose_assoc, (repHSProjector cylinders sectors i).idem cylinders]

/-- Insertion into ℋ̃_A with fixed sector and basis index. -/
def basisTensorMap (A : Obj) (z : FiberIndex cylinders sectors i) :
    bordisms.HSHom partitionFunction (sectors.rep i).obj A →L[ℂ] sectors.extendedHilbert cylinders A :=
  (lp.singleContinuousLinearMap ℂ (fun d : sectors.SectorFiberIndex cylinders =>
    sectors.HSFromSector cylinders d.1 A) 2
    (⟨i,z⟩ : sectors.SectorFiberIndex cylinders)).comp
    ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • projRetract _ (sectors.regularR_repHSProjector_idem
      cylinders i A))

theorem basisTensorMap_val (z : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.basisTensorMap cylinders X.obj z (f.val (sectors.rep i).obj (repHSProjector cylinders sectors
      i).ket) =
      sectors.basisTensor cylinders z f := by
  have hx : projRetract _ (sectors.regularR_repHSProjector_idem cylinders i X.obj)
      (f.val (sectors.rep i).obj (repHSProjector cylinders sectors i).ket) = sectors.sectorKet cylinders f :=
    Subtype.ext ((repHSProjector cylinders sectors i).outKet_compose_ket cylinders f)
  rw [basisTensorMap, ContinuousLinearMap.comp_apply, smul_apply, hx]
  rfl

end SectorRepresentatives
end Wormholes.TracePairingData
