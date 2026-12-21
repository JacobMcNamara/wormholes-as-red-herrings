module

public import Wormholes.PathAmplitude
public import Wormholes.TripleOpPath
public import Wormholes.EntryCommutes

/-!
# Path amplitudes as ordered products of two tensorator entries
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


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) =
    boundaryOps.ident (disjointUnion.obj A B))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : insertions.GradedBasis twistLaws)
  (i j k : sectors.Index) (h₁ : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (h₂ : j ∈ symmetricLaws.sectorsInEquations sectors s)
  (h₃ : k ∈ symmetricLaws.sectorsInEquations sectors s)
  (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (c : FiberIndex cylinders sectors k)
  (p q : insertions.IndexAtBase)

local notation "w" => repHSProjector cylinders sectors
local notation "o" => insertions.hsProjector insertions.empty
local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "φ" => insertions.pathAmplitude unitorLaws i j k h₁ h₂ h₃ a b c

attribute [local irreducible] TensorInsertion.fusionOp TensorInsertion.tripleOp MorphismDiagrams.kernelSpan
include tri hi hp hh ha

theorem pathAmplitude_right (r : symmetricLaws.RightPaths sectors i j k)
    (h₄ : (j,k) ∈ s) (h₅ : (i,symmetricLaws.outputSector sectors j k r.1) ∈ s)
    (hz : symmetricLaws.rightLabel sectors i j k r ∈ symmetricLaws.sectorsInEquations sectors s)
      (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel sectors i j k r)) :
    φ (symmetricLaws.rightLabel sectors i j k r) hz z p q ((symmetricLaws.rightDecomposition sectors i j
      k).incl r) =
    ∑ d : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k r.1),
      insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i
        (symmetricLaws.outputSector sectors j k r.1) r.2 z a d)).forward
        ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors j k r.1 d b c)).forward p)) q := by
  let m := symmetricLaws.outputSector sectors j k r.1
  let hm := symmetricLaws.sectorsInEquations_output sectors (j,k) h₄ r.1
  let x := insertions.diagrams.vec cylinders dIntegral insertions.resolution p
  have ht := (insertions.basisAction_orthonormal unitorLaws ha.orthonormal m hm).tripleOp_right
    (insertions.basisAction unitorLaws i h₁ a) (insertions.basisAction unitorLaws j h₂ b)
      (insertions.basisAction unitorLaws k h₃ c)
    (insertions.basisAction unitorLaws _ hz z) (w i) (w j) (w k) (w (symmetricLaws.rightLabel sectors i j k
      r)) o insertions.resolution
    ((symmetricLaws.resolution sectors j k).incl r.1) ((symmetricLaws.resolution sectors i
      (symmetricLaws.outputSector sectors j k r.1)).incl r.2)
    x
  have hr := congrArg (fun v => v.val q) ht
  simp only [Submodule.coe_sum, Finset.sum_apply] at hr
  refine hr.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  let e := symmetricLaws.entryIndex sectors j k r.1 d b c
  let f := symmetricLaws.entryIndex sectors i (symmetricLaws.outputSector sectors j k r.1) r.2 z a d
  have he := insertions.entryOp_commutes unitorLaws twistLaws tri hi hp hh ha e h₄ o f h₅ x
  have hq := congrArg (fun v => v.val q) he
  refine hq.trans ?_
  unfold x
  erw [insertions.entryOp_vec, insertions.entryOp_vec]
  rfl


theorem pathAmplitude_left (r : symmetricLaws.LeftPaths sectors i j k)
    (h₄ : (i,j) ∈ s) (h₅ : (symmetricLaws.outputSector sectors i j r.1,k) ∈ s)
    (hz : symmetricLaws.leftLabel sectors i j k r ∈ symmetricLaws.sectorsInEquations sectors s)
      (z : FiberIndex cylinders sectors (symmetricLaws.leftLabel sectors i j k r)) :
    φ (symmetricLaws.leftLabel sectors i j k r) hz z p q ((symmetricLaws.leftDecomposition sectors i j k).incl
      r ≫ (symmetricLaws.assocSector sectors i j k).hom) =
    ∑ d : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j r.1),
      insertions.overlap ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors
        (symmetricLaws.outputSector sectors i j r.1) k r.2 z d c)).forward
        ((insertions.pairAt unitorLaws (symmetricLaws.entryIndex sectors i j r.1 d a b)).forward p)) q := by
  let m := symmetricLaws.outputSector sectors i j r.1
  let hm := symmetricLaws.sectorsInEquations_output sectors (i,j) h₄ r.1
  let x := insertions.diagrams.vec cylinders dIntegral insertions.resolution p
  have ht := (insertions.basisAction_orthonormal unitorLaws ha.orthonormal m hm).tripleOp_left
    (insertions.basisAction unitorLaws i h₁ a) (insertions.basisAction unitorLaws j h₂ b)
      (insertions.basisAction unitorLaws k h₃ c)
    (insertions.basisAction unitorLaws _ hz z) (w i) (w j) (w k) (w (symmetricLaws.leftLabel sectors i j k
      r)) o insertions.resolution hp
    ((symmetricLaws.resolution sectors i j).incl r.1) ((symmetricLaws.resolution sectors
      (symmetricLaws.outputSector sectors i j r.1) k).incl r.2)
    (fun d v => insertions.entryOp_take unitorLaws twistLaws tri hi hp hh ha (symmetricLaws.entryIndex sectors
      i j r.1 d a b) h₄ o k h₃ c v) x
  have hr := congrArg (fun v => v.val q) ht
  simp only [Submodule.coe_sum, Finset.sum_apply] at hr
  refine hr.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  let e := symmetricLaws.entryIndex sectors i j r.1 d a b
  let f := symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j r.1) k r.2 z d c
  have he := insertions.entryOp_commutes unitorLaws twistLaws tri hi hp hh ha e h₄ o f h₅ x
  have hq := congrArg (fun v => v.val q) he
  refine hq.trans ?_
  unfold x
  erw [insertions.entryOp_vec, insertions.entryOp_vec]
  rfl


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
