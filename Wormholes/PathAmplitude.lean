module

public import Wormholes.TripleOp
public import Wormholes.TensoratorEntryPairing
public import Wormholes.AssociativityEquations

/-!
# Three inputs with a prescribed output label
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

variable (unitorLaws : boundaryOps.UnitorLaws)
  (i j k : sectors.Index) (h₁ : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (h₂ : j ∈ symmetricLaws.sectorsInEquations sectors s)
  (h₃ : k ∈ symmetricLaws.sectorsInEquations sectors s)
  (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (c : FiberIndex cylinders sectors k)
  (m : sectors.Index) (hm : m ∈ symmetricLaws.sectorsInEquations sectors s)
    (z : FiberIndex cylinders sectors m) (p q : insertions.IndexAtBase)

local notation "w" => repHSProjector cylinders sectors
local notation "o" => insertions.hsProjector insertions.empty

/-- Extract one scalar matrix element of a three-input operator. -/
def pathAmplitude (f : sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i)
    (symmetricLaws.pairObj sectors j k)) : ℂ :=
  (((insertions.basisAction unitorLaws i h₁ a).tripleOp (insertions.basisAction unitorLaws j h₂ b)
    (insertions.basisAction unitorLaws k h₃ c)
    (insertions.basisAction unitorLaws m hm z) (w i) (w j) (w k) (w m) o insertions.resolution f)
    (insertions.diagrams.vec cylinders (symmetricLaws.integralSectorDimensions sectors) insertions.resolution
      p)).val q

local notation "φ" => insertions.pathAmplitude unitorLaws i j k h₁ h₂ h₃ a b c

theorem pathAmplitude_sum {α : Type*} [Fintype α]
    (f : α → (sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i) (symmetricLaws.pairObj sectors j k))) :
    φ m hm z p q (∑ d, f d) = ∑ d, φ m hm z p q (f d) := by
  simp only [pathAmplitude, TensorInsertion.tripleOp_sum, LinearMap.sum_apply,
    Submodule.coe_sum, Finset.sum_apply]

theorem pathAmplitude_zero : φ m hm z p q 0 = 0 := by
  simp only [pathAmplitude, TensorInsertion.tripleOp_zero, LinearMap.zero_apply]
  rfl

theorem pathAmplitude_smul (v : ℂ)
    (f : sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i) (symmetricLaws.pairObj sectors j k)) :
    φ m hm z p q (star v • f) = v * φ m hm z p q f := by
  simp only [pathAmplitude, TensorInsertion.tripleOp_smul, star_star, LinearMap.smul_apply]
  rfl

theorem pathAmplitude_cast (n : sectors.Index) (hn : n ∈ symmetricLaws.sectorsInEquations sectors s) (h : m = n)
    (hz : z.val < sectors.d cylinders n) (f : sectors.rep n ⟶ symmetricLaws.prod (sectors.rep i)
      (symmetricLaws.pairObj sectors j k)) :
    φ m hm z p q (eqToHom (congrArg sectors.rep h) ≫ f) =
      φ n hn ⟨z.val,hz⟩ p q f := by
  subst n
  rw [eqToHom_refl, Category.id_comp]


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
