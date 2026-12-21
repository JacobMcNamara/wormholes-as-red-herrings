module

public import Wormholes.FusionRoute
public import Wormholes.FusionPair
public import Wormholes.InsertionNaturality

/-!
# Fusion as an operator on the span of kernel vectors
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
  {I J K O V : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors I diagrams) (D' : TensorInsertion symmetricLaws sectors J
    diagrams) (C : TensorInsertion symmetricLaws sectors K diagrams)
  (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector) (o : O.HSProjector)
  (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

namespace TensorInsertion

/-- Read a fusion arrow by inserting its output and removing its two inputs. -/
def fusionOp (f : K ⟶ symmetricLaws.prod I J) : 𝓥 O →ₗ[ℂ] 𝓥 O :=
  (D'.insertionAdjoint j o T).comp ((A.insertionAdjoint i (symmetricLaws.prodHSProjector j o) T).comp
    ((ρ (symmetricLaws.fusionRoute i j o f)).comp (C.insertionOp k o T)))

theorem fusionOp_apply (f : K ⟶ symmetricLaws.prod I J) (v : 𝓥 O) :
    A.fusionOp D' C i j k o T f v =
      D'.insertionAdjoint j o T (A.insertionAdjoint i (symmetricLaws.prodHSProjector j o) T
        (ρ (symmetricLaws.fusionRoute i j o f) (C.insertionOp k o T v))) := rfl

@[simp] theorem fusionOp_vec (f : K ⟶ symmetricLaws.prod I J) (p : diagrams.KernelIndex O) :
    A.fusionOp D' C i j k o T f (diagrams.vec cylinders dIntegral T p) =
    diagrams.vec cylinders dIntegral T ((A.fusionPair D' C i j o f).forward p) := by
  rw [fusionOp_apply, insertionOp_vec, refOp_vec, insertionAdjoint_vec, insertionAdjoint_vec]
  unfold fusionPair
  simp only [AdjointPair.trans_forward, AdjointPair.symm_forward]
  rw [C.adjointPair_forward_factor k]
  rfl

theorem fusionOp_natural (v : V.HSProjector) (f : K ⟶ symmetricLaws.prod I J) (g : O ⟶ V) (x : 𝓥 O) :
    A.fusionOp D' C i j k v T f (ρ g x) = ρ g (A.fusionOp D' C i j k o T f x) := by
  rw [fusionOp_apply, fusionOp_apply, C.insertionOp_natural k o v T g, ← LinearMap.comp_apply (ρ
    (symmetricLaws.fusionRoute i j v f)),
    ← refOp_comp, ← symmetricLaws.fusionRoute_natural i j o v f g, refOp_comp, LinearMap.comp_apply,
    A.insertionAdjoint_natural i (symmetricLaws.prodHSProjector j o) (symmetricLaws.prodHSProjector j v) T
      (symmetricLaws.tensorMap (𝟙 J) g),
    D'.insertionAdjoint_natural j o v T g]

end TensorInsertion

end MorphismDiagrams
end Wormholes.TracePairingData
