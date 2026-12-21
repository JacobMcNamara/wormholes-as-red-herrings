module

public import Wormholes.InsertionOperatorExchange
public import Wormholes.FusionOp

/-!
# An external letter passes through a fusion of matching parity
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
  {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  {A : α → TensorInsertion symmetricLaws sectors I diagrams} {D' : β → TensorInsertion symmetricLaws sectors
    J diagrams}
  {M : γ → TensorInsertion symmetricLaws sectors V diagrams} {i : I.HSProjector} {j : J.HSProjector}
    {w : V.HSProjector}
  (h : OrthonormalInsertions A i) (g : OrthonormalInsertions D' j) (l : OrthonormalInsertions M w)
  (C : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (o : O.HSProjector)
  (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

namespace OrthonormalInsertions
variable {e₁ e₂ : ℂ}
  (h₁ : ∀ a d, (A a).Exchanges i (M d) w e₁)
  (h₂ : ∀ b d, (D' b).Exchanges j (M d) w e₂)
  (h₃ : ∀ d, C.Exchanges k (M d) w (e₁ * e₂))
  (he : e₁ * e₂ ≠ 0)

attribute [local irreducible] kernelSpan TensorInsertion.insertionAdjoint TensorInsertion.insertionOp refOp

include l in
theorem take_ext {x y : 𝓥 (symmetricLaws.prod V O)}
    (hxy : ∀ d, (M d).insertionAdjoint w o T x = (M d).insertionAdjoint w o T y) : x = y := by
  rw [← l.put_take o T x, ← l.put_take o T y]
  exact Finset.sum_congr rfl fun d _ => congrArg _ (hxy d)

include h g l h₁ h₂

theorem double_take_cross (a : α) (b : β) (d : γ) (x : 𝓥 (symmetricLaws.prod I (symmetricLaws.prod J
    (symmetricLaws.prod V O)))) :
    (D' b).insertionAdjoint j o T ((A a).insertionAdjoint i (symmetricLaws.prodHSProjector j o) T
      ((M d).insertionAdjoint w (symmetricLaws.prodHSProjector i (symmetricLaws.prodHSProjector j o)) T
        (ρ (symmetricLaws.headSwap i w (symmetricLaws.prodHSProjector j o)).hom
          (ρ (symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.headSwap j w o).hom) x)))) =
    (e₁ * e₂) • (M d).insertionAdjoint w o T ((D' b).insertionAdjoint j (symmetricLaws.prodHSProjector w o) T
      ((A a).insertionAdjoint i (symmetricLaws.prodHSProjector j (symmetricLaws.prodHSProjector w o)) T x)) := by
  rw [h.take_cross_take l (symmetricLaws.prodHSProjector j o) T h₁, map_smul,
    (A a).insertionAdjoint_natural i _ _ T (symmetricLaws.headSwap j w o).hom,
    g.take_cross_take l o T h₂, smul_smul]

variable (unitorLaws : boundaryOps.UnitorLaws) (hc : symmetricLaws.HeadCoherence (partitionFunction :=
  partitionFunction) (traceFolds := traceFolds) unitorLaws)
include h₃ he unitorLaws hc

theorem fusion_take (a : α) (b : β) (d : γ) (f : K ⟶ symmetricLaws.prod I J)
    (x : 𝓥 (symmetricLaws.prod V O)) :
    (A a).fusionOp (D' b) C i j k o T f ((M d).insertionAdjoint w o T x) =
    (M d).insertionAdjoint w o T ((A a).fusionOp (D' b) C i j k (symmetricLaws.prodHSProjector w o) T f x) := by
  have hx := h.double_take_cross g l o T h₁ h₂ a b d
    (ρ (symmetricLaws.fusionRoute i j (symmetricLaws.prodHSProjector w o) f)
      (C.insertionOp k (symmetricLaws.prodHSProjector w o) T x))
  have hr := congrArg (diagrams.refOp cylinders dIntegral T) (symmetricLaws.fusionRoute_cross i j k w o
    unitorLaws hc f)
  simp only [refOp_comp] at hr
  have hr' := DFunLike.congr_fun hr (C.insertionOp k (symmetricLaws.prodHSProjector w o) T x)
  simp only [LinearMap.comp_apply] at hr'
  rw [hr', (M d).insertionAdjoint_natural w _ _ T (symmetricLaws.fusionRoute i j o f),
    l.put_cross_take o T C k h₃, map_smul, map_smul, map_smul] at hx
  exact (smul_right_injective _ he) hx

theorem fusion_insertFactor (a : α) (b : β) (d : γ) (f : K ⟶ symmetricLaws.prod I J) (x : 𝓥 O) :
    (A a).fusionOp (D' b) C i j k (symmetricLaws.prodHSProjector w o) T f ((M d).insertionOp w o T x) =
    (M d).insertionOp w o T ((A a).fusionOp (D' b) C i j k o T f x) := by
  apply l.take_ext o T
  intro c
  rw [← h.fusion_take g l C k o T h₁ h₂ h₃ he unitorLaws hc a b c f, l.take_insertFactor, l.take_insertFactor]
  split <;> simp

end OrthonormalInsertions

end MorphismDiagrams
end Wormholes.TracePairingData
