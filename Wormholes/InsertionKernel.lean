module

public import Wormholes.TensorInsertion
public import Wormholes.DiagramKernel

/-!
# Kernel adjoints for letter actions

A supported arrow and a probe define a kernel test using any resolution
of the reference object. The amplitude product evaluates the intrinsic
arrow product. Thus a letter action gives an adjoint identity even when
the two sides use different reference objects and resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}

/-- Express a supported arrow in matrix coordinates and attach its probe. -/
def matrixTestOfHom (_L : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup) {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (resolution : sectors.Resolution O)
    (a : κ) (f : O ⟶ Y a) (p : B a → ℂ) :
    MatrixTest B (fun a => (T a).decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders) where
  label := a
  matrix := resolution.decomposition.operator cylinders (T a).decomposition f
  vector := p

/-- The kernel of two arrow tests is evaluation of their intrinsic arrow product. -/
theorem matrixTestOfHom_kernel (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
      (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (resolution : sectors.Resolution O)
    (a b : κ) (f : O ⟶ Y a) (g : O ⟶ Y b) (p : B a → ℂ) (q : B b → ℂ) :
    (diagrams.matrix cylinders hi T).kernel (diagrams.matrixTestOfHom cylinders T resolution a f p)
      (diagrams.matrixTestOfHom cylinders T resolution b g q) =
      star p ⬝ᵥ (diagrams.eval cylinders hi T a b (imageDagger partitionFunction traceFolds g ≫
        f)).mulVec q := by
  simp only [MatrixDiagrams.kernel, matrixTestOfHom, eval, LinearMap.comp_apply,
    (T b).decomposition.operator_comp cylinders resolution.decomposition (T a).decomposition,
      resolution.decomposition.operator_dagger]
  rfl

namespace TensorInsertion

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams)

/-- A letter action is adjoint for the diagram kernel, allowing distinct reference objects. -/
theorem adjoint (T : ∀ a, sectors.Resolution (Y a))
    {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
    (Tj : sectors.Resolution J) (To : sectors.Resolution O) (r : symmetricLaws.prod K J ⟶ O)
    (a b : κ) (f : J ⟶ Y a) (g : O ⟶ Y b) (p : B a → ℂ) (q : B b → ℂ) :
    (diagrams.matrix cylinders (symmetricLaws.integralSectorDimensions sectors) T).kernel
      (diagrams.matrixTestOfHom cylinders T To (A.withFactor a) (A.insertHom j o r a f) (A.insertVector a p))
      (diagrams.matrixTestOfHom cylinders T To b g q) =
    (diagrams.matrix cylinders (symmetricLaws.integralSectorDimensions sectors) T).kernel
      (diagrams.matrixTestOfHom cylinders T Tj a f p)
      (diagrams.matrixTestOfHom cylinders T Tj (A.withDual b) (A.insertDualHom j o r b g)
        (A.insertDualVector b q)) := by
  rw [diagrams.matrixTestOfHom_kernel, diagrams.matrixTestOfHom_kernel, ← A.eval_insertDual T j o r a b f g]
  exact A.matrixElement a b _ p q

end TensorInsertion
end Wormholes.TracePairingData.MorphismDiagrams
