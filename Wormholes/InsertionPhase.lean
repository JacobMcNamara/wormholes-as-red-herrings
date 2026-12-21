module

public import Wormholes.InsertionMorphism
public import Wormholes.PairCoordinates

/-!
# Changing the phase of a letter on mutually orthogonal groups of labels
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
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}


  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  {I : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  (A' : TensorInsertion symmetricLaws sectors I diagrams) (i : I.HSProjector)

/-- A function constant across every nonzero matrix space. -/
def Preserves (diagrams : MorphismDiagrams Y B y) (s : κ → ℂ) : Prop :=
  ∀ (a b : κ), s a ≠ s b → ∀ M ∈ diagrams.matrixSpace a b, M = 0

theorem Preserves.kernel {s : κ → ℂ} (h : diagrams.Preserves s)
    (T : ∀ a, sectors.Resolution (Y a)) (p q : diagrams.KernelIndex O) (hne : s p.label ≠ s q.label) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q = 0 := by
  unfold kernelOfHom
  rw [h _ _ hne _ (diagrams.eval_mem cylinders (symmetricLaws.integralSectorDimensions sectors) T _ _ _)]
  simp

namespace TensorInsertion
variable (s : κ → ℂ) (hs : diagrams.Preserves s) (ha : ∀ a, s (A.withFactor a) = s a)

attribute [local irreducible] eval matrixSpace

/-- Rephase both amplitudes with conjugate scalars. The probe maps and
the transfer of a diagram remain unchanged. -/
def phase (hs : diagrams.Preserves s) (ha : ∀ a, s (A.withFactor a) = s a) : TensorInsertion symmetricLaws
    sectors K diagrams where
  withFactor := A.withFactor
  withDual := A.withDual
  insertHom j o r a f := s a • A.insertHom j o r a f
  insertDualHom j o r b g := star (s b) • A.insertDualHom j o r b g
  insertVector := A.insertVector
  insertDualVector := A.insertDualVector
  move := A.move
  mem := A.mem
  matrixElement := A.matrixElement
  natural j o j' o' r r' c d hr a f := by
    rw [A.natural j o j' o' r r' c d hr, Linear.comp_smul]
  eval_insertDual := by
    intro T J O j o r a b f g
    rw [Linear.comp_smul, imageDagger_smul, star_star, Linear.smul_comp,
      map_smul, map_smul, map_smul, ← A.eval_insertDual T j o r a b f g]
    by_cases he : s a = s b
    · rw [he]
    · have hne : s (A.withFactor a) ≠ s b := by rwa [ha]
      rw [hs _ _ hne _ (diagrams.eval_mem cylinders (symmetricLaws.integralSectorDimensions sectors) T _ _ _)]
      simp

theorem phase_forward (j : J.HSProjector) (o : O.HSProjector) (r : symmetricLaws.prod K J ⟶ O)
    (p : diagrams.KernelIndex J) :
    ((A.phase s hs ha).adjointPair j o r).forward p =
      ((A.adjointPair j o r).forward p).scale (s p.label) := rfl

theorem phase_backward (j : J.HSProjector) (o : O.HSProjector) (r : symmetricLaws.prod K J ⟶ O)
    (q : diagrams.KernelIndex O) :
    ((A.phase s hs ha).adjointPair j o r).backward q =
      ((A.adjointPair j o r).backward q).scale (star (s q.label)) := rfl

theorem put_scale (j : J.HSProjector) (p : diagrams.KernelIndex J) (c : ℂ) :
    A.insertFactor k j (p.scale c) = (A.insertFactor k j p).scale c := by
  change (⟨A.withFactor p.label, A.insertHom j (symmetricLaws.prodHSProjector k j)
    (𝟙 _) p.label (c • p.morphism),
    A.insertVector p.label p.vector⟩ : diagrams.KernelIndex (symmetricLaws.prod K J)) =
    ⟨A.withFactor p.label,c • A.insertHom j (symmetricLaws.prodHSProjector k j) (𝟙 _) p.label p.morphism,
      A.insertVector p.label p.vector⟩
  simp only [A.first_insert_id k, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.tensorHom_smul_right, Linear.smul_comp]

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
