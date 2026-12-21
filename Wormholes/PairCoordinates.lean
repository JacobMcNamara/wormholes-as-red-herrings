module

public import Wormholes.MorphismKernel
public import Wormholes.TestPairing

/-!
# Real and imaginary coordinates of adjoint state pairs

Scaling amplitudes scales the two kernel arguments by conjugate factors.
Thus conjugate rescaling preserves adjoint pairs, and the sum of the two
operations is symmetric on finite real combinations of states.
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
  {diagrams : MorphismDiagrams Y B y} {O : ProjectorImage bordisms partitionFunction traceFolds}

/-- Scale the amplitude of a state, leaving its label and probe unchanged. -/
@[reducible] def KernelIndex.scale (p : diagrams.KernelIndex O) (c : ℂ) : diagrams.KernelIndex O where
  label := p.label
  morphism := c • p.morphism
  vector := p.vector

@[simp] theorem KernelIndex.scale_label (p : diagrams.KernelIndex O) (c : ℂ) :
    (p.scale c).label = p.label := rfl

@[simp] theorem KernelIndex.scale_morphism (p : diagrams.KernelIndex O) (c : ℂ) :
    (p.scale c).morphism = c • p.morphism := rfl

@[simp] theorem KernelIndex.scale_vector (p : diagrams.KernelIndex O) (c : ℂ) :
    (p.scale c).vector = p.vector := rfl

variable (diagrams) (cylinders : bordisms.CylinderSemigroup) {sectors : SectorRepresentatives bordisms
  partitionFunction traceFolds}
  (hi : sectors.IntegralSectorDimensions cylinders) (T : ∀ a, sectors.Resolution (Y a))

/-- The first state amplitude enters the kernel complex linearly. -/
theorem kernelOfHom_scale_left (p q : diagrams.KernelIndex O) (c : ℂ) :
    diagrams.kernelOfHom cylinders hi T (p.scale c) q = c * diagrams.kernelOfHom cylinders hi T p q := by
  have he : diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds q.morphism ≫
    (c • p.morphism)) =
      c • diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds q.morphism ≫
        p.morphism) := by
    rw [Linear.comp_smul]
    exact (diagrams.eval cylinders hi T p.label q.label).map_smul c _
  change star p.vector ⬝ᵥ
      (diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds q.morphism ≫
        (c • p.morphism))).mulVec
        q.vector = c * (star p.vector ⬝ᵥ
      (diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds q.morphism ≫
        p.morphism)).mulVec q.vector)
  rw [he, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The second state amplitude enters the kernel conjugate linearly. -/
theorem kernelOfHom_scale_right (p q : diagrams.KernelIndex O) (c : ℂ) :
    diagrams.kernelOfHom cylinders hi T p (q.scale c) = star c * diagrams.kernelOfHom cylinders hi T p q := by
  have he : diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds
    (c • q.morphism) ≫ p.morphism) =
      star c • diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds
        q.morphism ≫ p.morphism) := by
    rw [imageDagger_smul, Linear.smul_comp]
    exact (diagrams.eval cylinders hi T p.label q.label).map_smul (star c) _
  change star p.vector ⬝ᵥ
      (diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds
        (c • q.morphism) ≫ p.morphism)).mulVec
        q.vector = star c * (star p.vector ⬝ᵥ
      (diagrams.eval cylinders hi T p.label q.label (imageDagger partitionFunction traceFolds q.morphism ≫
        p.morphism)).mulVec q.vector)
  rw [he, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

namespace AdjointPair

variable {diagrams cylinders hi} {J N : ProjectorImage bordisms partitionFunction traceFolds}

/-- Rescale the two operations of an adjoint pair by conjugate factors. -/
def scale (A : diagrams.AdjointPair cylinders hi J O) (c : ℂ) : diagrams.AdjointPair cylinders hi J O where
  forward p := (A.forward p).scale c
  backward q := (A.backward q).scale (star c)
  adjoint T p q := by
    rw [diagrams.kernelOfHom_scale_left, diagrams.kernelOfHom_scale_right, star_star, A.adjoint]

@[simp] theorem scale_forward (A : diagrams.AdjointPair cylinders hi J O) (c : ℂ) (p : diagrams.KernelIndex J) :
    (A.scale c).forward p = (A.forward p).scale c := rfl

@[simp] theorem scale_backward (A : diagrams.AdjointPair cylinders hi J O) (c : ℂ) (p : diagrams.KernelIndex O) :
    (A.scale c).backward p = (A.backward p).scale (star c) := rfl

/-- The real or imaginary coordinate pair, scaled by one half or by minus
one half of the imaginary unit. -/
def coordinate (A : diagrams.AdjointPair cylinders hi J O) (im : Bool) : diagrams.AdjointPair cylinders hi J O :=
  A.scale (if im then -Complex.I / 2 else 1 / 2)

/-- Select the forward contribution at false and the backward one at true. -/
def act (A : diagrams.AdjointPair cylinders hi O O) : Bool → diagrams.KernelIndex O → diagrams.KernelIndex O
  | false => A.forward
  | true => A.backward

@[simp] theorem act_false (A : diagrams.AdjointPair cylinders hi O O) (p : diagrams.KernelIndex O) :
    A.act false p = A.forward p := rfl

@[simp] theorem act_true (A : diagrams.AdjointPair cylinders hi O O) (p : diagrams.KernelIndex O) :
    A.act true p = A.backward p := rfl

/-- An endomorphism adjoint pair remains adjoint after passing to matrix tests. -/
theorem adjoint_test (A : diagrams.AdjointPair cylinders hi O O) (To : sectors.Resolution O)
    (p q : diagrams.KernelIndex O) :
    (diagrams.matrix cylinders hi T).kernel (diagrams.testOf cylinders T To (A.act false p))
      (diagrams.testOf cylinders T To q) =
      (diagrams.matrix cylinders hi T).kernel (diagrams.testOf cylinders T To p)
        (diagrams.testOf cylinders T To (A.act true q)) := by
  rw [diagrams.testOf_kernel, diagrams.testOf_kernel]
  exact A.adjoint T p q

/-- The sum of an endomorphism adjoint pair is symmetric on arbitrary finite
real combinations of states. -/
theorem stateOp_symmetric (A : diagrams.AdjointPair cylinders hi O O) (To : sectors.Resolution O)
    (p q : diagrams.KernelIndex O →₀ ℝ) :
    (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        (MatrixDiagrams.stateOp A.act p) q =
      (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        p (MatrixDiagrams.stateOp A.act q) :=
  (diagrams.matrix cylinders hi T).stateOp_symmetric (diagrams.testOf cylinders T To) A.act
    (A.adjoint_test T To) p q

end AdjointPair
end Wormholes.TracePairingData.MorphismDiagrams
