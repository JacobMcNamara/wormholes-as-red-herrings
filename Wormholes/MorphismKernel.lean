module

public import Wormholes.InsertionKernel

/-!
# A positive kernel on morphisms and vectors

Fix O. An index consists of a morphism f : O → Yₐ and a
vector v ∈ ℂ^{Bₐ}, with a specifying the object and its set
of basis indices. The kernel on (a,f,v), (b,g,w) is

    ⟨v | eval(f g†) | w⟩.

In coordinates this is `MatrixDiagrams.kernel`. The choice of
a resolution of O into simple summands disappears from the formula.
These indices serve to construct the tensorators in (9.11).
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

/-- A triple (a,f,v) indexing a column of the kernel at O. -/
structure KernelIndex (_L : MorphismDiagrams Y B y) (O : ProjectorImage bordisms partitionFunction
    traceFolds) where
  label : κ
  morphism : O ⟶ Y label
  vector : B label → ℂ

/-- Evaluate f g† and take its matrix element between v and w. -/
def kernelOfHom (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
      (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (a b : diagrams.KernelIndex O) : ℂ :=
  star a.vector ⬝ᵥ
    (diagrams.eval cylinders hi T a.label b.label (imageDagger partitionFunction traceFolds b.morphism ≫
      a.morphism)).mulVec b.vector

/-- Write f as a matrix using the chosen decompositions into sectors. -/
def testOf (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup) {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (To : sectors.Resolution O)
    (p : diagrams.KernelIndex O) : MatrixTest B (fun a => (T a).decomposition.Ix cylinders)
      (To.decomposition.Ix cylinders) :=
  diagrams.matrixTestOfHom cylinders T To p.label p.morphism p.vector

/-- Computing the kernel in these bases gives the same scalar. -/
theorem testOf_kernel (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
      (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (To : sectors.Resolution O)
    (a b : diagrams.KernelIndex O) :
    (diagrams.matrix cylinders hi T).kernel (diagrams.testOf cylinders T To a)
      (diagrams.testOf cylinders T To b) =
      diagrams.kernelOfHom cylinders hi T a b :=
  diagrams.matrixTestOfHom_kernel cylinders hi T To a.label b.label a.morphism b.morphism a.vector b.vector

/-- The kernel is Hermitian when O is the image of a Hilbert–Schmidt projector. -/
theorem kernelOfHom_star (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
      (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ a, sectors.Resolution (Y a)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (o : O.HSProjector)
    (a b : diagrams.KernelIndex O) :
    star (diagrams.kernelOfHom cylinders hi T a b) = diagrams.kernelOfHom cylinders hi T b a := by
  let To : sectors.Resolution O := Classical.choice (sectors.exists_resolution O o.ket o.eq)
  rw [← diagrams.testOf_kernel cylinders hi T To a b, ← diagrams.testOf_kernel cylinders hi T To b a]
  exact (diagrams.matrix cylinders hi T).kernel_star _ _

/-- Two operations on indices for the objects J and O. The defining
equality says they induce adjoint maps on the spans of the kernel columns. -/
structure AdjointPair (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
    {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
      (hi : sectors.IntegralSectorDimensions cylinders)
    (J O : ProjectorImage bordisms partitionFunction traceFolds) where
  forward : diagrams.KernelIndex J → diagrams.KernelIndex O
  backward : diagrams.KernelIndex O → diagrams.KernelIndex J
  adjoint : ∀ (T : ∀ a, sectors.Resolution (Y a)) p q,
    diagrams.kernelOfHom cylinders hi T (forward p) q = diagrams.kernelOfHom cylinders hi T p (backward q)

namespace AdjointPair

variable {diagrams : MorphismDiagrams Y B y} {cylinders : bordisms.CylinderSemigroup}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {hi : sectors.IntegralSectorDimensions cylinders}
  {J O N : ProjectorImage bordisms partitionFunction traceFolds}

/-- Compose forward operations in order and backward operations in reverse order. -/
def trans (A : diagrams.AdjointPair cylinders hi J O) (C : diagrams.AdjointPair cylinders hi O N) :
    diagrams.AdjointPair cylinders hi J N where
  forward := C.forward ∘ A.forward
  backward := A.backward ∘ C.backward
  adjoint T p q := (C.adjoint T (A.forward p) q).trans (A.adjoint T p (C.backward q))

@[simp]
theorem trans_forward (A : diagrams.AdjointPair cylinders hi J O) (C : diagrams.AdjointPair cylinders hi O N)
    (p : diagrams.KernelIndex J) :
    (A.trans C).forward p = C.forward (A.forward p) := rfl

@[simp]
theorem trans_backward (A : diagrams.AdjointPair cylinders hi J O) (C : diagrams.AdjointPair cylinders hi O N)
    (p : diagrams.KernelIndex N) :
    (A.trans C).backward p = A.backward (C.backward p) := rfl

/-- Reverse an adjoint pair using Hermitian symmetry of the state kernels. -/
def symm (A : diagrams.AdjointPair cylinders hi J O) (j : J.HSProjector) (o : O.HSProjector) :
    diagrams.AdjointPair cylinders hi O J where
  forward := A.backward
  backward := A.forward
  adjoint T p q := by
    have h := congrArg star (A.adjoint T q p)
    rw [diagrams.kernelOfHom_star cylinders hi T o, diagrams.kernelOfHom_star cylinders hi T j] at h
    exact h.symm

@[simp]
theorem symm_forward (A : diagrams.AdjointPair cylinders hi J O) (j : J.HSProjector) (o : O.HSProjector)
    (p : diagrams.KernelIndex O) :
    (A.symm j o).forward p = A.backward p := rfl

@[simp]
theorem symm_backward (A : diagrams.AdjointPair cylinders hi J O) (j : J.HSProjector) (o : O.HSProjector)
    (p : diagrams.KernelIndex J) :
    (A.symm j o).backward p = A.forward p := rfl

end AdjointPair
end Wormholes.TracePairingData.MorphismDiagrams
